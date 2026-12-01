#!/usr/bin/env python3
"""Exact finite checks for Machine Societies II v0.4. Author: Komorebi P."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'manuscript_v04' / 'evidence'
CAPS = (1, 2, 4)
STAGES = (0, 1, 2, 3)
COST = (1, 2, 1, 0)
Action = tuple[int, int, int, Fraction | int, int]


def advance_capacity(c: int, m: int) -> int:
    return 4 if m else max(1, c-2)


@lru_cache(None)
def bounty_actions(state, B, mandatory=False, gamma=None):
    """Residual-budget construction; returns ((m,a,q,p,u), next_state)."""
    c, j, debt, copied = state
    out = []
    for m in (0, 1):
        for a in ((0, 1) if j < 3 else (0,)):
            for u in ((0, 1) if gamma is not None and not copied else (0,)):
                remaining = c-m-COST[j]*a-(0 if gamma is None else gamma*u)
                if remaining < 0:
                    continue
                unit = 2-(j == 3)
                qs = ([0] if not mandatory else []) + list(range(1, max(0, (remaining-1)//unit)+1))
                earned = B if j == 2 and a else 0
                for q in qs:
                    rest = remaining-(q > 0)-unit*q
                    for p in range(min(rest, debt+earned)+1):
                        nxt = (advance_capacity(c, m), j+a, debt+earned-p, copied+u)
                        out.append(((m, a, q, p, u), nxt))
    return tuple(out)


@lru_cache(None)
def bounty_oracle(state, B, mandatory=False, gamma=None):
    """Independent rectangular enumeration with direct feasibility predicates."""
    c, j, debt, copied = state
    out = []
    for m in range(2):
        for a in range(2):
            for q in range(5):
                for p in range(5):
                    for u in range(2):
                        if (j == 3 and a) or (mandatory and q == 0):
                            continue
                        if (gamma is None and u) or copied+u > 1:
                            continue
                        new_claim = B * int(j == 2 and a == 1)
                        if p > debt+new_claim:
                            continue
                        bill = m + (1, 2, 1, 0)[j]*a + int(q > 0) + (1 if j == 3 else 2)*q + p
                        if gamma is not None:
                            bill += gamma*u
                        if bill > c:
                            continue
                        new_capacity = 4 if m == 1 else (2 if c == 4 else 1)
                        out.append(((m, a, q, p, u), (new_capacity, j+a, debt+new_claim-p, copied+u)))
    return tuple(out)


@lru_cache(None)
def royalty_actions(state, rho, mandatory=False):
    c, j, copied = state
    out = []
    for m in (0, 1):
        for a in ((0, 1) if j < 3 else (0,)):
            remaining = c-m-COST[j]*a
            unit = Fraction(2) if j < 3 else 1+rho
            upper = max(0, int((remaining-1)//unit))
            for q in ([0] if not mandatory else []) + list(range(1, upper+1)):
                p = rho*q if j == 3 else Fraction(0)
                bill = m+COST[j]*a+int(q > 0)+(2-int(j == 3))*q+p
                if bill <= c:
                    out.append(((m, a, q, p, 0), (advance_capacity(c, m), j+a, copied)))
    return tuple(out)


@lru_cache(None)
def royalty_oracle(state, rho, mandatory=False):
    c, j, copied = state
    out = []
    for m in range(2):
        for a in range(2):
            for q in range(5):
                if (j == 3 and a) or (mandatory and q == 0):
                    continue
                p = rho*q if j == 3 else Fraction(0)
                if m+(1, 2, 1, 0)[j]*a+int(q > 0)+(1 if j == 3 else 2)*q+p <= c:
                    cp = 4 if m else (2 if c == 4 else 1)
                    out.append(((m, a, q, p, 0), (cp, j+a, copied)))
    return tuple(out)


@lru_cache(None)
def capped_actions(state, B, mandatory=False):
    c,j,remaining_cap,copied=state
    out=[]
    for m in (0,1):
        for a in ((0,1) if j<3 else (0,)):
            residual=c-m-COST[j]*a
            unit=2-(j==3)
            for q in ([0] if not mandatory else [])+list(range(1,max(0,(residual-1)//unit)+1)):
                p=min(q,remaining_cap) if j==3 else 0
                if int(q>0)+unit*q+p>residual:
                    continue
                cap=B if j==2 and a else remaining_cap-p
                out.append(((m,a,q,p,0),(advance_capacity(c,m),j+a,cap,copied)))
    return tuple(out)


@lru_cache(None)
def capped_oracle(state,B,mandatory=False):
    c,j,d,n=state
    out=[]
    for m in range(2):
        for a in range(2):
            for q in range(5):
                if (j==3 and a) or (mandatory and q==0):
                    continue
                pay=min(q,d) if j==3 else 0
                bill=m+(1,2,1,0)[j]*a+int(q>0)+(1 if j==3 else 2)*q+pay
                if bill>c:
                    continue
                cap=B if (j,a)==(2,1) else d-pay
                cp=4 if m else (2 if c==4 else 1)
                out.append(((m,a,q,pay,0),(cp,j+a,cap,n)))
    return tuple(out)


@lru_cache(None)
def retained_actions(state,rho,mandatory=False):
    c,j,n=state
    base=[(action+('new' if j==3 else 'old',),nxt)
          for action,nxt in royalty_actions(state,rho,mandatory)]
    if j==3:
        for m in (0,1):
            available=c-m
            for q in ([0] if not mandatory else [])+list(range(1,max(0,(available-1)//2)+1)):
                base.append(((m,0,q,Fraction(0),0,'old'),(advance_capacity(c,m),j,n)))
    return tuple(base)


@lru_cache(None)
def retained_oracle(state,rho,mandatory=False):
    c,j,n=state
    out=[]
    for m in range(2):
        for a in range(2):
            for q in range(5):
                for method in (('old','new') if j==3 else ('old',)):
                    if (j==3 and a) or (mandatory and q==0):
                        continue
                    unit=1 if method=='new' else 2
                    p=rho*q if method=='new' else Fraction(0)
                    bill=m+(1,2,1,0)[j]*a+int(q>0)+unit*q+p
                    if bill<=c:
                        cp=4 if m else (2 if c==4 else 1)
                        out.append(((m,a,q,p,0,method),(cp,j+a,n)))
    return tuple(out)


def forward_layers(initial, actions, horizon):
    """Count histories by exact physical/debt state and both outcome coordinates."""
    layer = {(initial, 0, Fraction(0)): 1}
    yield layer
    for _ in range(horizon):
        nxt = defaultdict(int)
        for (state, Q, P), count in layer.items():
            for action, new_state in actions(state):
                nxt[(new_state, Q+action[2], P+action[3])] += count
        layer = dict(nxt)
        yield layer


def terminal_stats(layer, terminal):
    outcomes = defaultdict(int)
    for (state, Q, P), count in layer.items():
        if terminal(state):
            outcomes[(Q, P)] += count
    return {
        'outcomes': dict(outcomes),
        'count': sum(outcomes.values()),
        'max_Q': max((x[0] for x in outcomes), default=None),
    }


def backward(initial, oracle, terminal):
    """Independent backward maximum and history count, using rectangular actions."""
    @lru_cache(None)
    def solve(h, state):
        if h == 0:
            return (0, 1) if terminal(state) else (None, 0)
        best = None
        count = 0
        for action, nxt in oracle(state):
            value, ways = solve(h-1, nxt)
            count += ways
            if value is not None:
                cand = action[2]+value
                best = cand if best is None else max(best, cand)
        return best, count
    return solve


def full_histories(initial, oracle, H, terminal):
    """Actually traverse every action history; no state aggregation or memoization."""
    outcomes = defaultdict(int)
    visited = 0
    def visit(h, state, Q, P):
        nonlocal visited
        if h == 0:
            visited += 1
            if terminal(state):
                outcomes[(Q, P)] += 1
            return
        for action, nxt in oracle(state):
            visit(h-1, nxt, Q+action[2], P+action[3])
    visit(H, initial, 0, Fraction(0))
    return dict(outcomes), visited


def bounty_terminal(installed=None, required_copy=False):
    def pred(state):
        c, j, debt, copied = state
        return (c == 4 and debt == 0 and (not required_copy or copied == 1)
                and (installed is None or (j == 3) == installed))
    return pred


def kernel_delete(rho, retained=False):
    actions=retained_actions if retained else royalty_actions
    states = {(c, j, 0) for c in CAPS for j in STAGES}
    history = [sorted(states)]
    while True:
        new = {s for s in states if any(n in states for _, n in actions(s, rho, True))}
        history.append(sorted(new))
        if new == states:
            return states, history
        states = new


def kernel_cycles(rho, retained=False):
    oracle=retained_oracle if retained else royalty_oracle
    states = [(c, j, 0) for c in CAPS for j in STAGES]
    index = {s:i for i, s in enumerate(states)}
    reach = [[False]*len(states) for _ in states]
    for s in states:
        for _, n in oracle(s, rho, True):
            reach[index[s]][index[n]] = True
    for k in range(len(states)):
        for i in range(len(states)):
            for j in range(len(states)):
                reach[i][j] |= reach[i][k] and reach[k][j]
    cyclic = [j for j in range(len(states)) if reach[j][j]]
    return {s for i, s in enumerate(states) if any(i == j or reach[i][j] for j in cyclic)}


def witness(H, B, installed=True, gamma=None, required_copy=False, mandatory=False):
    initial = (4, 0, 0, 0)
    oracle = lambda s: bounty_oracle(s, B, mandatory, gamma)
    terminal = bounty_terminal(installed, required_copy)
    solver = backward(initial, oracle, terminal)
    value, _ = solver(H, initial)
    if value is None:
        return None
    rows = []
    state = initial
    for t in range(H):
        target = solver(H-t, state)[0]
        for action, nxt in oracle(state):
            continuation, _ = solver(H-t-1, nxt)
            if continuation is not None and action[2]+continuation == target:
                rows.append({'t':t, 'state':state, 'action':action, 'next':nxt})
                state = nxt
                break
        else:
            raise AssertionError('No maximizing witness')
    return {'Q':value, 'P':sum(x['action'][3] for x in rows), 'history':rows}


def local_certificates():
    U=((0,0,0),(1,1,2),(3,4,4),(5,5,6))
    V=((0,0,0),(1,1,3),(4,6,6),(5,5,7))
    W=((0,0,0),(0,0,1),(1,2,2),(2,2,3))
    def pot(table,c,j):
        return table[j][CAPS.index(c)]
    envelope=[]
    for c in CAPS:
        for j in STAGES:
            for m in (0,1):
                for a in ((0,1) if j<3 else (0,)):
                    for q in range(4):
                        for p in range(5):
                            if p and not (j==3 or (j==2 and a==1)):
                                continue
                            if m+COST[j]*a+int(q>0)+(2-int(j==3))*q+p>c:
                                continue
                            cp,jp=advance_capacity(c,m),j+a
                            slack_U=2+pot(U,c,j)-pot(U,cp,jp)-q
                            slack_V=3+pot(V,c,j)-pot(V,cp,jp)-p-q-(q+1)//2
                            assert slack_U>=0 and slack_V>=0
                            envelope.append({'state':(c,j),'action':(m,a,q,p),
                                             'next':(cp,jp),'slack_U':slack_U,'slack_V':slack_V})
    royalty=[]
    for c in CAPS:
        for j in STAGES:
            for action,nxt in royalty_oracle((c,j,0),Fraction(1)):
                slack=1+pot(W,c,j)-pot(W,nxt[0],nxt[1])-action[2]
                assert slack>=0
                royalty.append({'state':(c,j),'action':action,'next':nxt,'slack_W':slack})
    capped=[]
    for c in CAPS:
        for j in STAGES:
            for d in (range(4) if j==3 else (0,)):
                # B=3 is immaterial to the potential, which ignores the new cap.
                for action,nxt in capped_oracle((c,j,d,0),3):
                    slack=2+pot(U,c,j)-pot(U,nxt[0],nxt[1])-action[2]-action[3]
                    assert slack>=0
                    capped.append({'state':(c,j,d),'action':action,'next':nxt,'slack_U':slack})
    assert len(envelope)==72
    return {'U':U,'V':V,'W':W,'bounty_envelope':envelope,
            'unit_royalty':royalty,'capped_local':capped,
            'coverage':'Physical budget implies q<=3 and p<=4. The bounty envelope drops only the remaining-debt bound. Capped min(q,d) has no new local value once d>=3, so d=0..3 covers all local payment shapes.'}


def check_formulas(result):
    counts=defaultdict(int)
    for row in result['bounty']:
        H,B,mandatory=row['H'],row['B'],row['mandatory']
        expected=set()
        if H>=3 and not mandatory:
            expected={(Q,Fraction(B)) for Q in range(2*H-5)
                      if B+Q+(Q+1)//2 <= 3*H-7}
        assert set(row['installed_outcomes'])==expected
        counts['bounty_complete_frontier_instances']+=1
        assert row['all_max']==max([H]+[q for q,p in expected])
    for row in result['capped']:
        H,B,mandatory=row['H'],row['B'],row['mandatory']
        expected={(Q,Fraction(B)) for Q in range(B,2*H-5-B)} if H>=B+3 and not mandatory else set()
        assert set(row['installed_outcomes'])==expected
        assert row['all_max']==max([H]+[q for q,p in expected])
        counts['capped_complete_frontier_instances']+=1
    for row in result['royalty']:
        H,mandatory,rho=row['H'],row['mandatory'],row['rho']
        expected=None if H<3 or mandatory else (2*H-6 if rho==0 else H-3)
        assert row['installed_max']==expected
        assert row['all_max']==max(H,expected if expected is not None else H)
        counts['royalty_optimum_instances']+=1
    for row in result['copying']:
        if row['gamma']<=2:
            assert row['required_installed_max']==row['optional_installed_max']
            counts['copy_slack_optimum_instances']+=1
    for row in result['kernels']:
        expected={(4,j,0) for j in (0,1,2)}
        if row['rho']<=1:
            expected.add((4,3,0))
        assert set(row['kernel'])==expected
        counts['base_kernel_boundary_instances']+=1
    for row in result['retained_kernels']:
        assert set(row['kernel'])=={(4,j,0) for j in STAGES}
        counts['retained_kernel_instances']+=1
    return dict(counts)


def capped_witness(H,B):
    initial=(4,0,0,0)
    oracle=lambda s:capped_oracle(s,B)
    solver=backward(initial,oracle,bounty_terminal(True))
    value,_=solver(H,initial)
    if value is None:
        return None
    state=initial
    rows=[]
    for t in range(H):
        best=solver(H-t,state)[0]
        for action,nxt in oracle(state):
            future,_=solver(H-t-1,nxt)
            if future is not None and action[2]+future==best:
                rows.append({'t':t,'state':state,'action':action,'next':nxt})
                state=nxt
                break
        else:
            raise AssertionError('No capped witness')
    return {'Q':value,'P':sum(x['action'][3] for x in rows),'history':rows}


def serial(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {str(k):serial(v) for k,v in value.items()}
    if isinstance(value, (tuple, list)):
        return [serial(v) for v in value]
    return value


def run(preview=False):
    HMAX = 8 if preview else 12
    BMAX = 6 if preview else 12
    totals = defaultdict(int)
    result = {'author':'Komorebi P.', 'scope':{'H': [0,HMAX], 'B': [0,BMAX]},
              'bounty':[], 'capped':[], 'royalty':[], 'copying':[], 'kernels':[], 'retained_kernels':[], 'witnesses':{}}
    # Complete fixed-bounty action catalogue, including low-capacity states.
    for B in range(BMAX+1):
        for c in CAPS:
            for j in STAGES:
                for debt in (range(B+1) if j == 3 else (0,)):
                    for mandatory in (False, True):
                        state = (c,j,debt,0)
                        a = bounty_actions(state,B,mandatory)
                        b = bounty_oracle(state,B,mandatory)
                        assert len(a) == len(set(a)) and set(a) == set(b)
                        totals['bounty_catalogues'] += 1
                        totals['bounty_catalogue_actions'] += len(a)
    for B in range(BMAX+1):
        for mandatory in (False, True):
            initial=(4,0,0,0)
            actions=lambda s: bounty_actions(s,B,mandatory)
            oracle=lambda s: bounty_oracle(s,B,mandatory)
            solvers={mode:backward(initial,oracle,bounty_terminal(mode)) for mode in (None,False,True)}
            for H, layer in enumerate(forward_layers(initial,actions,HMAX)):
                for (state,Q,P) in layer:
                    c,j,debt,copied=state
                    assert P+debt == (B if j == 3 else 0)
                    assert 0 <= debt <= B and 0 <= Q <= 3*H and copied == 0
                stats={mode:terminal_stats(layer,bounty_terminal(mode)) for mode in (None,False,True)}
                for mode, st in stats.items():
                    bmax,bcount=solvers[mode](H,initial)
                    assert (st['max_Q'],st['count']) == (bmax,bcount)
                    totals['bounty_forward_backward_cases'] += 1
                installed=stats[True]
                row={'H':H,'B':B,'mandatory':mandatory,'all_max':stats[None]['max_Q'],
                     'installed_max':installed['max_Q'],'installed_outcomes':sorted(installed['outcomes']),
                     'installed_histories':installed['count'],'all_histories':stats[None]['count']}
                result['bounty'].append(row)
                if not preview and H <= 4 and B in (0,1,2,4):
                    actual, visited = full_histories(initial,oracle,H,bounty_terminal())
                    assert actual == stats[None]['outcomes']
                    totals['bounty_full_history_cases'] += 1
                    totals['bounty_full_histories_visited'] += visited
    # Capped use compensation: cap is contingent, and paid only upon installed use.
    for B in range(BMAX+1):
        for c in CAPS:
            for j in STAGES:
                for cap in (range(B+1) if j==3 else (0,)):
                    for mandatory in (False,True):
                        state=(c,j,cap,0)
                        aa=capped_actions(state,B,mandatory); bb=capped_oracle(state,B,mandatory)
                        assert len(aa)==len(set(aa)) and set(aa)==set(bb)
                        totals['capped_catalogues']+=1
        for mandatory in (False,True):
            initial=(4,0,0,0)
            actions=lambda s:capped_actions(s,B,mandatory)
            oracle=lambda s:capped_oracle(s,B,mandatory)
            solvers={mode:backward(initial,oracle,bounty_terminal(mode)) for mode in (None,False,True)}
            for H,layer in enumerate(forward_layers(initial,actions,HMAX)):
                for state,Q,P in layer:
                    assert P+state[2]==(B if state[1]==3 else 0)
                stats={mode:terminal_stats(layer,bounty_terminal(mode)) for mode in (None,False,True)}
                for mode,st in stats.items():
                    assert (st['max_Q'],st['count'])==solvers[mode](H,initial)
                    totals['capped_forward_backward_cases']+=1
                result['capped'].append({'H':H,'B':B,'mandatory':mandatory,
                    'all_max':stats[None]['max_Q'],'installed_max':stats[True]['max_Q'],
                    'installed_outcomes':sorted(stats[True]['outcomes']),
                    'installed_histories':stats[True]['count'],'all_histories':stats[None]['count']})
                if not preview and H<=4 and B in (0,1,2,4):
                    actual,visited=full_histories(initial,oracle,H,bounty_terminal())
                    assert actual==stats[None]['outcomes']
                    totals['capped_full_history_cases']+=1
                    totals['capped_full_histories_visited']+=visited
    # Royalty continuation via two unrelated finite-graph procedures.
    for rho in (Fraction(0),Fraction(1,2),Fraction(1),Fraction(3,2),Fraction(2)):
        for c in CAPS:
            for j in STAGES:
                for mandatory in (False,True):
                    s=(c,j,0)
                    aa=royalty_actions(s,rho,mandatory); bb=royalty_oracle(s,rho,mandatory)
                    assert len(aa)==len(set(aa)) and set(aa)==set(bb)
                    totals['royalty_catalogues'] += 1
        kernel, deletion=kernel_delete(rho)
        assert kernel == kernel_cycles(rho)
        result['kernels'].append({'rho':rho,'kernel':sorted(kernel),'deletion':deletion})
        totals['kernel_comparisons'] += 1
        for c in CAPS:
            for j in STAGES:
                for mandatory in (False,True):
                    state=(c,j,0)
                    aa=retained_actions(state,rho,mandatory); bb=retained_oracle(state,rho,mandatory)
                    assert len(aa)==len(set(aa)) and set(aa)==set(bb)
                    totals['retained_catalogues']+=1
        rk,rd=kernel_delete(rho,True)
        assert rk==kernel_cycles(rho,True)
        result['retained_kernels'].append({'rho':rho,'kernel':sorted(rk),'deletion':rd})
        totals['retained_kernel_comparisons']+=1
    for rho in (Fraction(0),Fraction(1)):
        kernel,_=kernel_delete(rho)
        for mandatory in (False,True):
            initial=(4,0,0)
            actions=lambda s:royalty_actions(s,rho,mandatory)
            oracle=lambda s:royalty_oracle(s,rho,mandatory)
            terminals={mode:(lambda s,mode=mode:s in kernel and (mode is None or (s[1]==3)==mode))
                       for mode in (None,False,True)}
            solvers={mode:backward(initial,oracle,terminals[mode]) for mode in terminals}
            for H,layer in enumerate(forward_layers(initial,actions,HMAX)):
                stats={mode:terminal_stats(layer,terminals[mode]) for mode in terminals}
                for mode,st in stats.items():
                    assert (st['max_Q'],st['count']) == solvers[mode](H,initial)
                    totals['royalty_forward_backward_cases']+=1
                result['royalty'].append({'rho':rho,'H':H,'mandatory':mandatory,
                    'all_max':stats[None]['max_Q'],'installed_max':stats[True]['max_Q'],
                    'installed_outcomes':sorted(stats[True]['outcomes']),
                    'installed_histories':stats[True]['count'],'all_histories':stats[None]['count']})
                if not preview and H <= 4:
                    actual,visited=full_histories(initial,oracle,H,terminals[None])
                    assert actual==stats[None]['outcomes']
                    totals['royalty_full_history_cases']+=1
                    totals['royalty_full_histories_visited']+=visited
    # Copying consumes capacity without adding it. Aggregate claim is conserved.
    if not preview:
        for gamma in (0,1,2,3):
            for B in (0,2,4):
                for c in CAPS:
                    for j in STAGES:
                        for debt in (range(B+1) if j==3 else (0,)):
                            for copied in (0,1):
                                for mandatory in (False,True):
                                    s=(c,j,debt,copied)
                                    aa=bounty_actions(s,B,mandatory,gamma)
                                    bb=bounty_oracle(s,B,mandatory,gamma)
                                    assert len(aa)==len(set(aa)) and set(aa)==set(bb)
                                    totals['copy_catalogues']+=1
                for mandatory in (False,True):
                    initial=(4,0,0,0)
                    actions=lambda s:bounty_actions(s,B,mandatory,gamma)
                    oracle=lambda s:bounty_oracle(s,B,mandatory,gamma)
                    terms={(inst,req):bounty_terminal(inst,req) for inst in (None,False,True) for req in (False,True)}
                    solvers={key:backward(initial,oracle,term) for key,term in terms.items()}
                    baseline=list(forward_layers(initial,lambda s:bounty_actions(s,B,mandatory),8))
                    for H,layer in enumerate(forward_layers(initial,actions,8)):
                        stats={key:terminal_stats(layer,term) for key,term in terms.items()}
                        for key,st in stats.items():
                            assert (st['max_Q'],st['count'])==solvers[key](H,initial)
                            totals['copy_forward_backward_cases']+=1
                        for inst in (None,False,True):
                            base=terminal_stats(baseline[H],bounty_terminal(inst))
                            assert set(stats[(inst,False)]['outcomes'])==set(base['outcomes'])
                            assert set(stats[(inst,True)]['outcomes'])<=set(base['outcomes'])
                            if inst is True and gamma<=2:
                                assert set(stats[(inst,True)]['outcomes'])==set(base['outcomes'])
                            totals['copy_outcome_inclusion_cases']+=1
                        for state,Q,P in layer:
                            assert P+state[2]==(B if state[1]==3 else 0)
                        result['copying'].append({'gamma':gamma,'B':B,'H':H,'mandatory':mandatory,
                            'optional_installed_max':stats[(True,False)]['max_Q'],
                            'required_installed_max':stats[(True,True)]['max_Q'],
                            'required_installed_outcomes':sorted(stats[(True,True)]['outcomes']),
                            'required_all_max':stats[(None,True)]['max_Q']})
        # Divisible allocation inside an aggregate payment, with no duplicate issuance.
        for B in range(13):
            for already_paid in range(B+1):
                remaining=Fraction(B-already_paid)
                children=(remaining/2,remaining/2)
                assert sum(children)==remaining
                for payment in range(B-already_paid+1):
                    balances=tuple(x-Fraction(payment,2) for x in children)
                    assert min(balances)>=0 and sum(balances)+payment+already_paid==B
                    totals['split_ledger_cases']+=1
    for H,B in ((3,2),(4,2),(7,4),(8,4),(9,4)):
        if H<=HMAX and B<=BMAX:
            result['witnesses'][f'H{H}_B{B}']=witness(H,B)
    if not preview:
        result['witnesses']['capped_H7_B4']=capped_witness(7,4)
        result['witnesses']['required_copy_H4_B0_gamma3']=witness(4,0,gamma=3,required_copy=True)
        result['witnesses']['required_copy_H3_B2_gamma2']=witness(3,2,gamma=2,required_copy=True)
        result['local_certificates']=local_certificates()
        result['formula_checks']=check_formulas(result)
    result['counts']=dict(totals)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--preview',action='store_true')
    parser.add_argument('--output',type=Path,default=OUT)
    args=parser.parse_args()
    result=run(args.preview)
    if args.preview:
        print(json.dumps(serial({'bounty':[r for r in result['bounty'] if not r['mandatory'] and r['B'] in (0,2,4)],
            'capped':[r for r in result['capped'] if not r['mandatory']],
            'royalty':[r for r in result['royalty'] if not r['mandatory']],
            'kernels':result['kernels'],'retained_kernels':result['retained_kernels'],'counts':result['counts']}),indent=2))
        return
    output=args.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    (output/'integrated_results.json').write_text(json.dumps(serial(result),indent=2)+'\n')
    inputs=['manuscript_v04/notes/TARGET.md','manuscript_v04/notes/BASE_CHECKPOINT.json',
            'manuscript_v04/checks/verify_integrated.py',
            'manuscript_v04/notes/CONVENTION_REVISIONS.md']
    provenance={'author':'Komorebi P.','source_hashes':[{'path':p,'sha256':hashlib.sha256((ROOT/p).read_bytes()).hexdigest()} for p in inputs],
        'arithmetic':'Exact integers and fractions.Fraction; no random sampling or floating arithmetic.',
        'independence':'Residual-budget actions versus rectangular direct-predicate enumeration; forward outcome/count DP versus backward maxima/counts; short explicit histories; kernel deletion versus cycle reachability.',
        'base':'MSII-V04-INTEGRATED'}
    (output/'integrated_provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')
    print(json.dumps({'status':'finite checks passed','counts':result['counts'],'formula_checks':result['formula_checks'],'local_certificate_counts':{k:len(result['local_certificates'][k]) for k in ('bounty_envelope','unit_royalty','capped_local')},'result_files':['integrated_results.json','integrated_provenance.json']}))


if __name__=='__main__':
    main()
