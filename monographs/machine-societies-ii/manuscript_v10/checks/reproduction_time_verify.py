#!/usr/bin/env python3
"""Exact finite checks for productive reproduction and continuing claims.

Author: Komorebi P. Only standard-library integer and Fraction arithmetic is
used for mathematical comparisons. This is finite evidence, not a proof.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import hashlib
import json
from math import factorial
from pathlib import Path


def require(condition, message, case):
    if not condition:
        raise AssertionError(f"{message}: {case!r}")


def upkeep(n, m, gamma):
    return m*n + gamma*n*(n-1)//2


def service_formula(n, R, a, m, gamma, startup=0):
    return min(a*n, R-upkeep(n,m,gamma)-startup)


def service_oracle(n, R, a, m, gamma, startup=0):
    # Independently form every nonnegative integer service quantity and check
    # its processor/resource inequalities; the formula is not used here.
    return tuple(q for q in range(R+1)
                 if q <= a*n and q + m*n + gamma*sum(range(n)) + startup <= R)


def population_checks():
    records = []
    for R,a,m,gamma in product(range(21),range(1,6),range(1,4),range(4)):
        viable = [n for n in range(R//m+1) if service_oracle(n,R,a,m,gamma)]
        values = {n:max(service_oracle(n,R,a,m,gamma)) for n in viable}
        require(all(values[n]==service_formula(n,R,a,m,gamma) for n in viable),
                "Service formula disagrees with action catalogue", (R,a,m,gamma))
        crossing = max(n for n in range(R//m+1)
                       if a*n+upkeep(n,m,gamma)<=R)
        candidates = [n for n in (crossing,crossing+1) if n in values]
        predicted = [n for n in candidates if values[n]==max(values[j] for j in candidates)]
        actual = [n for n in viable if values[n]==max(values.values())]
        require(predicted==actual,"Population argmax mismatch",(R,a,m,gamma))
        records.append([R,a,m,gamma,viable[-1],crossing,actual,max(values.values())])
    return records


def copy_dp(n,R,a,m,gamma,kappa,H,delta,terminal,copy):
    @lru_cache(None)
    def value(t,population):
        if t==H:
            return F(0) if terminal==0 else F(population*population,2)
        startup = kappa if copy and t==0 else 0
        next_population = population+1 if copy and t==0 else population
        actions = service_oracle(population,R,a,m,gamma,startup)
        require(bool(actions),"No service action in purported feasible copy case",
                (n,R,a,m,gamma,kappa,H,delta,terminal,copy,t,population))
        return max(F(q)+delta*value(t+1,next_population) for q in actions)
    return value(0,n)


def copy_checks():
    digest=hashlib.sha256(); count=0
    for R,a,m,gamma in product(range(9),range(1,4),range(1,3),range(3)):
        for n in range(1,R//m+1):
            if upkeep(n+1,m,gamma)>R:
                continue
            for kappa in range(4):
                if upkeep(n,m,gamma)+kappa>R:
                    continue
                for H,delta,terminal in product(range(1,5),(F(0),F(1,2),F(1)),(0,1)):
                    L=service_formula(n,R,a,m,gamma)-service_formula(n,R,a,m,gamma,kappa)
                    change=service_formula(n+1,R,a,m,gamma)-service_formula(n,R,a,m,gamma)
                    Wchange=F(0) if terminal==0 else F((n+1)**2-n*n,2)
                    formula=-L+change*sum((delta**t for t in range(1,H)),F(0))+delta**H*Wchange
                    actual=(copy_dp(n,R,a,m,gamma,kappa,H,delta,terminal,True)
                            -copy_dp(n,R,a,m,gamma,kappa,H,delta,terminal,False))
                    case=(R,a,m,gamma,n,kappa,H,str(delta),terminal)
                    require(formula==actual,"Copy comparison mismatch",case)
                    digest.update(json.dumps([case,str(actual)],separators=(",",":")).encode())
                    count+=1
    # Fully expand ordinary service histories in the named example, rather
    # than relying only on the dynamic program or marginal formula.
    named=[]; histories=0
    for H in range(1,5):
        delta=F(1,2); values=[]
        for copying in (False,True):
            catalogues=[]
            for t in range(H):
                pop=2 if t==0 or not copying else 3
                cost=12 if t==0 and copying else 0
                catalogues.append(service_oracle(pop,20,4,1,1,cost))
            all_values=[]
            for service in product(*catalogues):
                all_values.append(sum((delta**t*q for t,q in enumerate(service)),F(0)))
                histories+=1
            values.append(max(all_values))
        gain=values[1]-values[0]
        require(gain==(-F(3)+4*sum((delta**t for t in range(1,H)),F(0))),
                "Named copy-history mismatch",H)
        named.append({"H":H,"without_copy":str(values[0]),"with_copy":str(values[1]),"gain":str(gain)})
    return {"comparisons":count,"ordered_case_digest":digest.hexdigest(),
            "named_full_history_count":histories,"named_example":named}


def funding_checks():
    count=0; feasible=0; digest=hashlib.sha256()
    for T in range(4):
        for g,p in product(product(range(3),repeat=T),repeat=2):
            for reserve,K in product(range(4),repeat=2):
                balance=reserve-K; simulated=(balance>=0)
                for income,payment in zip(g,p):
                    balance+=income-payment
                    if balance<0: simulated=False
                prefix=(reserve>=K and all(sum(p[:j])<=reserve-K+sum(g[:j])
                                          for j in range(1,T+1)))
                case=(T,g,p,reserve,K)
                require(simulated==prefix,"Prefix funding mismatch",case)
                digest.update(json.dumps([case,simulated],separators=(",",":")).encode())
                count+=1; feasible+=int(simulated)
    # Discounting equality is explicitly not a funding criterion.
    g=(0,4); p=(2,0); discount=F(1,2)
    require(sum(discount**t*g[t] for t in range(2))==
            sum(discount**t*p[t] for t in range(2)),"PV equality example failed",None)
    require(p[0]>g[0],"PV example lost its first-period shortfall",None)
    balance=0; first_failure=None
    for t in range(1,6):
        balance+=(10 if t<=2 else 0)-5
        if balance<0 and first_failure is None: first_failure=t
    require(first_failure==5,"Obsolescence reserve example failed",first_failure)
    return {"comparisons":count,"feasible_cases":feasible,
            "ordered_case_digest":digest.hexdigest(),
            "equal_discounted_values_first_period_shortfall":2,
            "two_period_surplus_constant_award_first_failure":first_failure}


def marginal_permutations(n,values):
    totals=[F(0) for _ in range(n)]; order_count=0
    for order in permutations(range(n)):
        mask=0; previous=values[0]
        for i in order:
            mask|=1<<i
            totals[i]+=values[mask]-previous
            previous=values[mask]
        order_count+=1
    return [x/order_count for x in totals],order_count


def marginal_subsets(n,values):
    shares=[]
    for i in range(n):
        total=F(0)
        for mask in range(1<<n):
            if mask>>i&1: continue
            size=mask.bit_count()
            coefficient=F(factorial(size)*factorial(n-size-1),factorial(n))
            total+=coefficient*(values[mask|1<<i]-values[mask])
        shares.append(total)
    return shares


def attribution_checks():
    records=[]; orders=0; splits=0
    for n in range(1,6):
        for family in ("substitutes","complements","coverage","additive_synergy"):
            values=[]
            for mask in range(1<<n):
                members=[i for i in range(n) if mask>>i&1]
                if family=="substitutes": val=int(bool(members))
                elif family=="complements": val=int(mask==(1<<n)-1)
                elif family=="coverage":
                    covered=set()
                    for i in members: covered.update((i,(i+1)%(n+1)))
                    val=sum(j+1 for j in covered)
                else: val=sum(i+1 for i in members)+(2 if n>=2 and mask&3==3 else 0)
                values.append(F(val))
            require(values[0]==0,"Non-normalized attribution fixture",(n,family))
            require(all(values[mask]<=values[mask|1<<i] for mask in range(1<<n)
                        for i in range(n)),"Nonmonotone attribution fixture",(n,family))
            phi,number=marginal_permutations(n,values); orders+=number
            require(phi==marginal_subsets(n,values),"Attribution oracle mismatch",(n,family))
            require(all(x>=0 for x in phi) and sum(phi)==values[-1],
                    "Attribution conservation failed",(n,family))
            for rho,k,i in product((F(0),F(1,3),F(1)),range(1,5),range(n)):
                weights=[F(j,k*(k+1)//2) for j in range(1,k+1)]
                require(sum(rho*phi[i]*w for w in weights)==rho*phi[i],
                        "Successor split changed aggregate award",(n,family,rho,k,i))
                splits+=1
            records.append({"n":n,"family":family,"total":str(values[-1]),
                            "shares":[str(x) for x in phi]})
    duplicate=[]
    for k in range(1,7):
        n=k+1; s=F(7,3); values=[F(0)]+[s]*((1<<n)-1)
        phi,number=marginal_permutations(n,values);orders+=number
        require(phi==marginal_subsets(n,values),"Duplicate-name oracle mismatch",k)
        require(sum(phi[:k])==F(k,k+1)*s,"Duplicate-name share mismatch",k)
        duplicate.append({"copies":k,"aggregate_share":str(sum(phi[:k])),
                          "class_aggregated_share":str(s/2)})
    example,_=marginal_permutations(2,list(map(F,(0,10,15,15))))
    require(example==[F(5),F(10)],"Successor-method example mismatch",example)
    return {"games":len(records),"permutations_evaluated":orders,
            "successor_split_checks":splits,"records":records,
            "duplicate_name_cases":duplicate,"successor_method_shares":[str(x) for x in example]}


def terminal_dp(H,theta,delta,W,start):
    @lru_cache(None)
    def value(t,x):
        if t==H: return W[x]
        stay=F(x+1)+delta*value(t+1,x)
        search=delta*(theta*value(t+1,(x+1)%3)+(1-theta)*value(t+1,0))
        return max(stay,search)
    return value(0,start)


def terminal_trees(H,theta,delta,W,Wtilde,start):
    # Explicit complete state/action-history trees. Distinct observed next
    # states have separate continuations, even at probability zero or one.
    # Coincident successor states share one continuation: the hidden event
    # label is not an observation. No maximization or payoff deduplication
    # is performed before the full tree is valued.
    def visit(t,x):
        if t==H: return [(W[x],Wtilde[x])]
        answer=[]
        for true,approx in visit(t+1,x):
            answer.append((F(x+1)+delta*true,F(x+1)+delta*approx))
        next_success=(x+1)%3
        if next_success==0:
            # Both outcomes have the same observed state/action history.
            for true,approx in visit(t+1,0):
                answer.append((delta*true,delta*approx))
        else:
            left=visit(t+1,next_success);right=visit(t+1,0)
            for (lt,la),(rt,ra) in product(left,right):
                answer.append((delta*(theta*lt+(1-theta)*rt),
                               delta*(theta*la+(1-theta)*ra)))
        return answer
    return visit(0,start)


def terminal_checks():
    count=0; trees=0; digest=hashlib.sha256(); max_regret=F(0)
    W_vectors=[tuple(map(F,x)) for x in ((0,0,0),(0,2,4),(4,0,3))]
    for H,theta,delta,W,epsilon,signs,start in product(
            range(4),(F(0),F(1,2),F(1)),(F(0),F(1,2),F(1)),
            W_vectors,(F(0),F(1,2)),tuple(product((-1,1),repeat=3)),range(3)):
        Wtilde=tuple(w+epsilon*s for w,s in zip(W,signs))
        full=terminal_trees(H,theta,delta,W,Wtilde,start);trees+=len(full)
        true=max(v for v,_ in full); approx=max(v for _,v in full)
        require(true==terminal_dp(H,theta,delta,W,start),"True terminal DP mismatch",(H,theta,delta,W,start))
        require(approx==terminal_dp(H,theta,delta,Wtilde,start),"Approximate terminal DP mismatch",(H,theta,delta,Wtilde,start))
        loss=true-min(v for v,z in full if z==approx)
        bound=delta**H*epsilon
        require(abs(true-approx)<=bound,"Terminal value error bound failed",(H,theta,delta,W,Wtilde,start))
        require(0<=loss<=2*bound,"Terminal policy regret bound failed",(H,theta,delta,W,Wtilde,start))
        max_regret=max(max_regret,loss)
        digest.update(json.dumps([H,str(theta),str(delta),list(map(str,W)),str(epsilon),signs,start,
                                  str(true),str(approx),str(loss)],separators=(",",":")).encode())
        count+=1
    require(count==5184 and trees==46224,"Frozen terminal population count mismatch",(count,trees))
    require(F(4)+F(1,2)*4>5,"Named terminal option example failed",None)
    # Tight regret example: true terminal values (0,2), approximations (1,1),
    # zero current reward, delta=1. A tie can select the inferior endpoint.
    sharp={"true_values":["0","2"],"approximate_values":["1","1"],
           "epsilon":"1","worst_maximizer_regret":"2"}
    return {"cases":count,"complete_trees_valued_across_cases":trees,
            "ordered_case_digest":digest.hexdigest(),"largest_observed_regret":str(max_regret),
            "named_option_totals":["5","6"],"sharp_bound_example":sharp}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    path=args.output/"results.json"
    if path.exists(): raise RuntimeError("Refusing to replace a recorded result")
    populations=population_checks()
    result={"claim_id":"MSII_V10_REPRODUCTION_TIME","arithmetic":"exact integers and fractions.Fraction",
            "population":{"cases":len(populations),"records":populations},
            "copy":copy_checks(),"funding":funding_checks(),
            "attribution":attribution_checks(),"terminal":terminal_checks(),
            "status":"all declared finite assertions passed",
            "limits":"Finite checks do not prove all real parameters, unbounded horizons, empirical validity, legitimate attribution, or physical storage. Universal conclusions use the accompanying proofs."}
    path.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"status":result["status"],"population_cases":len(populations),
        "copy_comparisons":result["copy"]["comparisons"],
        "copy_explicit_service_histories":result["copy"]["named_full_history_count"],
        "funding_comparisons":result["funding"]["comparisons"],
        "attribution_games":result["attribution"]["games"],
        "attribution_permutations":result["attribution"]["permutations_evaluated"],
        "terminal_cases":result["terminal"]["cases"],
        "terminal_complete_trees":result["terminal"]["complete_trees_valued_across_cases"]},indent=2))


if __name__=="__main__":main()
