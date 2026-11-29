# UWS-01: exact contracts for the unified workspace

Author: Komorebi P.

## UWS-01-T01. Causal fixed-model membership (EXACT)

Let A=P/Q and B=R/S belong to Q[[x]], with P,Q,R,S in Q[x] and
Q(0)S(0) nonzero. There exists H in Q(x), regular at zero, such that HA=B,
if and only if B=0 or A is nonzero and ord_x(B)>=ord_x(A).
For nonzero endpoints H=B/A proves sufficiency; additivity of the order of
nonzero series proves necessity. The zero target admits H=0. A zero source
cannot reach a nonzero target.

An explicit witness N/D is accepted only after checking D(0) nonzero and
N P S = D R Q by exact integer cross-products. Archived offsets are retained
as metadata: both endpoints use aligned local index k=0. This does not shift
them to a shared absolute OEIS index or give a universal operator on solution
spaces.

## UWS-01-T02. Four-lane endpoint classification (inherited EXACT scope)

Use the recovered Round II grammar: all four aligned local source lanes are
available; rational polynomial-in-lane-index forward shifts are allowed;
target lanes are reconstructed independently. Reduce each endpoint P/Q first.
For Q(x)=E(x^2)+x O(x^2), define its normalized two-lane denominator by the
even polynomial lcm(Q(x),Q(-x)), replacing x^2 by y. Applying this operation
twice gives D4. Opposite roots contribute their maximum multiplicity, not
the sum. Set h=max(0,deg P-deg Q+1), with h=0 for P=0, and h4=ceil(h/4).

The inherited polynomial packet predicate is rad(D4(B)) | D4(A), with the
additional inequality h4(A)>=h4(B) in full-index scope. Tail scope omits that
inequality. The union displayed here is T01 OR this packet predicate; T01
continues to use full causal membership even when the packet branch uses
tail scope. The full and tail unions are alternative sets and are not added.

All 41,013 raw endpoint presentations are additionally checked to be reduced.
Constant polynomial cases are immediate. Otherwise a degree-preserving reduction
of both polynomials with gcd 1 over a prime field excludes a nonconstant common
factor over Q by Gauss. The bounded v2 check uses an independent binary Euclidean
algorithm or SymPy 1.14.0 finite-field gcd; the earlier v1 run hit its 90-second
cap and remains inconclusive, preserved alongside the completed v2 run.

The dependency is the archived Round II consolidation proof, copied without
alteration to inputs/round2-proofs.md. This release preserves its quantified
grammar; it does not claim completeness for arbitrary sequence operators.
The browser certificate checks reduced endpoint cross-products, both dyadic
mapping identities, gcd/radical identities, exact pseudo-division and the
transient predicate. It certifies endpoint membership or its obstruction,
not an explicit packet operator. The finite independent index check covers
all 41,013 label bindings, 12,958 denominator bindings, 53,926 admitted class
edges and all omitted candidate incidences under its exact necessary sieves.

## UWS-01-T03. Modular witnesses and obstructions (EXACT algebra)

Let p be prime, k>=1, and A=P/Q, B=R/S over (Z/p^k Z)[[x]], with
Q(0), S(0) units. If P=0 at this precision, membership holds exactly when
R=0. Otherwise let s=min(k,min_i v_p(P_i))<k, h=k-s and P=p^s P'.
The primitive polynomial P' factors W U modulo p^h, where W is monic,
W mod p=x^v and U(0) is a unit. This is CU1-T05, with the digit construction
in the preserved source inputs/congruence-v1-proofs.md.

Necessarily R is coefficientwise divisible by p^s. Write R=p^s R'.
Membership is equivalent to the vanishing of the monic remainder of R' by
W modulo p^h. Indeed x is nilpotent in the monic quotient by W, so formal
series evaluation is defined there and all formal units remain units.
If R'=WV, H=VQ/(US) has unit denominator constant and HA=B modulo p^h
after cancellation. Multiplication by p^s gives the original identity modulo
p^k; arbitrary coefficient lifts of H are sufficient. A nonzero remainder
is a checked obstruction. No division by a nonunit is used.

For pairwise coprime prime powers, membership holds exactly at every factor
(CU2-T02). Lift numerators and denominators separately by coefficientwise
CRT, padding with zeros. The lifted denominator constant is a unit, and
the cross-product identity holds modulo their product. The positive browser
checker verifies N P S = D R Q modulo m and all three denominator-unit
guards. The obstruction checker verifies its stated factorization and monic
remainder without rerunning discovery. Residues must be normalized at the
claimed precision; noncanonical forged remainders are rejected.

The index has 16 declared moduli. All class incidences, eligible label
assignments, nonself counts and intersections with T01 are independently
recounted. Modulo 900 there are 984,131,333 pairs, including 27,041 outside
T01. This is not a claim that these pairs lie outside T02's full union.
A114969 is excluded from the even-modulus cohorts by its denominator-unit
guard. An excluded cohort endpoint is not a negative membership theorem.

## Counting and evidence contract

Labels, canonical rational functions, formula representations, certificate
records, ordered endpoint pairs and label-modulus instances are distinct
units. The 41,013 model labels represent 40,989 distinct aligned rational
functions. Counts omit self pairs and retain distinct labels even if their
models coincide. UWS-01 adds no OEIS labels: coverage remains 89,624/401,918,
with 978 admissions. The full union is 1,419,567,794 pairs; the alternative
tail union is 1,432,502,749. The causal subfamily has 1,359,887,866 pairs.
Neither the modular counts nor different moduli are summed with these sets.

The algebraic contracts are EXACT within their stated domains. OEIS source
identities remain CONDITIONAL. The independent executable checks are
COMPUTATIONAL evidence over their explicitly enumerated finite populations.
Archived display-name metadata matches the pinned Stage22 ID and offset;
that join is not an independent proof of a complete P/Q source identity.
Browser resource limits return unavailable, never a mathematical exclusion.
No new Lean compilation, universal solution-space transfer, historical
novelty, or solved-conjecture claim is made.
