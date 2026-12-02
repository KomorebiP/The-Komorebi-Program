# Fixed aligned-local causal rational models
Author: Komorebi P.

CLASSICAL / EXACT under the stated model assumptions: let A=P_a/Q_a and
B=P_b/Q_b in Q[[x]], with P_a,P_b,Q_a,Q_b in Q[x] and both denominator
constant terms nonzero. Define v(0)=infinity and v(A) as its first nonzero
coefficient index. A regular rational H with B=H*A exists exactly when
B=0, or A is nonzero and v(B)>=v(A).

Necessity: a nonzero regular H has nonnegative valuation and the field has
no zero divisors. Thus v(H*A)=v(H)+v(A)>=v(A). If A=0, H*A=0.
Sufficiency: for B=0 take H=0, including A=0. Otherwise put s=v(A),
N=(P_b*Q_a)/x^s and D=(Q_b*P_a)/x^s. The valuation inequality makes N a
polynomial; D(0) is nonzero. Hence H=N/D is regular and satisfies
N*P_a*Q_b=D*P_b*Q_a. Coefficient comparison proves
b_n=sum(j=0..n)h_j*a_(n-j) for every n>=0. Offsets label the two local
origins separately and do not assert an equality at a common absolute index.

The separate certificate checker compares both endpoints against retained
expected models and bindings, recomputes authored model SHA-256, then checks
the polynomial identity and denominator guard, or the valuation obstruction.
Original arrays are retained, including common factors and finite starts.
Record receipts bind stored term data; the additional model receipt binds
the exact identifier, origin and original P/Q arrays. Hashes are source
bindings, not mathematical proofs of external sequence identity.

The authored P/Q constructions retain their SFA-11 and SFA-12 proofs. An
archived endpoint retains CONDITIONAL external OEIS identification. This
criterion concerns fixed models, not all solutions of another recurrence.
No modular cancellation or universal singular solution-space transfer follows.
Finite audits check the implementation only; they do not establish the
unrestricted argument above by prefix fitting. No novelty is claimed.
