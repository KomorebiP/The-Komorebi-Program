# Fixed-model causal witnesses

Author: Komorebi P.

## Exact statement over Q

Let P_s,Q_s,P_t,Q_t belong to Z[x], with Q_s(0)Q_t(0) nonzero. Define the
fixed aligned-local rational formal series A=P_s/Q_s and B=P_t/Q_t in Q[[x]].
For A nonzero, a regular rational H with H*A=B exists exactly when B=0 or
ord_x(B)>=ord_x(A). For A=0 it exists exactly when B=0. These statements
concern fixed objects, not universal maps between recurrence solution spaces.

If A and B are nonzero and v=ord_x(P_s)<=ord_x(P_t), set

```text
N = (P_t*Q_s)/x^v
D = (Q_t*P_s)/x^v.
```

Both divisions are exact polynomial divisions. The constant term of D is
Q_t(0) times the first nonzero coefficient of P_s, so it is nonzero. Consequently
H=N/D belongs to Q[[x]] and is rational. Commutativity gives the certificate

```text
N*P_s*Q_t = D*P_t*Q_s.
```

Cross multiplication with Q_s(0),Q_t(0),D(0) nonzero proves H*A=B. Coprime
reduction is unnecessary. If B=0 choose N=0,D=1, including A=B=0. If A=0 and
B is nonzero no multiplier can work. For nonzero A and B, the quotient B/A is
forced; its valuation is ord_x(B)-ord_x(A), giving necessity of the criterion.

## Index and source conventions

P and Q use ascending polynomial powers. Local coefficient k corresponds to
archived OEIS index offset+k. The inspector aligns the two local k=0 positions;
it does not shift the generating functions to equal absolute OEIS indices.
Offsets and archived labels are retained in each certificate. OEIS source
identifications remain CONDITIONAL. Algebraic validity alone does not certify
a label binding, semantic admissibility in another grammar, or a modular result.

## Executable evidence

The producer uses exact BigInt coefficients and checks the identity above plus
D(0) nonzero. Its verifier checks algebraic validity of supplied polynomials;
it does not authenticate their source labels or hashes. The independent audit
also compares the embedded P/Q and offsets with the selected input records.
It verifies the same identity using sparse integer polynomials and checks
12 rational-series coefficients by a separate Fraction recurrence. Those
finite coefficients check implementation conventions; the polynomial identity
and the quantified argument supply the all-index fixed-model conclusion.

Construction caps are input degree 256, at most 128 decimal digits per input
coefficient, and 1,000,000 dense coefficient-product operations per phase.
Witness coefficient and degree caps are derived from two input products.
Exceeding a cap reports an unavailable explicit witness while retaining the
separately computed valuation criterion; it is not an impossibility result.

The bounded audit checks 1,024 deterministic archived pairs of input degree at
most 64, six named endpoint pairs, three large-model guard cases and all 36
ordered pairs of six synthetic models. This is not an all-pairs census replay.
No new Lean compilation or historical novelty is claimed.
