# Exact evaluation of authored constructions
Author: Komorebi P.

The calculator evaluates the existing characteristic-zero definitions in
[the authored catalogue](AUTHORED_KERNEL_CATALOGUE.md). It adds no library
records, representation counts, OEIS admissions or novelty claims.

For integer polynomial coefficients, Phi(0) nonzero and D(0)=1, set

    a_n = [t^n] (N(t)/D(t)) Phi(t)^n, n>=0.

The inverse coefficients satisfy b_0=1 and
b_n=-sum(j=1..min(n,deg D)) D_j b_(n-j). Multiplying by N gives the
coefficients of N/D. Starting with P_0=1 and repeatedly multiplying by Phi
gives P_n=Phi^n. Coefficient convolution therefore gives a_n exactly.
All operations are integer additions and multiplications. Truncation at
degree L preserves every coefficient through degree L: multiplication of
ordinary series cannot move terms of higher degree into a lower degree.
This proves the evaluation algorithm for every requested finite window.

The corresponding algebraic generating-function identity is
G(x)=(N(T)/D(T))/(1-x Phi'(T)), where T=x Phi(T), T(0)=0. The catalogue
states its formal-residue proof and characteristic-zero assumptions.

For weighted blocks, write k=dm+j, 0<=j<d, and evaluate

    A_n=sum(k=0..n) w_j q^m s_j(m) binomial(n,m) (-r)^(n-k).

Pascal's addition recurrence constructs binomial(n,m) independently of
factorial division. Multiplicative recurrences construct q^m and (-r)^h,
starting at exponent zero with one, including when the base is zero.
The weights are 1, m+1, m, m^2, m(m-1), Fibonacci, Lucas, Pell, the
indicator that 3 divides m, finite support (1,2,0,...), F_m+2^m, or the
two residue channels F_m and L_m at d=2. Their seeds and recurrences are
stated in the retained catalogue. The last two constructions are not
ordinary polynomial block weights. No sequence value is divided out.

The interface accepts integer coefficients in [-12,12], d in [1,8],
polynomial degree at most 8, and windows of 1..64 values within indices
0..127. D(0)=1 and Phi(0) nonzero are checked before calculation.
Fibonacci/Lucas residue channels require d=2. The engine also enforces
2,000,000 counted arithmetic updates and 1,000 decimal digits per
intermediate. Resource exhaustion is a calculation limit, not a theorem
of nonexistence. Work runs in disposable workers; cancellation and stale
selection guards prevent late results from replacing another record.

When extending a fixed authored record, the generator checks every one
of its 24 stored values before returning an extended window. This finite
check detects data/implementation drift. Its all-index interpretation is
the explicitly selected construction definition and retained proof; it
does not independently prove an OEIS identification. Custom parameter
instances stay separate from the selected record, and their exports and
saved workspace include their complete bounded parameter description.

The finite cross-engine fixtures, rejected mutations and exact tested
ranges accompany the SFA-03 delta. No compilation of Lean or independent
whole-proof audit is asserted.
