# Order-320 Strong Artin after the December Artin holomorphy release

**December 15, 2026. The automorphic attachment remains open.** The reported Artin theorem supplies the analytic tests for finite-image twists of either spin label. The nonnormal quintic also gives an individual mixed-function formula when the twisting representation has base change. The remaining assertion in that formula is cancellation at the zeros of two known Rankin–Selberg functions.

This continuation uses SA-TW (checkpoint file `spin_completion/SA_TW_REVIEW.md`) as its base. The predecessor archive has SHA-256 74cd424fdd638e38ffd7ecfff5672a2748e4419f8d64fbd79f9feadabeee1b87. The signed induction (checkpoint file `strong_artin_signed_induction_2026_11_20/STRONG_ARTIN_SIGNED_INDUCTION.md`) fixes the groups and representations below. I reviewed the new arguments myself.

## 1. Exact target

Let \(L/F\) have group \(G\) of order 320 as in the signed induction. Let \(R\) be the extraspecial subgroup of order 32, \(H\) the index-two subgroup, \(J\) the order-64 reflection preimage, and \(z\) the central involution. Put \(E=L^H\), \(M=L^J\), and \(K_5=L^R=ME\). Write \(\epsilon\) for the character of \(E/F\) and \(\rho_j=\rho\otimes\epsilon^j\) for the two spin labels.

The goal is to show that the actual descended cusp \(\pi\) and a single fixed \(\rho_j\) have the same labeled Euler polynomial at almost every finite place of \(F\). Under the standing Dedekind ERH and Komorebi inputs, it suffices to prove that the Hecke trace of \(\pi\) is eventually constant on either detecting Frobenius class \(C_+\) or \(C_-\). The released Artin statement gives an entire continuation of the Artin Euler product for a nontrivial irreducible finite-image representation. One-class criterion (checkpoint file `spin_sign/SPIN_SIGN.md:9`) · [Lean statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/logs/ArtinHolomorphy.lean) · [Sutherland’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html#ArtinHolomorphyProved)

## 2. Finite-image converse-theorem twists

**Lemma.** Let \(u\) be an irreducible two-dimensional representation of \(G_F\) over an algebraically closed field of characteristic zero. Then \(\rho_j\otimes u\) is irreducible of dimension eight for each \(j\), with the spin representation realized over the same field.

**Proof.** On \(R\), the character of \(\rho_j\) is \(4\) at \(1\), \(-4\) at \(z\), and zero elsewhere. Every noncentral \(r\in R\) is conjugate in \(R\) to \(rz\), by the nondegenerate extraspecial commutator pairing. Hence \(\operatorname{End}(\rho_j)|_R\) is the inflated regular representation of \(R/\langle z\rangle\). The sixteen weights each occur once.

The dual of the even-sign space in five coordinates is the space of subsets of the pentagon modulo complementation. Representatives of size at most two give four orbits under \(D_{10}\), represented by the empty set, a vertex, an edge and a diagonal. Their sizes are \(1,5,5,5\), already for the rotations. Each orbit module is irreducible because an invariant subspace is a sum of its one-dimensional \(R\)-weight spaces and the group permutes those spaces transitively. The trivial weight line is the scalar endomorphism line. Therefore \(\operatorname{End}(\rho_j)\) is the trivial representation plus three five-dimensional irreducibles.

Inflate to \(G_F\) using its surjection onto \(G\). Each five-dimensional constituent has zero space of equivariant maps into the four-dimensional \(\operatorname{End}(u)\). The scalar constituent has a one-dimensional space of maps by Schur’s lemma. The invariant trace pairing gives

\[
\dim\operatorname{End}_{G_F}(\rho_j\otimes u)
=\dim\operatorname{Hom}_{G_F}(\operatorname{End}(\rho_j),\operatorname{End}(u))=1.
\]

For complete reducibility, put \(N=\ker\rho_j\). The restriction \(u|_N\) is semisimple because the finitely many translates of a minimal nonzero \(N\)-submodule are simple \(N\)-submodules whose sum is \(G_F\)-invariant and hence all of \(u\). Thus \((\rho_j\otimes u)|_N\) is semisimple. For any \(G_F\)-invariant submodule, average an \(N\)-equivariant projection onto it over the finite quotient \(G_F/N\). This gives a \(G_F\)-equivariant projection and proves semisimplicity upstairs. The endomorphism count now proves the lemma.

**Analytic consequence.** When \(u\) has finite image, apply the Artin theorem to \(\rho_j\otimes u\) and its dual. A finite-order rank-one twist of \(\rho_j\) stays irreducible of dimension four. A reducible finite-image rank-two twist is a sum of two such twists. All these tensors have no trivial constituent. The finite \(L\)-functions are entire. Their completions are regular on \(\Re s>0\) by the finite-image archimedean factors and on \(\Re s<1\) by the dual functional equation. Brauer induction gives meromorphic quotients of completed Hecke functions of finite order. Once entire, these completions are of finite order, and absolute convergence and the functional equation bound them on exterior vertical lines. Phragmén–Lindelöf bounds them in each fixed vertical strip. A norm twist translates \(s\) and retains these properties. For an automorphic converse test with the corresponding local Artin parameters, this supplies the complete analytic input for that test. [Artin functional equation and Brauer continuation](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf#page=1)

An exact enumeration of the sixteen complement classes reproduced the orbit sizes \(1,5,5,5\) and found that the rotation and dihedral orbits agree. The orbit argument proves the statement for the whole group.

## 3. The quintic formula for general twisting representations

Let \(\sigma_j\) be the known cuspidal attachment to \(\rho_j|_{G_M}\), and \(A_1,A_2\) the known cuspidal attachments to the degree-eight representations \(\eta_1,\eta_2\) over \(F\). The standing signed induction identity gives

\[
\operatorname{Ind}_{G_M}^{G_F}(\rho_j|_{G_M})
=\rho_j\oplus\eta_1\oplus\eta_2.
\]

Let \(\tau\) be a unitary cuspidal rank-one or rank-two test over \(F\) with an all-place unitary isobaric base change \(\tau_M\). Put \(B_{j,\tau}=\Lambda_M(s,\sigma_j\times\tau_M)\) and \(D_\tau=\Lambda_F(s,A_1\times\tau)\Lambda_F(s,A_2\times\tau)\). Locally, induction commutes with tensoring by a parameter from the base field. Therefore

\[
T_{j,\tau}(s)=\frac{B_{j,\tau}(s)}{D_\tau(s)}
\]

is the completion of the individual formal mixed function for \(\rho_j\) and \(\tau\), using the standing all-place matching for \(\sigma_j,A_i\). The same identity at good places gives the partial Euler product using only good matching. For the complete identity, local induction of gamma and conductor factors gives the completion and the induction constants in epsilon factors multiply to one globally. The Rankin functions pair unequal ranks, including each constituent of \(\tau_M\). They are entire and nonzero on \(\Re s=1\). The quotient is meromorphic of finite order in the quotient sense and satisfies the mixed functional equation. [Rankin nonvanishing](https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1980%2C%203pp%5D---On%20nonvanishing%20of%20L-functions.pdf)

The two quotients obey

\[
T_{0,\tau}T_{1,\tau}=\Lambda_E(s,\pi_E\times\tau_E)
\]

by \(\operatorname{Ind}_{G_E}^{G_F}(\rho|_{G_E})=\rho_0\oplus\rho_1\) and cyclic base change of \(\tau\). At a zero of \(D_\tau\) of order \(d\), the two numerator orders sum to \(2d\) plus the order of the entire paired function. The missing inequality for an individual completion is \(\operatorname{ord} B_{j,\tau}\ge d\). An entire product allows a pole in one factor and a compensating zero in the other. Artin holomorphy gives the individual inequalities for finite-image tensors with matching local parameters.

For rank one, base change of a Hecke character is composition with the norm. A direct rank-two case with complete analytic control is \(\tau=\operatorname{AI}_{E/F}(\chi)\) for a unitary Hecke character \(\chi\) of \(E\). Projection over \(E\) gives \(\Lambda_E(s,\pi_E\otimes\chi)\) for either formal mixed product. The cuspidal standard theory over \(E\) supplies the analytic properties, also for infinite-order \(\chi\).

## 4. Scope of the December nonnormal base-change preprint

Theorem A of Dave Goel’s December 14 preprint asserts all-place base change for regular algebraic cusps of rank at most five over the stated totally real or CM fields. If the theorem is taken as an input and its field hypotheses hold for \(K_5/F\), it supplies \(\tau_M\) for regular algebraic rank-two tests, after unitary normalization. This gives the quotient in §3 even for tests with infinite Galois image. I checked the statement and its applicability. The preprint’s proof was outside this audit. [Theorem A, §1.2](https://hexagonmath.org/pdf/2612.02004v1#page=4)

The spin cusp \(\pi\) lies outside Theorem A. After restriction to \(\mathbb C^\times\) at infinity its parameter has four trivial characters, as follows from the known cyclic base change over \(E\). A character twist translates all four exponents equally. Theorem A requires four distinct exponents. Theorem D recovers local parameters given an existing weak match, and the match to \(\sigma_j\) over \(M\) is the missing step. Proposition 7.3 allows repeated exponents in a tensor product of regular algebraic inputs of ranks two and two. Fixing a weight in one input and varying the two distinct weights in the other produces distinct tensor weights, so this construction misses the spin infinity type. Theorem C requires distinct combined exponents and explicitly excludes general finite-order induction with repeated exponents. [Theorems C and D](https://hexagonmath.org/pdf/2612.02004v1#page=5) · [Proposition 7.3](https://hexagonmath.org/pdf/2612.02004v1#page=29)

## 5. Proof boundary and continuation

The rank-four converse theorem tests cuspidal representations of ranks one and two. Its version with a fixed excluded set still needs all tests in those ranks unramified in that set. Finite-image twists and the induced twists with quadratic field \(E\) cover part of the test family. For regular algebraic rank-two tests covered by the new preprint, the precise remaining step is cancellation at each \(D_\tau\) zero for one fixed spin label across the family. For general rank-two tests the preprint supplies no quintic transfer. Completing the analytic input to the converse theorem for a fixed label would give an automorphic realization. Its base change over \(E\) would be the known cusp \(\pi_E\). Cuspidality follows from that comparison in the unitary isobaric setting, since base change preserves an isobaric decomposition. The cyclic fiber theorem then identifies the result with one of the two known descents. [Cogdell–Piatetski-Shapiro, Theorems 1 and 2](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806607480530563073-1806607480530563073-b59afa0e6edd2a2e954e0b529d3c605f.pdf#page=1) · [Clozel–Rajan, solvable base change](https://arxiv.org/abs/1806.02513)

The direct unresolved assertion is eventual constancy of the actual Hecke trace of \(\pi\) on a single detecting class under the standing ERH and Komorebi inputs. The December 13 unsigned-discrepancy and prime-pair obligations involve those actual traces. The finite calculation, pure Artin holomorphy and the quotient formula establish no new bound for those discrepancies. SA-TW next unresolved implication (checkpoint file `spin_completion/SA_TW_REVIEW.md#next-unresolved-implication`)
