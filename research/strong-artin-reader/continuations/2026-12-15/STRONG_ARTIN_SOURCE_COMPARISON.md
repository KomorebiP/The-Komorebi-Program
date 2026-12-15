# OpenAI and Komorebi source comparison for order-320 Strong Artin

**December 15, 2026. The sign of the actual descended cusp remains open.** I checked the source statements, the projector calculation, and the short-interval transfer below. The audit covers these targeted proofs and source statements. The full ERH tensor argument and fresh Lean replay were outside its scope.

## 1. What the source theorems supply

| Source | Application to the order-320 case |
| --- | --- |
| [OpenAI, Dedekind ERH, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L85-L122) and [fixed-top-field orders](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1728-L1763) | Locates the strip divisors of pure Artin functions. This supplies the input used in Komorebi’s exclusion of exceptional order-eight factors and the divisor of the pure reference ratio. The theorem leaves open pure poles on the line. |
| [OpenAI, cyclic projector and explicit formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1780-L1863) | Its projector is built from finite Galois characters. Its coefficients test Frobenius classes. Coupling it with the actual Satake trace requires an additional mixed, or relative standard, comparison. |
| [OpenAI, arithmetic tensor geometry, field-trace argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L336-L376) and [ERH prime excess input](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1706) | The inputs are arithmetic tensor estimates and an excess for an entire specified Frobenius class. Neither step supplies the subset of that class where the cusp disagrees with a spin label. |
| [OpenAI, Lean Artin challenge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HeckeArtin.lean#L99-L109) and [formalization scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md#scope) | The formal input is a finite-image Galois representation. Its Euler product has a meromorphic continuation regular off the critical line in the strip, with finite factors allowed to be omitted. |
| [Alpöge–Anonymous–Claude Artin theorem, Sutherland’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html#ArtinHolomorphyProved) | Supplies the separate pure entireness assertion. The available statement is for the Artin Euler product of an irreducible representation. |
| [Komorebi’s published monograph, one-prime residual criterion](https://github.com/KomorebiP/The-Komorebi-Program/blob/d5f5222c534ad80e160497b584e3032b85194656/research/strong-artin-reader/paper/body.tex#L994-L1048) and [three realization gates](https://github.com/KomorebiP/The-Komorebi-Program/blob/d5f5222c534ad80e160497b584e3032b85194656/research/strong-artin-reader/paper/body.tex#L1610-L1632) | Given a residual representation of the actual descent and a separating prime, restriction and Chebotarev identify a single spin label. The occurrence of the actual eigensystem is the missing premise. The later three-class mod-3 criterion (checkpoint file `spin_sign/SPIN_SIGN.md#2-a-trace-only-mod-3-test-on-three-conjugacy-classes`) needs the trace on the identity, center and one detector class. |
| [OpenAI, elliptic-curve modularity, lifting input](https://github.com/openai/math/blob/main/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/build/sections/automorphy-inputs.tex) | The argument treats rank-two geometric systems with labeled Hodge–Tate weights \(0,1\). Our finite-image spin problem has rank four and repeated weight zero. It needs a different realization theorem. |

OpenAI’s ERH source is pinned at 0a7d702ba75db81ba09de7600adeefcd637588c1. The Komorebi monograph is cited at its published source revision and read from TeX. The [public reader](https://komorebip.github.io/The-Komorebi-Program/collection/works/strong-artin-reader.html), original signed quintic derivation (checkpoint file `strong_artin_signed_induction_2026_11_20/SIGNED_QUINTIC_SCALAR_TRANSFER.md`), and later one-class refinement (checkpoint file `spin_sign/SPIN_SIGN.md`) form distinct checkpoints.

## 2. An exact one-class analytic bridge

Use \(G\) of order 320 and the good-place comparisons after the exceptional order-eight parameters have been excluded under ERH. Let \(C=C_+\) or \(C_-\), \(g\in C\), \(U=\langle g\rangle\simeq C_4\), \(K_C=L^U\), and \(e=\epsilon|_U\). OpenAI’s projector reduces to
\[
 \operatorname{Ind}_U^G1-\operatorname{Ind}_U^G e
   =320F_C=16\,{\bf1}_C.
\]
Here \(F_C={\bf1}_C/|C|\). The quartic characters give identical inductions because \(g^{-1}\) is conjugate to \(g\) in \(G\), so those terms cancel. There are eight relative degree-one places of \(K_C\) above a prime in \(C\) at which \(e=-1\).

Let \(\mathcal R_C^\pi\) be the formal signed standard ratio on \(K_C\), namely the ratio with and without \(e\), using local restrictions of the actual cusp. Let \(\mathcal R_C^{\rho_j}\) be the same ratio for the reference spin label. At first powers their logarithmic coefficients are respectively
\[
 16\,{\bf1}_C(g_v)\operatorname{tr}(A_v)\log q_v,\qquad
 16\,{\bf1}_C(g_v)\operatorname{tr}(\rho_j(g_v))\log q_v.
\]
The reference is an actual virtual Artin product. For the actual \(\pi\), the restriction is a local construction. It does not give an automorphic representation on \(K_C\).

Put \(a_j=\operatorname{tr}(\rho_j(g))/2=\pm1\), and let \(\mathcal D_{j,C}\) be the mismatches on \(C\). The two local spectra are \((a_j,a_j,i,-i)\) and its negative. A mismatch inverts the signed factor at each of the eight lifts. Consequently the normalized projected ratio is exactly the positive product
\[
 \left(\frac{\mathcal R_C^\pi(s)}
                  {\mathcal R_C^{\rho_j}(s)}\right)^{-a_j}
 =\prod_{v\in\mathcal D_{j,C}}
   \left(\frac{1+q_v^{-s}}{1-q_v^{-s}}\right)^{32}
 =:\mathcal P_{j,C}(s)
\]
in the starting half-plane, with common finite omissions.

**A sufficient missing theorem.** Prove this normalized ratio meromorphic in a neighborhood of \([1/2,1]\), regular and nonzero on \((1/2,1]\), for one fixed label and one class. The logarithmic derivative has nonnegative Dirichlet coefficients with first-power coefficient \(64\log q_v\) at a mismatch. Landau gives convergence on \(\Re s>1/2\). Meromorphy at the endpoint bounds the logarithmic derivative by \(O(1/u)\) at \(s=1/2+u\). Choosing \(u=1/\log x\) gives
\[
 \sum_{\substack{v\in\mathcal D_{j,C}\\q_v\le x}}
          \frac{\log q_v}{\sqrt{q_v}}=O(\log x).
\]
That is the Komorebi sparse one-class hypothesis (checkpoint file `spin_sign/SPIN_SIGN.md:13`). This formulation only needs the normalized standard ratio for a single class along a real segment.

A germ at one does not by itself select a label. The pure reference ratio has pole order \(2a_j\), with a negative pole order denoting a zero. The two positive comparison products together have pole order four, because they count the full detector class with first coefficient 64 and density \(1/16\). Individual meromorphy allows the allocation \(2+2\). Komorebi’s formal independent quadratic sign example (checkpoint file `spin_real_axis/REAL_AXIS.md#4-a-sign-rule-test-for-the-real-axis-approach`) realizes the balanced allocation at the level of local Euler factors. It satisfies the pure character estimates in the enlarged field. It is not an example of an automorphic cusp. The full mixed Rankin selector has total pole order one, which explains the difference.

An exact Clifford calculation checked the projector at all 320 elements for each class, the eight degree-one lifts, the reference pole orders \(2,-2\), and the combined mismatch pole order four.

## 3. The short-interval transfer

OpenAI’s [short-interval appendix](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11479-L11638) gives a Mellin estimate uniform in interval length. The same estimate applies to the known Komorebi signed ratio (checkpoint file `spin_completion/QUINTIC_SIGN_BALANCE.md#1-uniform-twists`) under its standing hypotheses. Let \(s(v)=1\) on \(C_+\) and \(-1\) on \(C_-\), and let \(w(v)\) be the relative degree-one quintic place. Write \(Q_\chi=2N\mathfrak f_\chi\) for an at most quadratic Hecke character of \(M\) in the scope of the quintic family. For \(x\ge2\), \(0<h\le x\) and a fixed \(w\in C_c^\infty((0,1))\), I obtain
\[
 \left|\sum_{v\in\mathcal D_j} s(v)\chi(w(v))\log q_v\,
                  w\!\left(\frac{q_v-x}{h}\right)\right|
  \ll_w\sqrt x\bigl(\log Q_\chi+\log(2x/h)\bigr).
\]
The constant allows the fixed fields and cusp. The same bound holds for absolute degree-one primes.

In the proof, the signed orders of \(F_\chi/G_{j,\chi}\) are bounded by the positive paired zero divisor on the critical line. The unit-interval bound is \(O(\log(Q_\chi(2+|t|)))\). With \(\eta=h/x\), the short Mellin transform is \(O_w(\eta(1+\eta|t|)^{-3})\). Summing residues in unit bins gives the displayed \(\sqrt x\) error. The shifted line \(\Re s=-1/2\) costs \(O_w(x^{-1/2}(\log Q_\chi+\log(2/\eta)))\) by reflection, Stirling and the absolute Euler bounds. Possible trivial orders at zero have bounded multiplicity. Omitted local places cost \(O(1+\log Q_\chi)\). Good even powers vanish, the odd powers beyond the first contribute \(O_F(x^{1/3}\log^2 x)\), and dropping higher absolute degrees from first powers costs \(O_F(\sqrt x)\).

This transfers discrepancy **mass between the two classes** in a short interval. For example, in the prime-pair argument, suppose the diagonal \(\Delta_j\) tends to zero and failure gives a cluster of \(\gg\sqrt Y/((\log Y)^2\Delta_j)\) discrepancies in an interval of radius \(3r/T\). A bump supported on a fixed enlargement of that interval gives a corresponding lower bound on both class counts if the cluster’s weighted mass exceeds the signed error \(O(\sqrt r\log(2T))\) by a fixed factor. For \(T=Y^\tau\) and \(\log r\asymp\log Y\), a sufficient range is \(r\le c_0Y/((\log Y)^4\Delta_j^2)\) for a sufficiently small fixed \(c_0>0\). The argument supplies no such dominance at the full upper scale \(Y^4\). It neither proves a vanishing diagonal nor determines the off-diagonal weighted sign cancellation. Pair statistic (checkpoint file `spin_completion/SHORT_INTERVAL_PAIRS.md#1-the-finite-statistic`) · Cluster bound (checkpoint file `spin_completion/LONG_PAIR_BOUNDS.md#2-a-necessary-concentration-on-both-classes`)

### A quantitative finite test of the twisting family

The same appendix applies to a growing list of quadratic symbols. Take \(k\) distinct nonomitted detector places \(\mathfrak p_i=w(v_i)\) of \(M\). Sample the Q8 prime-conductor family in \([Y,Y+h]\) with a smooth nonnegative weight times \(\log N\mathfrak q\). The detector places cannot coincide with the twisting prime, which is completely split. For each nonempty subset \(I\), the product of its symbols is a single quadratic character of the ray kernel as in Q8’s sign construction (checkpoint file `spin_completion/QUINTIC_SPIN_FAMILY.md#3-a-uniform-family-of-quadratic-twists`). The two lifts of the base split class are singleton classes of equal density in a field of bounded degree and log discriminant \(O(1+\sum_{i\in I}\log N\mathfrak p_i)\). The main terms cancel. If \(h\gg\sqrt Y\log(2Y/h)\), the normalized Walsh coefficient of the sign law is bounded by
\[
 \frac{O_w(\sqrt Y)}{h}
    \left(1+\log(2Y/h)+\sum_{i=1}^k\log N\mathfrak p_i\right).
\]
Fourier inversion and Cauchy–Schwarz give the total variation bound from independent signs by multiplying the right-hand side by \(2^{k/2}/2\). Thus for \(h=Y^\vartheta\), \(1/2<\vartheta\le1\), and all \(\mathfrak p_i\) of norm at most \(Y^A\) with \(A\) fixed, the error tends to zero for \(k\le(2\vartheta-1-\delta)\log_2Y\) with fixed positive \(\delta<2\vartheta-1\). This is a finite-list statement. The long quadratic form in the previous checkpoint has a much larger support and retains the actual cusp’s pair coefficients.

## Audit verdict

The direct gap is a labeled automorphic comparison for the actual cusp. On the analytic route it can now be stated as regularity of one normalized cyclic-carrier standard ratio on a real segment. On the arithmetic route it is occurrence of a separating residual eigensystem tied to that cusp. I found no flaw in the checked cyclic projector or short-interval argument in the OpenAI manuscript. The tensor proof of ERH itself was outside the audit. The localized estimate and finite sign-law calculation are conditional on the published ERH and Komorebi inputs. They do not decide the strong attachment.
