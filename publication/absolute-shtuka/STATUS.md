# Proof status and open problems

**Komorebi P. · Edition 1.0 · 14 December 2026**

[Paper](Toward_an_Absolute_Shtuka_Illustrated.pdf) · [Contents and replay commands](README.md) · [Source archive fingerprints](paper/sources.json) · [Earlier edition](https://github.com/KomorebiP/The-Komorebi-Program/tree/d91fb4fd98e2aa46817b7de7ec946b4d7e6a90fa/publication/absolute-shtuka)

This is a research edition. We assume the ordered tangential Galois action on finite covers and, in §§24–27, the geometric pentagon and duality in the precise conventions of §24. The paper specifies how the paths and twists correspond. An independent audit of that geometric input is still needed. The matrix calculation, convergence arguments and local certificates are given in the paper. The [figure checks](paper/check_figures.py) are separate production tests.

## Mathematical scope

The following references are to Supplement 155 unless otherwise specified. These are written arguments in a working paper. They have not been independently refereed.

| Result | Exact scope |
|---|---|
| Descent on the specified groupoid | The main text fixes the graded lattices. The theorem requires a common integral pair of adjacent residues. |
| Normalization | Supplement 154 uses a normalized generator at the identity. Proposition 16.2 exhibits distinct integral lattices of equal determinant. |
| Theorem 18.1 and Corollary 18.7 | Pairing opposite progressions before division by two gives the square-class identity for every positive odd index. Doubling and the lift of five give one choice of solutions for the full dyadic group modulo four in every finite length at the first tangent. |
| Theorem 19.1 and Corollaries 19.2–19.3 | For odd m the reduced polynomial has degree 2m+3. The signs on the cyclotomic kernel realize every pattern on finite subsets of distinct odd indices. Plain diagonal restoration leaves poles at powers of two greater than one. |
| Proposition 20.2 and Theorem 20.4 | With the conventions in §20, kernel equality suffices for the specified adjustment of constants at odd primes. The integral period comparison at two is proved at precision four. |
| Theorem 21.2 and Proposition 21.3 | The path characters determine reduced equations and a regular first-tangent model over (ℤ/4)[[u]] up to the indicated isomorphism. Existence and the degree bound use §§18–19. Decoding itself takes only the finite path product and orientation. |
| Theorem 22.1 | At an odd prime every continuous shear satisfying the crossed homomorphism law is allowed by the abstract ordered-inertia hypotheses on the alternating quotient. This concerns the axioms. The specified geometric interval gives additional data. |
| Theorem 23.1 | Two elements of the local cyclotomic kernel suffice at each prime to compare the two cocycles on the kernel in any truncation and precision. They must be tested on the full series for the integral statement. |
| Corollary 23.2 and Proposition 23.3 | The two dyadic maps each give every sequence of even dyadic integers on odd indices. Testing unbounded indices on the specified conjugates suffices at infinite precision by rational Vandermonde inversion. |
| [Theorem 24.1](paper/s155/pentagon.tex) | Under the geometric inputs, all coefficients of the path shear on the kernel at each prime and precision are finite Kummer sums. The level may depend on both the index and precision. |
| [Theorem 25.1](paper/s155/odd.tex) | At each odd prime, comparison modulo p in all lengths on the kernel, hence on the full group by unit descent, with the regular intertwiner over the residue period ring. |
| [Theorem 26.1 and Lemma 26.2](paper/s155/eight.tex) | At two, agreement on the kernel modulo eight. Three strict valuation tests select the orientation of a fourth root. |
| [Propositions 27.1 and 27.2](paper/s155/extent.tex) | The remaining unit class at two and the square-zero obstruction for lifted identifications. These tests do not prove either obstruction vanishes. |

The application uses the ordered interval action on finite covers, the oriented cyclotomic system, the tangent and reversal conventions, and the cyclic endpoint and regular lattice results in the main text. The finite computation does not verify these geometric and analytic inputs. We make no claim of independent absolute recognition or a proof of the radical inequality.

## Finite calculations

The first six suites retain their original counts of grouped checks.

| Material | Source | Stored output | Count |
|---|---|---|---:|
| Part 7 | [Normal lattices](checks/main/normal.py) | [JSON](checks/main/normal.json) | 18,061 |
| Part 8 | [Forward comparison](checks/main/forward.py) | [JSON](checks/main/forward.json) | 20,028 |
| Part 9 | [Periods](checks/main/periods.py) | [JSON](checks/main/periods.json) | 917 |
| Supplement 153 | [Gaussian returns](checks/153/checks.py) | [JSON](checks/153/finite.json) | 675 |
| Supplement 154 | [Mixed transport](checks/154/checks.py) | [JSON](checks/154/finite.json) | 13,695 |
| Supplement 155 | [Ordered paths](checks/155/checks.py) | [JSON](checks/155/finite.json) | 2,974 |
| **Total** | | | **56,350** |

The new tests are reported separately because their units differ.

- [Uniform formula](checks/156/uniform.py) and [receipt](checks/156/uniform.json) compare the principal parts at two periods for 32 odd indices through 63. They match twelve earlier odd rows and repeat the shell and square-root tests at 25, 27, 29 and 31. The 62 individual factor controls range over periods 8 through 128. At period 8 dropping the second term changes the reduced constant for index one.
- [Path recovery](checks/156/decode.py) and [receipt](checks/156/decode.json) compute all 31 reduced polynomials through index 31 at level 128 before loading the cyclic answers. Each root is checked by multiplication in the other polynomial basis. See the [finite test specification](checks/156/contract.json).
- [Stage 158](checks/158/KERNEL.md) retains the earlier restricted argument, ternary calculation and negative controls with their original checksums. Its open list is historical. [Stage 159](checks/159/verify.py) reads the printed table, performs exact polynomial division, checks the reversed sign and samples 17 rational arguments of the braid matrices and 2,048 trace recurrences. [Contract](checks/159/contract.json) and [results](checks/159/checks.json).
- The [eight Lean files](lean/README.md) contain 203 selected declarations, including 15 algebraic steps in [Kernel.lean](lean/Kernel.lean). These include 33 in [Uniform.lean](lean/Uniform.lean). The reports cover the indicated formal statements. The analytic and geometric arguments and the overall descent proof extend beyond this formalization.

## Remaining obligations

1. Test the next digit modulo p² at odd primes and modulo sixteen on the dyadic kernel. At two, remove the class at slope five in Proposition 27.1 to obtain the full group modulo eight. In higher precision the two probes in §23 concern entire series. New descent over the original integral ring must also be checked.
2. Construct the identification on the moving charts with the actual mixed arrows and the witness action over arbitrary nonreduced tests. The first-tangent ring alone does not encode these arrows.
3. Recover the primitive normal lattice, real normalization and measured degree from that independent identification. The prescribed real interval and the determinant calculation do not by themselves select the integral frame.
4. Extend the formal coverage, audit the summation and path inputs independently, and review the manuscript. Preserve [the hashes](SHA256SUMS) and revision when reporting results.
