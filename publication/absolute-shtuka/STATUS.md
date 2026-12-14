# Proof status and open problems

**Komorebi P. · Working paper 0.11 · 14 December 2026**

[Paper](Toward_an_Absolute_Shtuka_Illustrated.pdf) · [Contents and replay commands](README.md) · [Source archive fingerprints](paper/sources.json) · [Earlier edition](https://github.com/KomorebiP/The-Komorebi-Program/tree/c08398d1b713adad42ef33a28472b2b37b089ae8/publication/absolute-shtuka)

The changes in 0.11 concern figures, cross-references and exposition. We retain the mathematical and formal scope of 0.10.1. The optional [figure checks](paper/check_figures.py) test the PDF and selected numerical examples separately from the proof checks.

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
- The [seven Lean files](lean/README.md) contain 188 selected declarations. These include 33 in [Uniform.lean](lean/Uniform.lean). The reports cover the indicated formal statements. The analytic and geometric arguments and the overall descent proof extend beyond this formalization.

## Remaining obligations

1. Compare the actual path character on the cyclotomic kernel with the cyclic shear at odd primes and at higher dyadic precision. Use the two elements in §23. At two these are a kernel element reversing the square root of five and the commutator of lifts of minus one and five. Section 22 explains why the inertia classes cannot choose this character.
2. Construct the identification on the moving charts with the actual mixed arrows and the witness action over arbitrary nonreduced tests. The first-tangent ring alone does not encode these arrows.
3. Recover the primitive normal lattice, real normalization and measured degree from that independent identification. The prescribed real interval and the determinant calculation do not by themselves select the integral frame.
4. Extend the formal coverage, audit the summation and path inputs independently, and review the manuscript. Preserve [the hashes](SHA256SUMS) and revision when reporting results.
