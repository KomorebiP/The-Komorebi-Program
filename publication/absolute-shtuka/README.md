# Toward an Absolute Shtuka

*Witt Divisors and Integral Descent on the Three-Pointed Line*

**Komorebi P. · Edition 1.0 · 14 December 2026**

[Read the illustrated paper (311 pages)](Toward_an_Absolute_Shtuka_Illustrated.pdf) · [Proof status and open problems](STATUS.md) · [LaTeX](paper/Collected.tex) · [Lean](lean/README.md) · [Reproduce the calculations](#reproducing-the-results)

When do systems defined separately at every prime come from a single integral filtered bundle? We study this question on the line marked at zero, one and infinity. With the graded lattices fixed, the descent theorem requires a common pair of integral residue matrices between consecutive weights. The higher entries can vary with the prime.

## What changed in this edition

In §§24–27 we use the geometric pentagon on four strands with alternating colors. One row recovers the path shear on the cyclotomic kernel from Kummer characters. For the first tangent we obtain the following comparisons under the path, pentagon and cyclic inputs specified in the paper.

| Place | Group | Precision in every finite word length |
|---|---|---|
| Odd prime p | Full local group, after adjustment of constants | Modulo p over the period ring |
| Two | Full local group | Modulo four with descent to the integral first tangent |
| Two | Cyclotomic kernel | Modulo eight |

The 311-page volume includes 76 vector figures. Each figure number links to the drawing. The eight Lean files cover 203 selected declarations. This numbered edition fixes a reproducible research checkpoint. Independent absolute recognition, the global measured degree and an ABC proof remain outside the results.

## Results and limits

We give a written proof of the square-class identity for **every positive odd index** in Supplement 155, §18. In §21 we recover an integral comparison from the path over the power series ring modulo four at the first tangent. The comparison now reaches **every finite word length** for one simultaneous choice of the Frobenius solutions. The finite length-46 calculation remains in §17 for independent testing.

For example, at shear index eight the original equation leaves a pole of order seven after diagonal restoration. The path has the same quadratic character as in index one. Using its reduced equation gives order 29/2 in the restored frame. Example 21.4 works through this change.

Independent absolute recognition remains open. Theorem 22.1 proves that the three inertia classes alone leave the odd-prime shear undetermined. The actual ordered interval on the covers supplies additional information. Theorem 23.1 reduces the first-tangent kernel comparison at each prime to two Galois elements chosen independently of length and precision. We still need the full series values on both. The working paper makes no claim to prove the general ABC inequality.

## Reading the single volume

For a quick route through the volume, compare the two Witt directions on page 21, the spacing of the primitive lattice on page 141 and the two real frames on page 167. The factorial calculation on page 176 leads into the residue grid on page 183. Compare the pole at eight on page 289 with its corrected order on page 295.

| Pages | Material |
|---|---|
| 1–7 | Introduction, contents and guide to the constructions |
| 8–203 | Parts 1–9 and appendices. Descent, denominators, cyclic charts, normal lattices and real transport |
| 204–217 | Supplement 153. Gaussian binomial returns |
| 218–247 | Supplement 154. Mixed transport and the normal line |
| 248–282 | Supplement 155, §§1–17. Ordered paths, finite covers, doubling and the original certificates |
| 282–287 | [Uniform square classes](paper/s155/uniform.tex) and the simultaneous solution |
| 287–289 | [Exact pole orders](paper/s155/poles.tex) and independent signs |
| 290–292 | [Period comparison](paper/s155/integral.tex) and extension of the integral intertwiner |
| 292–295 | [Descent to the integral tangent](paper/s155/base.tex) and recovery of the reduced polynomial |
| 295–297 | [Freedom of the shear](paper/s155/status.tex), nonreduced arrows and verification |
| 297–300 | [Two Galois elements at each prime](paper/s155/probes.tex), dyadic images and sparse indices |
| 300–303 | [Five-point pentagon](paper/s155/pentagon.tex) and the exact kernel character |
| 303–306 | [Every odd prime](paper/s155/odd.tex) by grouping the shells |
| 306–310 | [Dyadic comparison](paper/s155/eight.tex) and the signed fourth-root certificate |
| 310–311 | [Extension tests](paper/s155/extent.tex) for units, smaller covers and mixed arrows |

## Reproducing the results

From this directory use Python 3.12 with assertions enabled.

~~~sh
python -B verify.py --integrity-only
python -B verify.py
~~~

The first command checks the [SHA-256 manifest](SHA256SUMS). The second also replays the six earlier suites, the uniform-formula tests and the independent path calculation. It also reruns the [preliminary calculations](checks/158/) and the [certificate and braid checks](checks/159/verify.py). It compares the source declaration lists with the saved Lean reports. Both commands use the Python standard library. See the [Lean instructions](lean/README.md) to compile all eight files against the pinned toolchain.

To rebuild the paper with its bundled vector figures, use a Tectonic installation with a populated local package cache.

~~~sh
python -B paper/build.py
~~~

The output is `paper/build/Collected.pdf`. Tectonic draws 62 figures directly from the [TikZ sources](paper/figures/) and [chapters](paper/chapters/). With PyMuPDF installed, run the optional checks for figure destinations, embedding and the plotted values in five examples.

~~~sh
python -B paper/check_figures.py
python -B paper/check_figures.py paper/build/Collected.pdf
~~~

To regenerate the remaining fourteen vector figures, run `python -B illustrations/illustrate.py` first in a separate working copy. That step uses ReportLab, Matplotlib, PyMuPDF and the fonts listed in [the figure source](illustrations/illustrate.py). Set `KOMOREBI_FONTS` to their folder if needed. Different tool and font versions may change the bytes. Recheck the published hashes before regeneration.

## Citation

Komorebi P., *Toward an Absolute Shtuka. Witt Divisors and Integral Descent on the Three-Pointed Line*, edition 1.0, 14 December 2026. Please include the commit when citing this evolving manuscript. [Collection terms](../../LICENSE.md).
