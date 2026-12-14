# Toward an Absolute Shtuka

*Witt Divisors and Integral Descent on the Three-Pointed Line*

**Komorebi P. · Working paper · Illustrated edition 0.9 · 14 December 2026**

[Read the full paper (275 pages)](Toward_an_Absolute_Shtuka_Illustrated.pdf) · [Visual guide (13 pages)](Komorebi_Visual_Guide.pdf) · [LaTeX manuscript](paper/Collected.tex) · [Lean](lean/) · [Reproducibility](#reproducing-the-results)

When do systems defined separately at every prime come from a single integral filtered bundle? We study this question on the projective line marked at zero, one and infinity. With the graded lattices fixed, the descent criterion in the paper asks for a common pair of integral residue matrices between consecutive weights. The higher entries can vary with the prime.

For the six grades of the word **XYXYX**, an upper triangular unipotent matrix has fifteen entries above the diagonal. Five connect consecutive grades. The first three grades already show what the other entries record. Multiplying the two elementary changes in opposite orders gives the same adjacent entries, but changes the upper-right entry by the product of their parameters. Plate 2 gives the calculation.

## Reading the paper

| Pages | Contents |
|---|---|
| 1–7 | Introduction, guide to the supplements, contents and notation |
| 8–191 | Parts 1–9 and appendices. Integral descent, denominators, cyclic charts, normal lattices and real transport |
| 192–204 | Supplement 153. Gaussian binomial returns |
| 205–231 | Supplement 154. Mixed transport and the normal line |
| 232–262 | Supplement 155. Ordered paths and the integral comparison |
| 263–275 | Index and twelve illustrated plates linked to the corresponding arguments |

The [interactive companion, *Why length 46?*](Why_length_46.html) explores the distinction between the cyclotomic kernel and the full dyadic decomposition group. Download the HTML file and open it locally. It contains all 24 certificate rows and requires no network connection.

## What remains open

We give written arguments for the indicated comparison modulo two in every length. At the first tangent, the comparison modulo four for the full dyadic group reaches word length **46** after a common choice of Frobenius solutions. This bound uses finite square certificates and the propagation argument in Supplement 155, §17. The separate result at powers of two concerns individual coefficients.

The first odd index outside the tables is 25. A uniform proof of the square-class identity (18.1) would extend this particular comparison modulo four. Independent recognition of an absolute shtuka would still require further work. The paper does not claim a proof of the general ABC inequality.

We are continuing the proofs, extending the Lean coverage and revising the manuscript. The paper is a working draft. The [proof and verification notes](STATUS.md) distinguish written arguments, imported inputs, finite tests and selected formal statements.

## Reproducing the results

From this directory, using Python 3.12 with assertions enabled, run

~~~sh
python -B verify.py --integrity-only
python -B verify.py
~~~

The first command checks the [SHA-256 manifest](SHA256SUMS). The second also replays six suites of finite calculations and compares the Lean statement lists with the saved compiler reports. Both commands use the Python standard library. For a compiler replay with the matching prebuilt Lean and Mathlib environment, see [Lean instructions](lean/README.md).

To rebuild the typeset volume and the visual material, use the following commands.

~~~sh
python -B paper/build.py
python -B illustrations/illustrate.py
python -B illustrations/build_web.py
~~~

The first command uses Tectonic and a populated local cache. It writes the 262-page collected volume to `paper/build/`. The second reads that volume and writes both illustrated PDFs to `illustrations/build/`. The third builds the offline HTML file from the stored certificate data. The illustrated build used Python 3.12, ReportLab 4.4.9, Matplotlib 3.11.2 and PyMuPDF 2.2. The Windows fonts are listed at the start of [illustrate.py](illustrations/illustrate.py). Set `KOMOREBI_FONTS` to the folder containing those fonts if needed. Differences in fonts or typesetting tools can change PDF bytes.

## Citation

Komorebi P., *Toward an Absolute Shtuka. Witt Divisors and Integral Descent on the Three-Pointed Line*, working paper, illustrated edition 0.9, 14 December 2026. Please include the Git commit used when citing this evolving draft. [Collection terms](../../LICENSE.md).
