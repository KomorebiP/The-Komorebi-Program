# An explicit uniform bound for exact radical multiplicity

**Komorebi P. · Version 4.2 · December 2026**

[Paper PDF](exact-radical-multiplicity-final.pdf) · [LaTeX source](exact-radical-multiplicity-final.tex) · [Lean source ZIP](exact-radical-multiplicity-lean.zip) · [SHA-256 checksums](SHA256SUMS)

The number of ordered coprime positive additions $a+b=c$ with a given exact radical $\operatorname{rad}(abc)$ is strictly below $T_6(407)$, where $T_0(b)=b$ and $T_{j+1}(b)=2^{T_j(b)}$. The same ceiling applies to additions supported on a fixed prime set and carrying at least four-fifths of its logarithmic prime weight, and to the extra-prime budget in Theorem 1.1.

Theorem 1.2 gives a separately homogeneous exceptional equation of total degree strictly below $T_6(V_0^2+5)$ for general split markings. The explicit degree bound turns the joint radical inequality into a count by interpolation. The proof uses finite obstruction and Witt polynomial results from the [pinned OpenAI Vojta preprint](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026). The paper also gives numerical Belyi, elliptic denominator-radical, and superelliptic applications.

## Lean replay

The [Lean companion](formal/README.md) gives the default build and links to the [replay with pinned upstream modules](formal/upstream/README.md). The verified end-to-end statements are in [FiniteSplitExactBound.lean](formal/upstream/FiniteSplitExactBound.lean) for general split markings and [FiniteAdditionExactBound.lean](formal/upstream/FiniteAdditionExactBound.lean) for the four-pair counts. The audits on Lean 4.34.1 report only `propext`, `Classical.choice`, and `Quot.sound`. See the [verification record](formal/VERIFICATION.md) for the scope of the other checks.

## Computation

- Run `node check_belyi_transfer.cjs` to replay the normalized Belyi and elliptic finite examples.
- Run `python radical_multiplicity.py --sources <directory>` with the two pinned von Känel–Matschke tables in that directory. The script verifies the input hashes and regenerates the census and witness list. The [bounded-radical table](https://raw.githubusercontent.com/bmatschke/solving-classical-diophantine-equations/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_uptoRadical_10000000.txt) and the [first-sixteen-primes table](https://raw.githubusercontent.com/bmatschke/solving-classical-diophantine-equations/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47_53.txt) are credited and linked in Section 9 of the paper. The [computed census](radical_multiplicity.json) records a fiber with 3,446 ordered additions.

The [collection reuse terms](../../LICENSE.md) specify CC BY 4.0 for the original paper and MIT for original code. The [OpenAI adapter notice](formal/upstream/README.md) and [Apache 2.0 license](formal/upstream/OPENAI-APACHE-2.0.txt) accompany the relevant upstream-derived files.
