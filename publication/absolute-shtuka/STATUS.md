# Proof and verification notes

**Komorebi P. · Illustrated working paper 0.9 · 14 December 2026**

[Paper](Toward_an_Absolute_Shtuka_Illustrated.pdf) · [Contents and replay commands](README.md) · [Source archive fingerprints](paper/sources.json)

## Mathematical scope

- The main descent theorem concerns the specified groupoid of Witt divisors with graded lattices fixed. It does not assert that arbitrary local systems are canonically identified.
- The normal coefficient in Supplement 154, Theorem 5.1, uses a normalized generator at the identity. The measured determinant is relative to the stated cyclic frames. Proposition 16.2 exhibits different integral lattices with equal determinant.
- Supplement 155 uses the ordered interval action on finite covers and the existence, convergence, factorial estimate and compatible squares of the cyclic comparison. Section 18.2 lists these inputs. The finite replay below does not prove them.
- In Supplement 155, Proposition 14.3 and §17.1 supply 24 square certificates. On the kernel, doubling gives agreement for every index whose odd part is at most 23. For the full group, Theorem 17.2 with odd cutoff 23 gives consecutive shear indices through 22. The last odd weight is 45 and weight 46 adds no shear. Theorem 16.1 treats powers of two for every solution.
- The identity in equation (18.1) for all odd indices remains open. The changes of frame and integral lattice in an independent realization also remain to be identified. See the discussion on pages 230–231 and 261–262. We do not infer an absolute shtuka or a uniform radical estimate from these finite comparisons.

## Finite calculations

We replay the following suites against the stored JSON outputs. The numbers count grouped checks as defined by each script.

| Material | Source | Stored output | Count |
|---|---|---|---:|
| Part 7 | [Normal lattices](checks/main/normal.py) | [JSON](checks/main/normal.json) | 18,061 |
| Part 8 | [Forward comparison](checks/main/forward.py) | [JSON](checks/main/forward.json) | 20,028 |
| Part 9 | [Periods](checks/main/periods.py) | [JSON](checks/main/periods.json) | 917 |
| Supplement 153 | [Gaussian returns](checks/153/checks.py) | [JSON](checks/153/finite.json) | 675 |
| Supplement 154 | [Mixed transport](checks/154/checks.py) | [JSON](checks/154/finite.json) | 13,695 |
| Supplement 155 | [Ordered paths](checks/155/checks.py) | [JSON](checks/155/finite.json) | 2,974 |
| **Total** | | | **56,350** |

The [Lean directory](lean/README.md) contains six files with selected statements and the corresponding saved axiom reports. The written proofs extend beyond those files. The 155 reported declarations are a count of formal statements, not a measure of the percentage of the paper verified.

## Revision priorities

1. Extend the odd-index argument and seek a uniform proof of (18.1), including the first uncovered case at 25.
2. Identify the integral comparison and the normalized real structure from an independent arithmetic construction.
3. Add Lean support for the remaining arguments. Keep the formal hypotheses and imported results explicit.
4. Complete mathematical review and final editing. Use the revision history and [file hashes](SHA256SUMS) to identify the version under review.
