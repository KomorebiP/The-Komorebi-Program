# Selected formal statements

**Komorebi P. · Edition 1.0**

The eight source files are independent Lean units. Each states its own hypotheses. The linked reports record the compiler version and the output of the axiom queries. They cover selected steps of the [working paper](../README.md).

| Source | Scope | Recorded declarations |
|---|---|---:|
| [Normal.lean](Normal.lean) | Congruences, normal lattices and limits under the stated assumptions | [18](axioms.txt) |
| [Forward.lean](Forward.lean) | Forward comparison and real transport implications | [24](forward-axioms.txt) |
| [Periods.lean](Periods.lean) | Bounded comparison and endpoint residues | [27](period-axioms.txt) |
| [Binomial.lean](Binomial.lean) | Spectral coordinates, two realizations and transfer | [16](binomial-axioms.txt) |
| [Mixed.lean](Mixed.lean) | Algebraic steps of mixed transport | [35](mixed-axioms.txt) |
| [Paths.lean](Paths.lean) | Selected ordered-path identities and implications | [35](paths-axioms.txt) |
| [Uniform.lean](Uniform.lean) | Parity, local cyclotomic identities, pole bounds, reduced changes and cocycle identities including the commutator | [33](uniform-axioms.txt) |
| [Kernel.lean](Kernel.lean) | Pentagon row, ratio identities, sign and valuation algebra, opposite terms and unit correction | [15](kernel-axioms.txt) |

## Replaying the reports

The original reports use Lean 4.37.0-rc2 at `97c12b4b3a30da846df0acb6ea9bedffa21428ea` and Mathlib at `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The [toolchain file](lean-toolchain) identifies the Lean release.

Use a prepared installation with the compiled Mathlib libraries and dependencies on `LEAN_PATH`. From this directory run

~~~sh
python -B ../verify.py --lean
~~~

This checks the compiler version, compiles the eight files, compares the axiom reports and runs the finite tests. The default command without `--lean` only reads the stored reports and sources before running the finite tests. We include no claim of end-to-end formalization.
