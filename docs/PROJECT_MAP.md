# How the Komorebi works fit together

**Komorebi P. · Project map · Updated 6 December 2026**

[Project overview](START_HERE.md) · [Demonstrations](DEMONSTRATIONS.md) · [Browse every work](BROWSE.md) · [Current work queue](FINALIZATION_QUEUE.md)

The Komorebi Program studies what happens when a mathematical object is
represented in parts, operated on through those parts, and reconstructed.
Its central questions are what a representation preserves, which operations
can be transferred, what information is needed to recover an answer, and
how the remaining obstruction can be described.

[Realization Calculus](works/realization-calculus-book.md) develops the
operations and constructions. [Komorebi Space](works/komorebi-space.md)
provides the broader setting for comparing realizations. The remaining works
develop, test, or apply these ideas in particular mathematical and computational
settings, each under its own hypotheses.

Use this map as a navigational synthesis of the collection, not as a proof
dependency graph or a new assessment of mathematical correctness.

- [The common mathematical pattern](#common-pattern)
- [Finite foundations and the twelve core papers](#foundations)
- [Books, realization boundaries and repair](#limits-and-repair)
- [Sequences, arithmetic and exact computation](#sequences-and-arithmetic)
- [Signals, physical models and engineering](#physical-models)
- [Machine-native mathematics, inference and machine societies](#machine-native-research)
- [Open mathematical research](#open-research)
- [Documented connections](#documented-connections)
- [Software, proofs and evidence](#software-routes)

The maintained [catalogue](BROWSE.md) lists 12 core papers, 20 books and
companion volumes, 49 research programs, five software packages, and five
experiments (91 primary works in total). The [status catalogue](STATUS_CATALOG.md)
also identifies 71 supporting collections. These are catalogue counts, not
counts of theorems, discoveries, or completed research problems.

<a id="common-pattern"></a>

## The common mathematical pattern

A finite linear example makes the relationship between the main works concrete.
Suppose a source space and a target space have complete projector decompositions
`I = sum P_i` and `I = sum Q_j`, respectively, and an operator `T` maps
the source to the target. Then its transfer blocks and reconstruction are

```math
T_{ji}=Q_jTP_i,\qquad
T=\sum_{j,i}T_{ji}.
```

The full family of blocks represents the same operator. Keeping only selected
blocks, reducing precision, or observing a summary may discard information.
Those changes require an additional reconstruction or error argument.
In this example the exact residual is the sum of the omitted blocks.

| Mathematical question | Main concepts | Where to begin |
|---|---|---|
| How is an object split into usable parts? | Seeds, packets, projectors and coordinate systems | [Paper I](works/paper-i.md) |
| How are descriptions related at different resolutions? | Refinement, weighted paths and integral separation | [Paper II](works/paper-ii.md) |
| Which operations survive a representation change? | Typed transfer, composition and compatibility | [Paper III](works/paper-iii.md), [operator guide](OPERATOR_AUDIT.md) |
| What cannot be recovered from the available observations? | Kernels, residuals, fibers, precision and obstructions | [Realization Boundaries](works/realization-boundaries.md), [recovery demonstration](demonstrations/RECOVERY.md) |
| What additional data would make a transfer or reconstruction valid? | Repair, sufficient resolution, supplementary observations and certificates | [Sufficient Resolution](works/sufficient-resolution.md), [Constructive Repair](works/constructive-repair.md) |

The same questions motivate the more specialized branches below. The finite
identity is an illustration, not a proof that the same decomposition exists
in every nonlinear, infinite-dimensional, arithmetic or physical model.
For notation and explicit composition laws, use the [notation index](NOTATION_INDEX.md)
and [operator catalogue](operators/catalog/README.md).

**How to read the relationships:** cards and subject tables describe
recommended reading routes; the documented-connections table records
particular source-supported uses. Neither should be read as a complete
formal dependency graph.

<a id="foundations"></a>

## Begin with the finite foundations

For a first mathematical reading, the suggested order is **Paper I → Paper II → Paper III**.
Vectors, matrices, linear maps, kernels and images provide a useful starting
background. Individual chapters state additional algebraic and analytic assumptions.

<div class="project-map" role="group" aria-label="Suggested foundation reading order">
<div class="map-card"><h3>1. Describe the parts</h3><p><a href="works/paper-i.md">Paper I: Typed systems and exact packet coordinates</a></p><p>Seeds, operator actions, packet families, and reconstruction.</p><p><a href="demonstrations/PACKETS.md">Try operator reconstruction</a></p></div>
<div class="map-card"><h3>2. Compare resolutions</h3><p><a href="works/paper-ii.md">Paper II: Refinement, transfer, and integral separation</a></p><p>Coarse and fine coordinates, weighted paths, and lattice constraints.</p><p><a href="demonstrations/REFINEMENT.md">Try residue refinement</a></p></div>
<div class="map-card"><h3>3. Track compatibility</h3><p><a href="works/paper-iii.md">Paper III: Typed transfer and obstructions</a></p><p>Composable operations, chosen connections, nonlinear coordinates, and defects.</p><p><a href="demonstrations/RECOVERY.md">Begin with a recovery obstruction</a></p></div>
</div>

[Realization Calculus](works/realization-calculus-book.md) collects the core
development. [Komorebi Space](works/komorebi-space.md) develops the broader
setting for comparing realizations. Their pages identify the relevant editions
and evidence.

## Choose an application or extension

The groups below organize subjects. They do not assert that every paper in one
group is a formal prerequisite of the next group.

<div class="project-map" role="group" aria-label="Core paper subject map">
<div class="map-card"><h3>Functions, signals, and evolution</h3><p><a href="works/paper-iv.md">IV: Cyclic analytic functions and reciprocal families</a></p><p><a href="works/paper-v.md">V: Polyphase signal calculus</a></p><p><a href="works/paper-vi.md">VI: Transfer semigroups and their realizations</a></p><p>Begin with series, signal indexing or linear evolution as appropriate. Analytic convergence and probability assumptions belong to the selected result.</p></div>
<div class="map-card"><h3>Quantum and computation</h3><p><a href="works/paper-vii.md">VII: Quantum seed calculus</a></p><p><a href="works/paper-viii.md">VIII: Packet algorithms and exact compilation</a></p><p>Packet algebra connects to finite quantum examples and algorithms. Physical interpretation, performance, and hardware behavior need their own evidence.</p></div>
<div class="map-card"><h3>Arithmetic and comparison</h3><p><a href="works/paper-ix.md">IX: Arithmetic packets and local deformation</a></p><p><a href="works/paper-x.md">X: Residual seeds and conditional completion</a></p><p><a href="works/paper-xi.md">XI: Arithmetic realization and conditional comparison</a></p><p><a href="works/paper-xii.md">XII: Patching support and conditional automorphic completion</a></p><p>Use each work's algebraic and arithmetic hypotheses. A finite construction does not discharge an open arithmetic premise.</p></div>
</div>

For an example before a paper, use the [core-paper example index](LEARNING_MAP.md#start-from-a-core-paper).
Paper XI's [Conjecture 66 obligations](works/paper-xi.md#before-you-start) remain
open. Paper XII retains its [original and amended claim distinction](works/paper-xii.md#before-you-start)
and explicit arithmetic inputs.

<a id="limits-and-repair"></a>

## Connect the books by the question you are asking

| Question | Starting works | Concrete introduction |
|---|---|---|
| What can a representation retain or recover? | [Realization Boundaries](works/realization-boundaries.md), [Information Realization](works/information-realization.md), [Sufficient Resolution](works/sufficient-resolution.md) | [Recovery demonstration](demonstrations/RECOVERY.md), then [kernels](examples/10_KERNELS.md). |
| How can an obstruction be repaired? | [Constructive Repair](works/constructive-repair.md), [Grounded Abstraction](works/monographs-grounded-abstraction.md) | [Repair directions](examples/25_REPAIR_MENUS.md) and [reusable calibration](examples/23_CALIBRATED_CONTINUATION.md). |
| How should a proof or inference retain its evidence? | [Proof Path Theory](works/proof-path-theory.md), [Komorebi Methodology](works/komorebi-methodology.md), [Certified Inference](works/certified-inference.md) | [Proof certificates](examples/21_PROOF_CERTIFICATES.md) and [a Gaussian update](examples/26_GAUSSIAN_UPDATE.md). |
| How do finite constructions enter models? | [Special Functions](works/monographs-special-functions.md), [Large Signal Model](works/monographs-large-signal-model.md), [Quantum and Circuits](works/monographs-quantum-and-circuits.md), [Physics](works/monographs-physics.md) | Start with the relevant [paper example](LEARNING_MAP.md#start-from-a-core-paper), then inspect the model's assumptions. |
| What changes with hidden state or interacting systems? | [Machine Societies](works/monographs-machine-societies.md), [Machine Native Reasoning](works/monographs-machine-native-reasoning.md) | [Hidden memory](examples/22_HIDDEN_MEMORY.md), followed by each work's recorded review scope. |

These are subject connections. A shared term such as “residual” or “packet” is
not sufficient to transfer a theorem between different settings.

### Further foundational branches

- [Representation Calculus](works/representation-calculus.md),
  [Resolution Semantics](works/resolution-semantics.md), and
  [Logical Resolution](works/logical-resolution.md) develop more explicit
  representation, observation and reconstruction interfaces.
- [p-adic Canonical Realization](works/padic-canonical-realization.md) studies
  minimality and uniqueness for the stated finite linear realizations.
  [KZFC and Residual Reflection](works/kzfc-multiverse.md) investigates
  conditional logical and foundational constructions.
- [Proof Path Theory](works/proof-path-theory.md) connects typed proof records
  and finite checking to the question of comparing proofs. Its scoped trace
  checker is distinct from a general solution to proof simplicity.

The current [Realization Boundaries evidence](works/realization-boundaries.md#evidence)
records completion of 45/45 registered companion contracts; the
[Komorebi Space evidence](works/komorebi-space.md#evidence) records formal
counterparts for all sixteen principal theorem groups. These are bounded
release contracts, not claims that every application or continuation is closed.

<a id="sequences-and-arithmetic"></a>

## Sequences, arithmetic and exact computation

This branch makes the transfer approach concrete through generating functions,
recurrences, coefficient extraction, residue classes, modular observations
and exact integer calculations. It connects the analytic and arithmetic
papers to a searchable collection of mathematical models.

| Research route | Start here | What to inspect |
|---|---|---|
| Special functions and recurrence families | [Special Functions](SPECIAL_FUNCTIONS.md), [Paper IV](works/paper-iv.md), [Euler signal bridge](works/euler-signal-bridge.md) | Reciprocal series, multisections, function representations and exact operator identities. |
| Sequence formulas and transfer networks | [Sequence Library](SEQUENCE_LIBRARY.md), [Transfer Network](SEQUENCE_TRANSFER_NETWORK.md), [Sequence Atlas](SEQUENCE_ATLAS.md) | Formula variants, generating functions, archived rational models, exact calculators and transfer certificates. |
| Reconstruction at finite precision | [Directional ghosts](DIRECTIONAL_GHOSTS.md), [Paper IX](works/paper-ix.md) | Prime-power ambiguity fibers, directional logarithmic derivatives, supplementary measurements and contracting transfers. |
| Binary constraints and graph realizations | [Parity array transfer](PARITY_ARRAY_TRANSFER.md), [Lattice polyphase graphs](LATTICE_POLYPHASE_GRAPH.md) | Exact residue-class factorization, graph counts and scoped weighted graph-realization bounds. |
| Arithmetic reconstruction and obstructions | [AddMul Arithmetic Reconstruction](works/addmul-arithmetic-reconstruction.md), [Prime-Contact Coherence](works/prime-contact-coherence.md), [p-adic Canonical Realization](works/padic-canonical-realization.md) | Carry and valuation constraints, finite reconstruction and the limits of global arithmetic extensions. |

### Sequence Library: what the counts mean

[Open the unified search and calculator](https://KomorebiP.github.io/The-Komorebi-Program/sequence-library.html)
to explore the maintained formulas, generalized families, graph and array
formulas, coverage admissions and rational models. The dated research
records distinguish those collections from one another.

| Recorded scope | Count and interpretation |
|---|---|
| [Unified search, 2 December 2026](../research/sequence-unified-search-2026-12-02/README.md) | 2,382 maintained records with 7,475 representations; 44,959 typed discovery records across five indexes. These are not unique infinite sequences or unique formulas. |
| [Quadratic coverage, 29 November 2026](../research/sequence-quadratic-coverage-2026-11-29/README.md) | 89,624 of 401,918 labels in the accepted union; OEIS source binding remains conditional. |
| [Deduplicated modular union and certified tails, 30 November 2026](../research/sequence-union-tail-2026-11-30/README.md) | 1,438,179,518 ordered nonself modular model-label pairs across sixteen declared scopes. Combined full rational/modular union: 1,475,409,038 typed endpoint pairs. The alternative tail total is 1,484,507,673. |

The two union totals are alternatives, not additive. Endpoint-pair admission
is relative to a stated transfer grammar, modulus or model cohort. It does
not mean that a billion distinct formulas have been proved, that all labels
are unconditionally identified with their OEIS definitions, or that every
admitted operator has been explicitly constructed. The [model inspector](../research/sequence-inspector-2026-11-28/README.md)
and [tail construction record](../research/sequence-union-tail-2026-11-30/README.md)
separate exact fixed-model witnesses, finite boundary data, and counting
criteria. Earlier dated census records remain historical.

For mathematical admission rather than search matches, use the
[OEIS identification proof gate](OEIS_IDENTIFICATION_PROOF_GATE.md),
[affine lane transfer gate](OEIS_AFFINE_LANE_TRANSFER_GATE.md),
[hypergeometric and P-recursive gate](OEIS_HYPERGEOMETRIC_AND_P_RECURSIVE_PROOF_GATE.md),
and [algebraic and joint-transfer gate](OEIS_ALGEBRAIC_AND_JOINT_TRANSFER_GATE.md).
The [automation roadmap](OEIS_AUTOMATION_ROADMAP.md) explains the evidence
categories and remaining work.

<a id="physical-models"></a>

## Signals, physical models and engineering

| Subject | Reading route | Scope to keep in view |
|---|---|---|
| Signals and numerical evolution | [Paper V](works/paper-v.md), [Paper VI](works/paper-vi.md), [Signal Reconstruction](works/signal-reconstruction.md), [Streaming SKAT](works/streaming-skat.md) | Exact polyphase identities, finite models, analytic hypotheses and empirical or numerical limitations. |
| Quantum and computation | [Paper VII](works/paper-vii.md), [Paper VIII](works/paper-viii.md), [Quantum and Circuits](works/monographs-quantum-and-circuits.md) | Finite quantum constructions, exact compilation and selected formal contracts; broader physical claims and measured GPU performance require separate evidence. |
| Physics | [Physics collection](PHYSICS_COLLECTION.md), [Physics monograph](works/monographs-physics.md) | Packet currents, phase, continuum comparisons and additional research on curvature, energy and origin locking; each model has its own assumptions and open obligations. |
| Circuit synthesis | [Smith chart and RLC research](../research/smith-chart/unified/README.md) | Exact synthesis, circuit certificates and scoped lower bounds under the declared topology and component assumptions; practical global margins and broader synthesis questions remain separate. |
| Computational chemistry | [Three-query Hamiltonian recovery](COMPUTATIONAL_CHEMISTRY.md) | A specified nine-state, 21-parameter Hamiltonian family has an exact three-action-query recovery result; full molecular accuracy, novelty and speed advantage remain open. |
| Distribution calculations and inference | [COS Method](works/monographs-cos-method.md), [K-COS numerical certification audit](KCOS_NUMERICAL_CERTIFICATION_AUDIT.md), [Certified Inference](works/certified-inference.md) | Spectral and Gaussian reductions, numerical enclosures, exact finite certificates and recorded acceptance/rejection conditions. |

A useful way to study this branch is to follow
[wavelets and polyphase transfer](demonstrations/WAVELET_POLYPHASE.md) or
[quantum phase and measurement](demonstrations/QUANTUM_PHASE_MEASUREMENT.md)
before opening the corresponding technical work.

<a id="machine-native-research"></a>

## Machine-native mathematics, inference and machine societies

The machine-oriented works ask how representations, proof records, state,
observations and interventions can be used by computational systems. They
range from finite mathematical contracts to theoretical models and experimental
implementations.

- **Mathematical method:** [The Possibility for a Machine Native Mathematics](works/machine-native-mathematics-essay.md),
  [Komorebi Methodology](works/komorebi-methodology.md) and
  [Proof Path Theory](works/proof-path-theory.md).
- **Reasoning and learning:** [Large Signal Model](works/monographs-large-signal-model.md),
  [Machine Native Reasoning](works/monographs-machine-native-reasoning.md),
  [Grounded Abstraction](works/monographs-grounded-abstraction.md),
  [Machine Understanding](works/research-machine-understanding.md) and
  [Self-Improving Intelligence](works/monographs-self-improving-intelligence.md).
- **Collective systems:** [Machine Societies](works/monographs-machine-societies.md)
  and [Machine Societies II](works/monographs-machine-societies-ii.md).
  The second volume's audited revision 1.0.2 records written review of 49
  propositions and eight exact experiment families on specified finite inputs.
  It does not claim Lean coverage or general empirical validation.
- **Implementation and experiments:** [Research programs](browse/RESEARCH.md),
  [Experiments](browse/EXPERIMENTS.md) and the [Incubator](INCUBATOR.md)
  collect workspace, J-space, OSL/Neuralese, RRCT, SRIC and hardware studies,
  including negative results and unexecuted gates.

The scoped Machine Native Reasoning admission is 27/27 selected Reviewed
Core results, not certification of its entire 97-chapter reading edition.
The Large Signal Model's 87/87 registered proposition mappings concern its
explicit mathematical model, not a demonstrated learning-performance result.
Read the individual evidence records before extending these claims.

<a id="open-research"></a>

## Open mathematical research

The following routes connect the program's constructions to larger open
questions. Progress on a finite or conditional subproblem does not establish
the global conjecture.

| Direction | Source and evidence route | Remaining endpoint |
|---|---|---|
| Hilbert's twelfth problem | [Ambient dual slice](works/hilbert12-ambient-dual-slice.md), [analytic Fourier](works/hilbert12-analytic-fourier.md), [cubic divisors](works/hilbert12-cubic-divisor.md) | Exact analytic comparison and the required global class-field realization. |
| Hilbert's twenty-fourth problem | [Proof Path Theory](works/proof-path-theory.md) | A general, justified comparison and simplicity theory for proofs. |
| Strong Artin and Langlands | [Strong Artin](works/strong-artin-reader.md), [Paper XI](works/paper-xi.md), [Paper XII](works/paper-xii.md) | Global automorphic attachment and the outstanding arithmetic premises; Paper XI's Conjecture 66 obligations remain open. |
| ABC and related valuation problems | [ABC global branch](works/abc-global-rr8.md), [ABC evidence reader](works/abc-reader.md), [IUT Valuation Hulls](works/iut-valuation-hulls.md) | Uniform global inequality and the missing arithmetic/valuation witness. |
| Other conjectures and constants | [Collatz and Riemann](works/collatz-and-riemann-readers.md), [Hodge](works/hodge-reader.md), [Inverse Galois](works/inverse-galois-reader.md), [Beal](works/beal-reader.md), [Lehmer](works/lehmer-reader.md), [Catalan constant](works/catalan-constant-reader.md) | The general conjectures and irrationality target remain open; the linked work records the narrower progress. |

See [Future Developments](FUTURE_DEVELOPMENTS.md) for the author's published
research priorities and [the finalization queue](FINALIZATION_QUEUE.md) for
the separate completion requirements. This table does not replace either record.

## Documented connections

The following source passages support narrower statements than the broad
reading map. Read the linked statement and its hypotheses before using a result.

| Earlier work → later use | What the source actually records | Source |
|---|---|---|
| Paper I → Paper III's starting framework | The introduction credits Paper I with typed seeds, operator grammars, exact projector packets, generated hulls, and reconstruction. This is a statement of background use. | [Paper III, purpose and formal status](https://KomorebiP.github.io/The-Komorebi-Program/read/paper-iii/finite-coordinates.html#L8). |
| Paper II → Paper III's coordinate transport | The canonical triangle holonomy result names the inherited `refineCoordinates_comp` and `refineCoordinates_self` declarations. This is an explicit inherited formal dependency recorded by the manuscript. | [Result and inherited names](https://KomorebiP.github.io/The-Komorebi-Program/read/paper-iii/finite-coordinates.html#L534), then the [refinement boundary](https://KomorebiP.github.io/The-Komorebi-Program/read/paper-iii/finite-coordinates.html#L543). |
| Earlier finite contracts → Paper III's release scope | The manuscript distinguishes its thirty original result environments from definitions and interfaces, and separates Paper III declarations from inherited results. | [Finite contract and its denominator](https://KomorebiP.github.io/The-Komorebi-Program/read/paper-iii/finite-coordinates.html#L39). |

The coordinate-transport boundary matters: two complete coordinate presentations
are being compared. Discarding data or learning a coarse model introduces extra
structure. The inherited result does not automatically cover those operations.

This map records what the source says. It does not certify the source's proof
or rerun the inherited Lean projects. For exact formal declarations and replay
evidence, use the work's **Lean** and **Evidence** sections.

<a id="software-routes"></a>

## Software routes

[Komorebi Math](https://github.com/KomorebiP/komorebi-math/blob/main/docs/README.md)
contains Python implementations of selected finite constructions.
[Polyphase Float](https://github.com/KomorebiP/polyphase-float/blob/main/docs/README.md)
provides C arithmetic with explicit precision and rounding on its supported
platform. The [three standalone demonstrations](DEMONSTRATIONS.md) need neither
library. [First runs](FIRST_RUN.md) provides their separate installation routes.

Use the [software and library index](LIBRARIES.md) and
[code finder](browse/CODE.md) for research implementations. For the finite
operator vocabulary, consult the [operator guide](OPERATOR_AUDIT.md) and
[source-linked operator catalogue](operators/catalog/README.md).
All software retains its own release, environment and qualification scope.

<a id="proofs-and-evidence"></a>

## Follow a proof or reproduce a result

1. Choose the [work page](BROWSE.md) and open its current reading or source edition.
2. Use the [claim index](CLAIM_LINKS.md) or [written proof finder](browse/PROOFS.md)
   to locate the statement, its hypotheses and the actual argument.
3. Where Lean is available, use the [Lean source finder](browse/LEAN.md),
   [Lean browser](LEAN_BROWSER.md) and [execution guide](LEAN_EXECUTION.md)
   to inspect the recorded correspondence, pinned dependencies and replay steps.
4. Read the work's Evidence section and [records guide](RECORDS.md).
   For software and experiments, use the declared environments and exact
   acceptance and rejection controls in [verification](VERIFICATION.md).
5. Consult [sources and contributions](SOURCES_AND_CONTRIBUTIONS.md) and
   the [public project and authorship statement](PROJECT_STATEMENT.md)
   for attribution, review scope and AI assistance.

Completion stage, formal coverage and evidence basis are independent.
A published reading edition can contain conjectures; an accepted formal
contract can cover only selected statements; a finite regression test does
not establish a general theorem; and a successful compile is not a
corpus-wide soundness audit. See the [completion guide](COMPLETION_STATUS.md)
for the maintained definitions.

## Keep the current records together

Use the [finalization queue](FINALIZATION_QUEUE.md) for remaining work and
completion criteria, the [status catalogue](STATUS_CATALOG.md) for each
component's evidence, and the [records guide](RECORDS.md) for dated reviews and
their source bindings. These remain the maintained status records. This map
does not introduce a competing completion score.

The map is an editorial guide updated against published repository records.
It does not change source editions, claim classifications, proof coverage,
or the research queue. New mathematical results should first receive their
own source and evidence records before this map is revised to include them.

[Project overview](START_HERE.md) · [Demonstrations](DEMONSTRATIONS.md) · [Choose a reading route](READING_ROUTES.md)
