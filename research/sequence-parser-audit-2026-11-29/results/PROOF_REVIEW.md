# KPA-01 focused self-review

Claim card: for a finite expression E with a used free symbol r, a closed
replacement R, and consistent strict partial-real interpretations of each
operation, structural substitution preserves the corresponding values and domain
obligations. Scope: PROOFS.md KPA01-L01. No OEIS identity or universal parser
software theorem is inferred.

Primary verdict: proved as written in the restricted current statement.
The initial draft omitted the used-symbol hypothesis when claiming equality of
domains. If r is unused and R is undefined, substitution can remove a domain
requirement. The parser already rejects unused aliases. The statement was
restricted to match that rule, and strict operation semantics were made explicit.
This is an audited restriction, not a proofreading correction or a new route.

Dependencies: syntax and strict partial-function convention -> literal/variable
leaves -> same ordered arguments at each operation -> induction on the finite
tree. Closed R and no binders prevent variable capture. All leaves are internal
definitions; no external theorem is load-bearing.

Obligations passed: occurrence of r; closed R; no alias chains or n/k alias;
case-sensitive symbol binding; principal square-root branch; division by zero
retained as a domain obligation; zero exponent does not erase written operand
obligations; unary/power and product precedence fixed; no operation-order swap;
empty/invalid function arities rejected; full archived offset enforced.
Counterexample retained: the old END sentinel accepts three malformed tails.
Those controls refute universal input consumption by that frozen implementation;
all 133 actual declarations independently pass the new parser.

The finite evidence is pilot_v3: completed bounded run, 12 isolated standard-library
unit methods, 1428 deterministic differential cases, 133 source trees, 3358
source tokens, 77 aliases, 17 domain qualifiers, 7001 source positions and 9446
inequalities. The database binding checks 133 rows and 187 formula rows.
Each of six record-control categories accounts for 133 changed inputs/trees.
The final validation_v2 completed after the restricted statement was saved.
Its only later computation change adds namespaced differential record IDs.
All mathematical assertions, parser code and measured counts are unchanged.

Not addressed: formal verification of all parser inputs; independent human
review; Lean; source identity beyond the declared conditional binding; older
845 admissions using other grammars; new coverage discovery. The smallest next
obligation is a separately specified grammar extension with this parser gate.

Review provenance: same-agent adversarial self-review. The separate parser and
arithmetic implementations are software separation, not an independent author.
No subagent or external referee was used.

Proofreading self-review covered the new proof, scope notes and this report.
Routine edits: explicit domain language and local wording. Mathematical-token
changes during proofreading: none. The occurrence/strictness restrictions above
belong to the correctness audit. No unresolved local typo is known.
