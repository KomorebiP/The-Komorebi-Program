# Setup and exploratory run history

The first read-only triage launch failed while importing the prior context
checker because its expressions dependency was not on sys.path. No candidate
or admission result was written. The launcher was corrected to add the pinned
predecessor src directory. Triage counts are not admission evidence.

The first seven-method compiler run had six passing methods and one conservative
rejection: the initial domain guard did not recognize (n-3)^2 as nonnegative on
all n>=0. A structural even-power guard was added. No source admission was based
on that failed run. Small benchmark expectations use exact integers throughout.

The first bounded producer pilot failed before writing records because the row
constructor passed offset twice. Its failed runner manifest, stderr and exact
producer snapshots are retained under results/pilot_v1. Before the next pilot,
source review also excluded aliases of n/k and unused aliases, preventing a
single-index condition such as n=2 from being treated as a constant binding.

pilot_v2 completed with 130 producer candidates, but a post-pilot unit run
revealed that the strengthened alias guard also rejected bare phi as a golden
ratio alias because phi is an inherited function name. The compiler now allows
that explicit constant alias only when it is not used in function-call form.
The previous producer is retained in pilot_v2/input_snapshots. The next bounded
producer runs its unit suite before scanning. No pilot is accepted coverage.

checker_v1 failed on A188011 at n=3: one subexpression n*r-3*r is exactly zero,
while the same declaration contains unrelated irrational floors. The initial
fallback required every floor argument to simplify to a rational. The corrected
checker first isolates those other floors by its own interval algorithm, using
symbolic rational simplification only for the unresolved integer boundary. The
failure manifest, stderr and original checker code are retained. The producer
and its 133 candidates were not changed by this checker correction.

validation_v1 completed with all 133 candidates, full database binding and the
89,624-label union. The accepted-record checker was then strengthened to replay
surrounding source uncertainty contexts and reject an injected conjecture header
for every model. validation_v2 repeats the entire bounded run with this extra
control; the prior successful run and its checker snapshot remain preserved.
