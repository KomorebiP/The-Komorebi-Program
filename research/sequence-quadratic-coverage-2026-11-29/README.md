# KCE-03: guarded quadratic-floor coverage extension

Author: Komorebi P.

The accepted extension adds 133 distinct source-conditional labels to the prior
89,491, yielding 89,624/401,918. All 845 prior admissions are preserved; the
current admission catalogue has 978 records over the original 88,646 baseline.
The bounded final run is results/validation_v2 locally and its portable public
projection in results/. Original failed and superseded runs are retained locally.

The exact construction handles floors and ceilings of guarded
quadratic surds with signed coefficients and nonunit denominators. All-index
integer-valuedness is separated from CONDITIONAL identification with OEIS labels.
PROOFS.md states the assumptions; original sources and offsets are retained.
Independent arithmetic checked all 7,001 source positions and 9,446 signed-square
inequalities. The nine-method suite includes 241,395 signed integer cases and
144 large near-square cases. All 133 controls in each source/offset/AST/guard/
context/term mutation category were rejected. Database binding checked all 133
records and all 187 literal F rows at those labels. Parser replay is shared;
proof review is same-agent self-review, with no new Lean or novelty claim.

Portable accepted-record audit (installed Python 3.12+ and SymPy 1.14.0):

```text
python -B src/verify_package.py
python -B -m unittest discover -s tests -v
python -B src/check_quadratic.py --data data --out results/replayed.json
```

Use a fresh result filename. Full discovery additionally requires the pinned
database, full source projection and predecessor workspace paths in INPUT_SHA256;
those large inputs are not duplicated in this compact packet. Source names,
terms and declarations are from OEIS Foundation Inc., https://oeis.org/, under
CC BY-SA 4.0. Individual source attributions and license text are retained.

The master handoff documents, archives and source_notes are immutable. This
delta is developed only under its own workspace. The installed Python and
SymPy are used without dependency downloads. Network use, if publication is
reached, is limited to the previously authorized GitHub CI and live verification.
