# Bounded exact checks — Machine Societies II v0.2

Author: Komorebi P.

## Frozen scope and outcome

The recorded computation completed successfully and its v2 manifest passed the installed computation-audit validator with the project root supplied. The result is finite evidence, not a universal theorem or empirical study.

The suite:

1. Reproduces the documented v0.1 command using a byte-identical copy of the recovered script. Its source and HANDOFF hashes agree with the recovered SHA256SUMS record.
2. Independently derives feasible action bounds and recursively counts all histories for horizons 1 through 6, with and without a minimum of one accepted service per epoch. It cross-checks all 16 combinations of capacity, discovery flag, and service regime against the archived action catalogue.
3. Checks the two-epoch discount objective exactly using Fraction at 0, 1/4, 1/2, 51/100, 3/4, and 1. The unchanged archived source also retains six floating-point assertions with tolerance 1e-12; those are reproduced, not presented as exact rational arithmetic.
4. Checks the six corrected population values, all three bilateral barter swaps and all six allocations, the two- and three-identity substitute-game Shapley allocations (2 and 6 orderings), one-week savings of 3700, and fallback net value 460.
5. Checks the four-period obsolescence formula by direct sum, a finite geometric formula, and all 16 independent binary trial sequences with an absorbing first failure. Revenue arrives at period end only if the discovery survives that period. The exact net value is 2469354/15625.

The four-slot model has no terminal viability or reserve condition. Its finite-horizon optimum is not a sustainable long-run policy certificate.

## Reproduction

Preserve the relative layout with `source_v01/` and `manuscript_v02/` as sibling directories. The computation project root is their common parent. To avoid invalidating existing receipts, reproduce in a fresh copy of the project in which `manuscript_v02/evidence/` has not yet been created. Do not overwrite the frozen evidence directory.

The computation contract is `manuscript_v02/checks/computation_contract.json`. Its `execution_artifacts` list gives all declared project inputs. Use the installed computation-audit runner with that contract, those exact `--input` paths, output directory `manuscript_v02/evidence`, four declared results (`results.json`, `source_provenance.json`, `v01_reproduction_stdout.txt`, `v01_reproduction_stderr.txt`), and command:

```
python3 manuscript_v02/checks/verify_bounded_examples.py
```

The original run imposed a 30-second wall bound, a 20-second per-process CPU bound, 1 GiB address-space bound, one CPU, one conventional numerical-library thread, and 1 MiB output bound. No random sampling or third-party computation library was used.

Validate the resulting manifest using the installed `validate_manifest.py MANIFEST --root PROJECT` command. `completed` records execution; mathematical interpretation still requires the contract and code review summarized above.
