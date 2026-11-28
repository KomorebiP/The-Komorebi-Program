# Restored-source sequence coverage

Author: Komorebi P.

KCE-02 adds 717 distinct source-conditional labels beyond the previous 88,774,
yielding 89,491/401,918 (about 22.2660%). The accepted edition contains 845 admissions
relative to the original 88,646-label baseline, including all prior 128 with
their exact original model/source bindings. Seventeen reconstructed parent
definitions are baseline labels and are not counted as new coverage.

The strongest theorem is the all-index integrality and totality of the guarded
scaled finite-sum models, together with the inherited expression, causal
recurrence and formal-series construction theorems, conditional on recorded
parent hypotheses. See PROOFS.md and the preserved KCE-01 proofs. This is not
an all-index proof of the OEIS source identities.

The bounded final run passed 12 unit methods, 23,601 independent term positions,
2,044 noninitial recurrence positions, 3,097 parent source positions and a
separate 1,254-position audit of all 17 restored parents. The last two scopes
overlap and must not be added as distinct positions. All 845 formula mutations,
845 offset mutations and 845 changed-term controls were detected.

## Accepted-record audit

With Python and the already installed SymPy 1.14.0:

    python -B src/verify_package.py
    python -B -m unittest discover -s tests -v
    python -B src/check_delta.py --data data --result results/replayed.json

The checker replays source certificates using the producer parser and evaluates
terms with a separate arithmetic implementation. It does not independently
audit the parser or source theorem. Exact integer JSON values are preserved.

## Discovery replay and provenance

`computation_contract.json` and the local bounded-run manifest record the full
discovery command, resource cap and before/after hashes. Discovery requires
the preserved predecessor coverage workspace, KCE-01, recovered projection and
Stage 22 database identified in INPUT_SHA256.json. The compact public packet
omits those large or historical inputs. Its accepted data, code, tests, proofs,
finite verification results and hash manifest are included. Public provenance
uses workspace-relative paths; the original local run record is retained.

Source: OEIS Foundation Inc., https://oeis.org/, CC BY-SA 4.0; individual formula
attributions remain verbatim in data/sources.jsonl. The licensed extracts and
derivative records retain OEIS_LICENSE.txt. Original archives are unchanged.
