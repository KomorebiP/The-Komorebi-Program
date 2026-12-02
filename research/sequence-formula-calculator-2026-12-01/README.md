# Exact values of a selected formula — SFA-10
Author: Komorebi P.

Enable tools in the unified Sequence Library, open a checked declaration with
an expression-model certificate, and choose Calculate this formula. Enter the
actual index n, not a position in an archived array. Results stay beside that
formula. CSV and JSON retain the declaration ID, certificate binding, starting
domain, actual indices and conditional external identity.

The mathematical input is the unchanged authenticated SFA-08 subset: 839
declarations, 666 model associations on 662 owner labels, and 655 distinct
expression/domain/model bindings. The 173 finite-only leads are not calculator
models. These units do not count distinct mathematical functions. No new OEIS
admission or endpoint is created.

Replay with Python 3.10+ and Node.js24, without third-party packages:

    node --test tools/test_sequence_formula_calculator.mjs
    python -B tools/check_sequence_formula_calculator.py --output calculator-audit.json

The arithmetic audit checks every retained model association against a separate
direct expression evaluator at local indices 0..63 and 73..80: 1,332 windows and
47,952 values. It also rechecks the inherited source and symbolic phase evidence.
This is finite implementation evidence, not a proof of external OEIS identity.
The all-index parsed-expression result is the inherited SFA-08:T3 contract.

Original source material remains attributed to OEIS Foundation Inc. and its
contributors under CC BY-SA 4.0. Source statements and author/date attributions
remain in the unchanged SFA-08 edition.
