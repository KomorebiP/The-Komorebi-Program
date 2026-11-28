# SINS-01: inspectable rational models and federated discovery

Author: Komorebi P.

This edition adds access and constructive witnesses to the existing Sequence
Library. It does not increase the accepted OEIS-label union or the archived
transfer census. The five discovery collections remain separate namespaces:
2,333 interactive records, 46 generalized families, 537 graph/array records,
845 coverage admissions and 41,013 rational model labels. Their overlaps are
not a census of semantically unique formulas.

All 41,013 archived P/Q models have a static directory, exact decimal-string
coefficient downloads, retained offsets and an interactive inspector. The
browser constructs a regular causal multiplier over Q when admitted and within
its resource caps. It verifies a polynomial identity before offering a JSON
certificate. Source identification with OEIS remains CONDITIONAL.

The published site stores lossless compressed indexes with SHA-256 checks and
retains byte-identical raw JSON and source ZIPs as revision-bound release assets.
Native download links are rewritten to those exports, including without
JavaScript. Static model pages share their scope explanation and range download
link rather than repeating it for every label. No model coefficients are removed.

The original input is copied byte for byte from SHUB-01 and bound by
INPUT_SHA256.json. No upstream data is regenerated. Existing coverage, rational,
four-lane and modular receipts retain their earlier scopes and limitations.

Reproduce the independent finite audit using installed Python 3.12+ and Node 24+:

```text
python -B src/audit_witnesses.py --out results/replay
```

Use a fresh output directory. The producer is JavaScript BigInt; the checker
uses independent Python sparse polynomial arithmetic and Fraction series.
The accepted bounded run is summarized in results/audit.json and
results/bounded_run.json. Its original local manifest is retained separately.
No dependencies are downloaded. Network access for this continuation is used
only for the user-authorized GitHub publication, CI and live-site verification.

See PROOFS.md for the exact constructive identity and GAPS.md for non-claims.
The browser and maintained builder snapshots are included for inspection;
the whole repository is required to rebuild the reader site.
