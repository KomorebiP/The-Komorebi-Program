# Reproduction report

## Exact experiments

The original verifiers were replayed from their documented commands in a disposable copy. All eight completed results matched the baseline JSON in full, including all mathematical fields and recorded scope. Windows CRLF output accounts for the raw-byte differences in the result files. All eight fresh bounded-run manifests validated with the original validator. The staged repository then replayed the same eight families using its standalone wrapper.

| Family | Exact replay checks |
| --- | --- |
| v0.2 foundations | Reproduced the untouched v0.1 four-slot verifier. Independently checked all 16 local state/regime catalogues and histories for horizons 1–6, six exact discounts, six population entries, barter, duplicate identities, savings and 16 obsolescence paths. The reproduced v0.1 verifier itself has six tolerance-based assertions. |
| v0.3 continuation | Three-state kernel, all listed horizon cases through 12, 25 pipeline budgets, claim split totals (1) and (8/5), and the named verification payoffs. The count at horizon 12 is 31,262,336 terminal histories in the declared regime. |
| v0.4 integrated capacity | 338 complete bounty and 338 capped frontier instances, 52 royalty optima, 162 copy optima, and local certificate catalogues of 72, 47 and 76 action shapes. |
| v0.5 validation risk | 200 complete branch-set comparisons, 2,800 expected-value comparisons, 30 explicit policy cases and all 33 local failure-potential transitions. |
| v0.6 sequential discovery | 530 parameter cases, 398 complete branch-set cases, 2,122 optional-value comparisons and 31,255 accepted explicit policy trees under the frozen enumeration. |
| v1.0 agency | 14,424 liquidity cases, 1,728 bargaining cases, 729 acceptance-error cases, 8,856 overhead cases and 351 coalition games. |
| v1.0 reproduction and time | 1,260 population cases, 14,976 copy comparisons, 13,120 funding comparisons and 5,184 terminal cases. There are 46,224 observed state/action-history tree occurrences over the tested parameter specifications. |
| v1.0 strategic verification | 8,640 individual audit parameter cases, 5,256 coalition-gain comparisons, 324 detector-capture cases and 806,390 explicit bounded-loss path replays. |

The source verifiers use exact integers and rational fractions, with the documented v0.1 exception independently checked in rational arithmetic. The coverage is the finite scope in the shipped contracts. Universal statements rely on the proofs.

## Replaying the staged files

Run from the repository root with Python 3.10 or later.

```sh
python3 -X utf8 -B tools/replay_exact.py --output ../exact-replay
python3 -X utf8 -B tools/foundations_oracle.py
python3 -X utf8 -B tools/capacity_oracle.py
python3 -X utf8 -B tools/institution_edges.py
```

The replay wrapper copies each case's required inputs to the new run directory and retains logs, result files and receipts with input, baseline and output hashes. The archived v0.2 verifier invokes the command `python3` to reproduce v0.1. Windows must have a working `python3` command on PATH. The staged replay was tested on Windows AMD64 with Python 3.12.14 and that command mapped to the same interpreter. Initial archived replay reached the Microsoft Store alias for v0.2 and failed. Replaying with a working alias completed. Both attempts are preserved.

The original bounded-run wrapper enforced wall and combined log limits, with the requested thread environment. Its historical CPU-time, affinity and address-space caps require POSIX controls, so those three flags were omitted for the Windows replay. The staged portable wrapper enforces the 30- or 60-second elapsed timeout. The private audit archive retains the original commands, manifests and fresh results, plus the portability failure. The first v0.4 failed receipt records an expected count of 82 where the complete relaxed action catalogue has 72. The audit reproduced that assertion failure with the frozen snapshot. Both failures stay in the private audit archive.

## Independent spot checks

- Foundations. A graph and integer dynamic program confirm the three-state continuation kernel, the stated G.2 and G.3 formula checks through horizon 16, and the two-period comparison at 13 rational discounts. A.1 has a record-length counterexample for a mechanism-dependent trial schedule.
- Capacity. An independent policy-tree outcome solver checked 192 committed outcome sets, 192 failure intervals and 1,344 optional expected maxima. A zero-probability success branch can still make a promised bounty infeasible at (H=3,B=3).
- Information and audits. A two-period example admits four observed-history policies and six latent event-labelled trees. This distinction reproduces 46,224 valid tree occurrences versus 66,096 in historical counting at the stated population. The separate hidden-state matching example gives value (1/2) under observation-respecting policies and (1) under full observation. An interval construction checked 1,954 exact feasible audit-marginal schedules under the hard cap.

## Build and PDF checks

See [release notes](GITHUB_RELEASE_NOTES.md) for both build routes and dependencies. Tectonic compiled the final candidate from the staged LaTeX and same vector figures. A preliminary Tectonic build revealed a missing set-difference glyph in its package/font combination. The final source uses the supported set-difference command, and the symbol is present in the final PDF. The final log has no overfull box, missing glyph, unresolved reference or duplicate-label diagnostic. It contains underfull box notices and regular-weight fallbacks for mathematical fonts that lack a bold face.

PDF verification used PyMuPDF 2.2 and Pillow. The optional render writes all 138 pages at 110 dpi and numbered contact sheets. You can rerun the checks with the repository tools and use the PDF named in `SHA256SUMS.txt`.

```sh
python3 -X utf8 -B tools/check_pdf.py release/Komorebi_Machine_Societies_II_Monograph_v1.0.2.pdf
python3 -X utf8 -B tools/check_navigation.py release/Komorebi_Machine_Societies_II_Monograph_v1.0.2.pdf --output ../navigation.json
```

Figure regeneration in a working copy uses Matplotlib with Liberation Sans installed. Run the four `plot_*.py` scripts in `manuscript_v102/`. Each reads its pinned historical result fixture at the supplied sibling path. The distributed vector figures are the original checked illustration bytes. Their data were replayed, and the final embedded figures were visually inspected.
