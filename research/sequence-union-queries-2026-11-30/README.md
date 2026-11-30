# SUQ-01: direct typed endpoint-union queries

Author: Komorebi P.

This compact delta exposes three complete fixed-model query scopes: membership at any declared modulus; the full rational/four-lane union OR modular union; and the alternative tail rational/four-lane union OR modular union. Counts are 1,438,179,518, 1,475,409,038 and 1,484,507,673 ordered nonself label pairs respectively. They are inherited, not new formula counts. Do not add the alternatives.

The browser shows every admitting modulus and every denominator guard. It preserves scope, endpoints and target filter in fragment links and notebooks, exports filtered target IDs with their model-source hash, and invalidates stale targets/exports when context changes. A separately checked raw-model membership/exclusion certificate is offered when construction fits the engineering bounds. Index lookups and arithmetic certificates remain different records.

This is an audit/source delta, not a full website or duplicate corpus. The two compact UWS class indexes, frozen SUT checker/input packet and optional rational model archive are external hash-bound inputs. All are retained in the maintained repository and predecessor downloads. No script downloads them or installs dependencies.

With Node 24 and the frozen UWS-01 data directory available:

    node src/verify_queries.mjs data/query-selection.json reader-new.json /path/to/UWS-01/data

With Python 3.11+ and the unchanged SUT-01 packet available:

    python -B src/check_queries.py --selection data/query-selection.json --reader reader-new.json --output comparison-new.json --sut-packet /path/to/SUT-01

Check a supplied certificate using standard Node libraries:

    node src/check_certificate.mjs data/certificates/modular-only-membership.json
    node src/check_certificate.mjs data/certificates/modular-only-membership.json --models /path/to/rational-models.jsonl.gz

Without --models, arithmetic is checked for the supplied raw P/Q only, and archived_bindings=false. With the exact 6ddf5c... model archive, the complete P/Q and archived offsets are compared as well. Even archived_bindings=true does not prove an OEIS source identity. Use fresh output paths. Browser tests require the maintained site plus an already installed browser/Playwright. Repo-only tests retain their repository fixture paths.

Private bounded-run v2 manifests, raw logs and earlier failed/superseded runs remain local. Public results/computation-provenance.json is an explicit hash-linked summary, not a substituted v2 manifest. Node/Python finite checks cover 64 complete target rows in three scopes and 4,096 declared pairs; they do not constitute an all-pair software proof.

Archived labels/model records inherit the source attributions, offsets, licenses and CONDITIONAL binding grades of the referenced predecessor packets. Public author remains Komorebi P.
