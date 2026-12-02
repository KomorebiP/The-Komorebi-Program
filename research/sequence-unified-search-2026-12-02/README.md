# One sequence search
Author: Komorebi P.

The sequence reader uses one query, one ranked result list and optional filters.
Names, identifiers, formula fields and exact stored-term patterns share this
entry point. Maintained records, generalized families, graph formulas, coverage
admissions and archived rational models retain their own typed record IDs.
Equal-ranked maintained constructions precede source metadata; exact identifier
matches retain precedence. Repeated discovery entries for maintained records
are omitted, without identifying distinct mathematical objects.

Exact patterns search stored terms only. Metadata-only indexes cannot establish
term matches, exclusions or external sequence identities. Existing source grades,
offsets, formula arrays, modular eligibility and census scopes are unchanged.
The maintained catalogue still has 2,382 records and 7,475 representations;
the five discovery indexes contain 44,959 typed records, not unique formulas.

Old query links and saved search modes enter the same form. Workspace links
retain its filters as well as the query and current selection. Static directories
for all five collections remain linked without JavaScript. Tools remain optional.

Checks: `node --test tools/test_sequence_unified_search.mjs` and
`node tools/test_sequence_unified_search_browser.cjs BASE OUTPUT`.
The latter checks keyboard selection, exact patterns, collection filters,
saved-state restoration, desktop/390px/320px layout, enlarged text and no-JS
directory access. These are bounded interface checks, not accessibility certification
or new mathematical evidence. No new formula, OEIS admission or theorem is claimed.
