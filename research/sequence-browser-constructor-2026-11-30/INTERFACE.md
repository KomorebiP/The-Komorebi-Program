# SBC-01 implementation contract

Author: Komorebi P.

Frozen predecessor replay passes. New browser modules have no external imports
or dependencies except the independent checker imported by the root worker.
Inputs are loaded archived models `{id:'A000035',offset:0,p:['0','1'],q:['1','0','-1']}`;
integer IDs may also be accepted. Store complete raw bindings as
`{id:'SINS:A000035',archive_id:35,offset:0,p:[...],q:[...]}`. Do not normalize
or trim those stored raw coefficient arrays silently.

Default hard caps: input degree16, input digits64, coefficient bits4096,
intermediate polynomial degree128, shift0..3, weight degree0..3,
tail residual degree4, at most64 operator columns plus5 residual columns,
operations3000000, deadline8000ms. Lower caller limits are permitted for
testing, never higher. All cap/basis failures return unavailable, not general
nonmembership. Full and causal modes have no finite correction; tail does.

## Modules

`website/assets/sequence-constructor-core.mjs` exports
`CONSTRUCTOR_LIMITS` and synchronous
`constructBrowserOperator(source,target,options={mode:'full',max_shift:3,max_degree:3})`.
Result is `{status:'constructed',certificate,resources}` or
`{status:'unavailable',reason,resources}`. Modes are causal/full/tail.

`website/assets/sequence-constructor-checker.mjs` exports synchronous
`verifyBrowserOperator(certificate,source?,target?)`, returning
`{valid:true,mode,exactIdentities,rawBoundaryChecks,bindingsChecked}` or
`{valid:false,reason}`. No producer import or shared arithmetic module.
The root worker calls both and publishes constructed results only after the
independent checker passes against both loaded raw models. Optional bindings
mean only raw presentation matching; browser checking alone does not authenticate
an archive or strengthen CONDITIONAL source identities.

## Certificate schema

Common fields:

```text
schema: SBC01-operator-v1
record_id: SBC01:operator:A000035:A000338:<mode>:k3:d3:e4:v1
author: Komorebi P.
mode: causal | full | tail
scope:
  causal/full: full aligned local index n>=0; fixed endpoints over Q
  tail: eventual aligned local index n>=0; fixed endpoints over Q; finite correction is DATA
source_identity: CONDITIONAL
models_sha256: 6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8
index_scope: Aligned local index; original offsets are metadata, not absolute-index shifts.
source, target: raw bindings above
description_bytes: cost fields below
```

For causal mode: basis=null; ID suffix causal:k0:d0:e0:v1;
`causal:{numerator:[integer coefficient strings],denominator:[integer coefficient strings]}`.
Verify D(0) nonzero and N*P_source*Q_target=D*P_target*Q_source exactly.

For full/tail modes the root fields follow SUT-01's mathematical payload:

```text
basis: {max_shift,max_degree,residual_degree,nonzero_distinct_operator_columns}
source_lanes,target_lanes: {denominator:[rational strings],numerators:[four arrays]}
operators: four arrays of {source_lane,shift,degree,coefficient:rational string}
residuals: four rational coefficient arrays, ascending
boundary: {
 classification:'DATA; finite correction, not source-derived',
 lane_thresholds:[...],lane_cutoff:N,safe_local_cutoff:4*N,minimal_local_cutoff:L,
 values:four arrays each length N,
 minimality:'Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.'
}
identity: B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.
```

Full uses residual_degree0, residuals all zero and every cutoff zero. Tail uses
residual_degree4 by default. ID k/d/e values match basis. All numbers counting
indices, degrees and offsets are safe integers, not booleans or floats.
`interpretation` is a fixed mode-specific string chosen by the implementation;
it must explicitly distinguish all-index full equality from eventual source-only
equality requiring DATA at the boundary. Checker may validate its exact chosen string.

The checker must verify raw source/target bindings, two exact lane extraction
cross-products, all four rational residual identities, zero residual in full
mode, all printed cutoffs and every boundary value via raw P/Q recurrence.
Keep validation caps independent and bounded; reject malformed or forged data.

## Costs

Canonical serialization is UTF-8 JSON, recursively sorted object keys, compact
separators and no ASCII escaping. Fields source,target,operator,boundary,
other_payload,full_payload are nonnegative integers. For packet modes,
operator is JSON value bytes of operators; boundary sums the value bytes of
residuals and boundary. For causal, operator is value bytes of causal and
boundary=0. Source and target count their JSON values. other_payload is the
rest of the complete certificate, including the description_bytes field itself.
The five components sum to full_payload, the actual complete canonical bytes.
Use a bounded size fixed point for producer metadata and recompute it in checker.

Use exact ACCOUNTING text from SUT predecessor for both modes:
`Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.`
Encoding text: `UTF-8 compact JSON; sorted keys; complete certificate includes this cost field`.
For causal, boundary is absent and charged zero; explain that in proof documentation.

No new source coverage, literal formula total, global minimum, universal transfer,
Lean verification or historical novelty claim is made. Browser time/operation
failures are unavailable. Standalone certificate checking is separate from archive binding.
