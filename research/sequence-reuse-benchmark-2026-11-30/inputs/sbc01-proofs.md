# SBC-01: exact soundness and accepted scope

Author: Komorebi P.

For fixed rational generating functions A=P/Q and B=R/S over Q with Q(0)S(0)
nonzero, an accepted causal certificate proves (N/D)A=B at all aligned local
indices by the exact identity NPS=DRQ and D(0) nonzero. Zero endpoints are
included. Original offsets are metadata and are never silently shifted.

An accepted packet certificate proves all four complete rational identities

    B_r(z) = sum c * theta^d S^k A_j(z) + E_r(z), r=0,1,2,3,

where A_j(n)=a(4n+j), theta=z*d/dz, and S removes the first coefficient before
division by z. Thus a printed term is c*n^d*a(4(n+k)+j), with n^0=1 including
n=0. The independently checked packet extraction retains every finite
transient. Its nonminimal norm denominators are synthesis denominators only;
they do not replace the predecessor's minimal membership signatures.

Full mode requires E_r=0 for every r and zero cutoffs. Tail mode explicitly
charges every E_r as finite DATA. Let N=max_r(1+deg E_r), interpreting a zero
residual threshold as zero. The source-only word holds for each lane n>=N;
4N is a safe interleaved local cutoff. The exact interleaved cutoff for the
printed word is max(4e+r+1) over nonzero coefficients [z^e]E_r. These minima
concern this residual, not every possible operator. Raw recurrence independently
checks all four lane boundary values below N.

The exact derivations, zero cases, forward-shift/theta order, rational elimination
and residual-degree-four bound are in PROOFS_CORE.md (SBC01-C01 through C05).
The separate acceptance implications and Python adapter are in
PROOFS_CHECKER.md. Input degree16 makes degree4 sufficient for the polynomial
part within this particular basis; x^16 shows sharpness. This is not a claim
that every pair has an operator in the capped basis or within resource limits.

Construction uses shifts and polynomial weights 0..3, at most64 distinct
nonzero operator columns, inputdegree16, inputdigits64, coefficientbits4096,
intermediate polynomialdegree128, three million operations and an eight-second
producer deadline. The checker has its own bounded execution. A worker watchdog
and cancellation add UI containment. Temporary integer products may be roughly
twice the normalized coefficient bit cap. These are engineering bounds, not
mathematical nonmembership certificates.

The certificate's recursively sorted compact UTF-8 JSON accounting partitions
source, target, operator, boundary DATA and other payload. These five disjoint
components sum to the full payload, including the cost metadata. The total is
not added to its own parts. This is a reproducible size convention, not evidence
of compression or minimal description length.

EXACT: the preceding fixed-presentation implications and individually accepted
polynomial identities. COMPUTATIONAL: the recorded 24-request archive pilot,
62 identity events,52 raw boundary events and rejected mutations, plus synthetic
edge tests. CONDITIONAL: the interpretation of archived rational models as
source sequences. No source-semantic grade, coverage, novelty, universal
solution-space statement or formal-kernel grade is upgraded.
