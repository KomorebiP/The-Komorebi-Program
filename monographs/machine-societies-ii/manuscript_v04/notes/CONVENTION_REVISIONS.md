# Contract clarification before evidence freeze

The initial contract (9cf245d6be408efec6d2ad4b171829189803a51281ee13e860a6fe6f5abe58f6) declared integer compensation in the common
model while also permitting real royalty rates. This did not type the intended
continuous royalty extension consistently. The royalty branch now explicitly
uses divisible compensation, with exact rational values in finite checks.
The fixed-bounty branch retains integer B and integer p. No result is claimed
for an unmodified integer-payment model at noninteger royalty rates.

This clarification precedes the frozen computation contract and manuscript
integration. All route owners were notified.

## Explicit comparison variants

Starting from clarified contract a447a4e16bca6434c91bc6bf918483f68a9d0ea52e7e67542e01234b3302ed29, the contract now states that the base
royalty applies to every service after installation. A retained-old-method
variant tests the effect of preserving the previous policy. A capped use rule
was added to match total delivered compensation and final liability state with
the fixed bounty. A remaining cap is distinguished from matured debt.

Within-copy allocations are explicitly divisible while aggregate bounty and
aggregate payout actions retain their integer convention. No rounding-based
claim amplification is assumed. These additions precede evidence freeze.
