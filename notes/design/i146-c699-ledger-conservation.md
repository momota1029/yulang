# C699: compiler ledger conservation

The eager validation guard uses lengths of the outward ledgers. It may
only be interpreted as "unchanged" if actual successful structural
execution preserves the prior outward entries in order and only adds
new entries. Prove this, not just an arithmetic count. Each local
obligation has an active formal owner, all active IDs lie below the
allocator, and a successful close removes only obligations of its fresh
formal; changing the closing policy does not change these facts.

Use a structural induction on the evaluator/reifier step index for the
execution invariant, not a fuel hypothesis in a source completeness or
principal type proposition. A separate source-level coverage proof would
have to show why enough reduction steps are available. No new frozen
exterior claim is licensed by this invariant.
