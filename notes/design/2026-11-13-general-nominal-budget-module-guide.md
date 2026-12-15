# General nominal generation-budget modules

Status: navigation for Item 4j's partial result, 2026-11-13.
No unconditional generation budget or termination proof is provided.

| Module | Purpose |
|---|---|
| [GeneralNominalBudgetObservation](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralNominalBudgetObservation.lean) | Support depth is preserved through the existing certified observation closure |
| [GeneralNominalBudgetDepthObstruction](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralNominalBudgetDepthObstruction.lean) | Actual producer grounding loss, pool bound 0→1, and unbounded model heights at one two-slot initial source |
| [GeneralNominalBudgetMergeRetention](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralNominalBudgetMergeRetention.lean) | Actual equal-input alias merge retains distinct lossless occurrence identities |
| [GeneralNominalBudgetContainer](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralNominalBudgetContainer.lean) | Full Container installation and discharge after P |
| [GeneralNominalBudgetPrefix](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralNominalBudgetPrefix.lean) | Actual P→Container→Wrap prefix, full-ledger downstream block, and fixed-journal observation corollaries |

Read the [design and ledger](2026-11-13-general-nominal-budget.md) for exact
quantifiers, proof limits, V5 count, and check commands. All public theorem
audit entries are in [the new audit part](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/GeneralNominalBudget.lean).
Existing Step, Stable, Committed, and evidence interfaces are unchanged.
