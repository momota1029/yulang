# Node-only root order versus the physical child index

The existing C662 observer enumerates direct root nodes before filtering candidate bindings; the pinned structural recovery walk reads raw children with tokens, then separately increments a node-only counter in the root branch. This packet gives the exact relation on the two enumerations of a supplied same-root catalogue: the rank of a node equals the count of earlier nodes, not of earlier raw elements; tokens map to no node rank; raw index and node rank projections are inverse on their domain.

A catalogue strictly below the u32 modulus is sufficient for both the modeled root-ordinal reservation and exact conversion of the selected raw index. The structural walk's independent record counter and branch-specific association of a recovery to a direct root are not covered. Equal ordinals across different immutable roots do not identify the same node. No tree, actual parser selection, or same-parse recovery projection is reconstructed here.

Nine strict declarations and eight local controls. Replay additionally verifies the exact existing C662 observer source blob and the pinned diagnostic source; neither is compiled as Rust.
