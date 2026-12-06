# Conservatively intersect raw punctuation masks

Given a finite list of supplied complete lexical masks, a nonempty raw needle candidate is retained exactly when its original-byte range is disjoint from every mask. Reordering or repeating masks has no effect, and adding/enlarging masks cannot introduce candidates. Two touching masks do not license a needle borrowing raw bytes across them: an interior crossing is not contained wholly in either, and is not outside.

This is interval calculus for supplied lexical extents, not an authenticator of those extents or a parser decision. Eight additional strict declarations and eight model controls.
