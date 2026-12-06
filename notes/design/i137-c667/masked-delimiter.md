# Raw delimiter candidates after a locally complete literal mask

For any nonempty byte needle, enumeration exactly tests original-byte matching and the end bound. Filtering by a supplied half-open interval leaves precisely the raw candidates disjoint from it; a crossing candidate is not certified outside, and fully inside candidates cannot pass. The mask created by the selected-opener model requires a locally completed string result. A malformed escape or a handoff into nonempty interpolation does not provide one.

On the exact C662 quoted-punctuation source there are precisely two raw ASCII right-parenthesis/dot candidates, at 1178 and 1187. The completed local literal at [1173,1186) removes the inner counterfeit, leaving 1187. This is only a byte-candidate result under an already chosen opening position, not successful parsing of that remaining candidate, selection of a larger receiver/field owner, or a Rust run. Eight strict declarations and eight controls.
