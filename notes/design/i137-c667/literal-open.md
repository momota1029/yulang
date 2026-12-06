# Model the native byte slice of a selected quote opener on an authored control

For any supplied candidate literal suffix at a valid source boundary, the local classifier consumes only actual ASCII opener bytes and either yields the modeled string packet or rejects the candidate. The selected opener was not inferred from a larger parser state. Any returned packet gives exact native UTF-8 slices and cannot terminate from budget exhaustion.

On the exact C662 quoted-punctuation control, starting at the independently inspected byte 1173 local recognition owns [1173,1186), the UTF-8 text beginning and ending with quotes. The false receiver-like punctuation at [1178,1180) lies inside it, and the real later spelled candidate starts at 1187. These are byte/lexical-model claims, not an assertion that either marker was seen in a newly executed Rust CST. Nonempty interpolation stays an explicit handoff. Six strict declarations and eight comparisons.
