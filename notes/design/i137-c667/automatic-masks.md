# Automatic zero-or-one mask for a terminal source line

The intentionally small accepted envelope is either no ASCII quote on the validated terminal line, or its first conservatively recognized complete normal literal with no later ASCII quote. Failure to recognize the first string, a second quote outside its mask, unusable terminal UTF-8/prefix, and scope ambiguity are not treated as an unmasked clean input. The checked result is characterized independently, and it cannot supply more than one mask.

The original quoted input produces exactly one mask. Extra-space and reserved-argument give the empty mask, while the prior-open-block negative fails the earlier state guard. This is explicitly only quote-mask exhaustion for this narrow lexical fragment; it is not an assertion that a line has no other opaque syntax or that any apparent method is parsed. Four additional strict declarations and eight controls, including the fixed raw files.
