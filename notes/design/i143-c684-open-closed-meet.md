# C684: a mixed open/closed meet with an open-side extra label

For the meet of an open and a closed flat spine, mandatory labels are
the union, and exactly the original closed-side labels constrain the
optional channel. An open-only label remains mandatory, but its optional
observation is unconstrained: the other branch already permits all
optional observations there. A closed-only label keeps the closed
payload in both channels. Shared payloads use the actual intersection.

Prove the exact masked and all-depth comparisons, then try both orders on
the actual deferred source in which the open side has an extra label.
Do not apply this closed-result decision to a mixed union, whose
outside-label optional behavior is instead inherited from the open side.
