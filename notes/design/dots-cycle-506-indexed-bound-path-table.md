# Reconstructing closed bounds as original structural wire receipts

For a future finite search over structural ordinary proof wires, old bound
reachability must return an actual path, not just a Boolean. Seed a labelled
graph with the physical indices of old intervals or variable inequalities,
and use old Floyd-Warshall pivots to compose those exact path certificates.
Retain the existing Bool projection and reflexive escape path for every name,
including a name outside the finite table. The intended first result is
complete indexed path reconstruction, not finite enumeration of all
structural expression wires.
