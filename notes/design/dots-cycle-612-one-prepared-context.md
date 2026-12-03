# C612: one prepared byte entry, same actual K2 observation

C611 still ran the original checkRoot from bytes, so the call to
readCoverBit could reopen the original demand/root inside readField,
and a stop could reopen both again for the exact payload. C612 keeps the
physically observed demand/root and field of the same prepared original.
Their projections are the old functions when the context is the
actual computed roster.

RootObservation retains two nested optional reads, not an Option of
a pair that forgets a good root when its field fails. Outer none is
read failure; some none is a successful read of no demand or no field
step. No demand, a reached named root with no step, a reached root whose
field read failed, and a reached genuine field are different cases.
The finite-cover function and edge bit are unchanged; a recursive stop
returns the same demand, root and field rather than just an equal Boolean.

After the only public readPreparedEntry, the checker runs on that
context and the call index. It does not reopen the source preparation.
It may still inspect the prepared table or committed output context.
Exact 0/1/2 writes, partial mismatch refusal, both C610 certification
meanings and the C611 single-root where route stay equivalent.
No outside caller-supplied Prepared, Packet, field or verdict is certified.

This is an opt-in Lean demonstrator, not a Rust compiler deployment, new
parser result, enlarged K2 rule, or change to a frozen theorem. Local
timings, if recorded, are timings of the replay set.

Independent I-116 enumeration check: DirectRoleSite looks up the role
at its written index and requires a matching written list impl, with
method and role name but no output. Its membership is exactly the
reference enumeration's membership, and these role indices are the
indices represented by at least one real S5 typed roster seat.
This is a set-of-sites correspondence: it does not identify list
order or seat multiplicity, so it cannot hide same-role ambiguity.
