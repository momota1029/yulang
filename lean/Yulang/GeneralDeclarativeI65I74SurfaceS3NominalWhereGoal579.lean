import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578

/-! Fixed S3b entry: physical readback of a bare nominal where argument.
This is not a decision on applicability, a nominal interpretation for
C456, or the original dynamic source stage for C561. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579

/-- The original where terminal and the physical path of the value
before any solve or election. This request is provisional. -/
structure Receipt where
  parent : WhereSeed
  parentRole : Nat
  receiverOrdinal : Nat
  headArgument : Nat
  nominalArgument : Nat
  receiverSlot : Nat
  pointSlot : Nat
  childPath : List Nat
  deriving DecidableEq, Repr

/-- Independent original-source specification. The single list
argument and literal where child index are fixed by the chosen
surface grammar, not by the order of any filtered candidate roster. -/
def Original (f : File) (q : Nat) (c : Call) (x : Receipt) : Prop :=
  OriginalWhereSeed f x.parent ∧
  (∃ d role, LookupImpl f x.parent.registryOrdinal x.parent.source d ∧
    RoleAt f role d.roleName c.method ∧ d.method = c.method ∧ x.parentRole = key role) ∧
  x.receiverOrdinal = 0 ∧ x.headArgument = 0 ∧ x.nominalArgument = 0 ∧
  x.receiverSlot = receiverType q ∧ x.pointSlot = itemType q ∧ x.childPath = [q,0]

/-- A frame-free observation; it neither asks for a checked candidate
nor states that the obtained child is present in an elected trace. -/
def SurfaceNominalWhereGoal579 : Prop :=
  ∃ read : Tape → Option (List Receipt),
    ∀ (f : File) (q : Nat) (c : Call), SyntaxScope f → CallAt f q c →
      ∃ t xs, Emit574.emit f q = some t ∧ ExactTape f q c t ∧ read t = some xs ∧
        ∀ x, x ∈ xs ↔ Original f q c x

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
