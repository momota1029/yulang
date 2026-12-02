import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereGoal579

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open GeneralDeclarativeHead320 (Equation)

/-- Look only at the existing distinguished receiver position. Use its
actual variable, not a guessed slot from the earlier call syntax. -/
def argument (receiver ctor : Nat) (raw : List Equation) : Option Nat :=
  match raw with
  | [] => none
  | a :: _ =>
    if a.left = receiver then
      match a.right with
      | .nominal head [.variable slot] =>
        if head = ctor then some slot else none
      | _ => none
    else none

def matchesRole (p : TypedPrefix) (role : Nat) : Bool :=
  p.call.writtenRoles.any (fun r => key r.1 == role)

def receiptAt (p : TypedPrefix) (s : Stage) (slot : Nat) (w : WhereSeed) : Option Receipt := do
  let r ← s.registry[w.registryOrdinal]?
  if r.source = w.source ∧ matchesRole p r.declaration.role = true then
    some ⟨w,r.declaration.role,0,0,0,p.call.receiverSlot,slot,[p.call.owner,0]⟩
  else none

def atStages (p : TypedPrefix) (s : Stage) : Option (List Receipt) := do
  let slot ← argument p.call.receiverSlot p.call.listCtor p.equations
  pure (s.whereSeeds.filterMap (receiptAt p s slot))

def read (t : Tape) : Option (List Receipt) := do
  let p ← Lower576.lower t
  let s ← Lower578.lower t
  atStages p s

/-- The right-hand variable, not an arithmetic slot definition,
is read from the selected physical row. -/
theorem argument_from_physical_row {receiver ctor slot : Nat} {raw : List Equation}
    (h : raw[0]? = some ⟨receiver,.nominal ctor [.variable slot]⟩) :
    argument receiver ctor raw = some slot := by
  cases raw with
  | nil => contradiction
  | cons a tail =>
    have ha : a = ⟨receiver,.nominal ctor [.variable slot]⟩ := Option.some.inj h
    subst a
    simp [argument]

theorem no_search_after_a_wrong_first_row {receiver ctor : Nat} {a : Equation}
    (tail : List Equation) (h : a.left ≠ receiver) :
    argument receiver ctor (a :: tail) = none := by
  simp [argument,h]

/-- In the specified first position, the nominal constructor's actual
sole child must itself be a variable. Neither a compound child nor
any suffix equation can account for successful readback. -/
theorem argument_exact {receiver ctor slot : Nat} {raw : List Equation} :
    argument receiver ctor raw = some slot ↔
      raw[0]? = some ⟨receiver,.nominal ctor [.variable slot]⟩ := by
  refine ⟨?_, argument_from_physical_row⟩
  intro h
  cases raw with
  | nil => contradiction
  | cons a tail =>
    change some a = _
    simp only [argument] at h
    split at h
    · rename_i left
      split at h
      · rename_i name read hr
        split at h
        · rename_i right
          have readSlot := Option.some.inj h
          cases a
          simp_all
        · contradiction
      · contradiction
    · contradiction

/-- Even the nearest slot with the same written constructor can have
the wrong concrete child. Readback uses the new child, and does not
silently fall back to the old slot in a later row. -/
theorem replacing_the_variable_is_observable {receiver ctor old new : Nat}
    (ne : new ≠ old) (tail : List Equation) :
    let raw := ⟨receiver,.nominal ctor [.variable new]⟩ ::
      ⟨receiver,.nominal ctor [.variable old]⟩ :: tail
    argument receiver ctor raw = some new ∧ argument receiver ctor raw ≠ some old := by
  simp [argument,ne]

/-- A source receipt for the same implementation cannot change its
binder, where byte range, or lexical parent role. This statement is
about the independent relation, not a claim that read has supplied it
on every admitted source. -/
theorem original_functional_at_registry_ordinal {f : File} {q : Nat}
    {c : Call} {a b : Receipt} (scope : SyntaxScope f)
    (ha : Original f q c a) (hb : Original f q c b)
    (ord : a.parent.registryOrdinal = b.parent.registryOrdinal) : a = b := by
  have parents := Shell578.original_one_where_seed_per_registry_ordinal scope ha.1 hb.1 ord
  rcases ha with ⟨_,⟨ad,ar,aloc,arole,_,akey⟩,araw,ah,an,arecv,apoint,apath⟩
  rcases hb with ⟨_,⟨bd,br,bloc,brole,_,bkey⟩,braw,bh,bn,brecv,bpoint,bpath⟩
  rw [←parents] at bloc
  have same := (Prod.mk.inj (Option.some.inj (aloc.symm.trans bloc))).1
  subst bd
  have roles := Shell578.original_role_owner_unique scope ⟨c.method,arole⟩ ⟨c.method,brole⟩
  have parentRoles : a.parentRole = b.parentRole :=
    akey.trans ((congrArg key roles).trans bkey.symm)
  cases a
  cases b
  congr
  · exact araw.trans braw.symm
  · exact ah.trans bh.symm
  · exact an.trans bn.symm
  · exact arecv.trans brecv.symm
  · exact apoint.trans bpoint.symm
  · exact apath.trans bpath.symm

theorem receipt_rejects_a_misplaced_where_owner {p : TypedPrefix} {s : Stage}
    {r : RegistryReceipt} {w : WhereSeed} (slot : Nat)
    (pos : s.registry[w.registryOrdinal]? = some r) (no : r.source ≠ w.source) :
    receiptAt p s slot w = none := by
  simp [receiptAt,pos,no]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
