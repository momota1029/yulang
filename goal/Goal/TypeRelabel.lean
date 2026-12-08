import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.TypeRelabel

/-- Labels and nominal family numbers are separate namespaces. -/
structure Perm where
  forward : Nat → Nat
  backward : Nat → Nat
  left : ∀ i, backward (forward i) = i
  right : ∀ i, forward (backward i) = i

def Perm.inverse (r : Perm) : Perm :=
  ⟨r.backward,r.forward,r.right,r.left⟩

theorem Perm.forward_eq (r : Perm) {i j : Nat} :
    r.forward i = r.forward j ↔ i = j := by
  constructor
  · intro equal
    have back := congrArg r.backward equal
    rwa [r.left,r.left] at back
  · intro equal; rw [equal]

structure Relabel where
  label : Perm
  family : Perm

def Relabel.inverse (r : Relabel) : Relabel :=
  ⟨r.label.inverse,r.family.inverse⟩

@[simp] theorem Relabel.inv_label (r : Relabel) (i : Nat) :
    r.inverse.label.forward (r.label.forward i) = i := r.label.left i

@[simp] theorem Relabel.inv_family (r : Relabel) (i : Nat) :
    r.inverse.family.forward (r.family.forward i) = i := r.family.left i

def Relabel.head (r : Relabel) : Head → Head
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal f => .nominal (r.family.forward f)

def Relabel.pull (r : Relabel) (casts : CastTable) : CastTable :=
  fun left right => casts (r.head left) (r.head right)

theorem Relabel.head_left (r : Relabel) (h : Head) :
    r.inverse.head (r.head h) = h := by
  cases h <;> simp [Relabel.head,Relabel.inverse,Perm.inverse,Perm.left]

theorem Relabel.head_right (r : Relabel) (h : Head) :
    r.head (r.inverse.head h) = h := r.inverse.head_left h

theorem Relabel.pull_surjective (r : Relabel) (casts : CastTable) :
    r.pull (r.inverse.pull casts) = casts := by
  funext l t
  simp [Relabel.pull,Relabel.head_left]

mutual
  def relabelTy {α : Type} (r : Relabel) : {p : Polarity} → Ty α p → Ty α p
    | _,.param i => .param i
    | _,.int => .int
    | _,.bool => .bool
    | _,.unit => .unit
    | _,.never => .never
    | _,.any => .any
    | _,.arrow a b => .arrow (relabelTy r a) (relabelTy r b)
    | _,.union a b => .union (relabelTy r a) (relabelTy r b)
    | _,.inter a b => .inter (relabelTy r a) (relabelTy r b)
    | _,.record f => .record (relabelRow r f)
    | _,.nominal f => .nominal (r.family.forward f)
  termination_by structural _ t => t

  def relabelRow {α : Type} (r : Relabel) : {p : Polarity} → RecordTy α p → RecordTy α p
    | _,.nil => .nil
    | _,.cons l t fs => .cons (r.label.forward l) (relabelTy r t) (relabelRow r fs)
  termination_by structural _ f => f
end

def relabelProbe (r : Relabel) : Probe → Probe
  | .trivial => .trivial
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .records => .records
  | .field label q => .field (r.label.forward label) (relabelProbe r q)
  | .nominal f => .nominal (r.family.forward f)
  | .call a q => .call (relabelTy r a) (relabelProbe r q)
termination_by structural q => q

theorem ty_left {α : Type} {p : Polarity} (r : Relabel) (t : Ty α p) :
    relabelTy r.inverse (relabelTy r t) = t := by
  apply Ty.rec
    (motive_1 := fun _ t => relabelTy r.inverse (relabelTy r t) = t)
    (motive_2 := fun _ f => relabelRow r.inverse (relabelRow r f) = f) (t := t)
  all_goals intros
  all_goals simp [relabelTy,relabelRow, *]

theorem probe_left (r : Relabel) (q : Probe) :
    relabelProbe r.inverse (relabelProbe r q) = q := by
  induction q <;> simp [relabelProbe,ty_left, *]

theorem ty_surjective {α : Type} {p : Polarity} (r : Relabel) (t : Ty α p) :
    ∃ before, relabelTy r before = t := ⟨relabelTy r.inverse t,ty_left r.inverse t⟩

theorem probe_surjective (r : Relabel) (q : Probe) :
    ∃ before, relabelProbe r before = q := ⟨relabelProbe r.inverse q,probe_left r.inverse q⟩

private theorem step_iff (r : Relabel) (casts : CastTable)
    (F G : {p : Polarity} → MonoTy → Ty Empty p → Prop)
    (fit : ∀ {p : Polarity} (a : MonoTy) (d : Ty Empty p), F (relabelTy r a) (relabelTy r d) ↔ G a d)
    {p : Polarity} (t : Ty Empty p) (q : Probe) :
    Probe.step casts F (relabelTy r t) (relabelProbe r q) ↔ Probe.step (r.pull casts) G t q := by
  revert q
  apply Ty.rec
    (motive_1 := fun _ ty => ∀ q,
      Probe.step casts F (relabelTy r ty) (relabelProbe r q) ↔ Probe.step (r.pull casts) G ty q)
    (motive_2 := fun _ fields => ∀ label q,
      Probe.step casts F (.record (relabelRow r fields)) (.field (r.label.forward label) (relabelProbe r q)) ↔
      Probe.step (r.pull casts) G (.record fields) (.field label q)) (t := t)
  case param => intro _ name; exact nomatch name
  case int | bool | unit | never | any =>
    intro p q
    cases q <;> simp [Probe.step,relabelTy,relabelProbe,Relabel.pull,Relabel.head]
  case nominal =>
    intro p family q
    cases q <;> simp [Probe.step,relabelTy,relabelProbe,Relabel.pull,Relabel.head,r.family.forward_eq]
  case arrow =>
    intro p d t _ ih q
    cases q <;> simp [Probe.step,relabelTy,relabelProbe,fit,ih]
  case union =>
    intro u v h k q
    have both := and_congr (h q) (k q)
    cases q <;> first | rfl | exact both
  case inter =>
    intro u v h k q
    have either := or_congr (h q) (k q)
    cases q <;> first | rfl | exact either
  case record =>
    intro p fields eq q
    cases q <;> first | rfl | exact eq _ _
  case nil => intro _ _ _; rfl
  case cons =>
    intro p key value rest val tail label q
    change
      (if r.label.forward key = r.label.forward label then
         Probe.step casts F (relabelTy r value) (relabelProbe r q)
       else
         Probe.step casts F (.record (relabelRow r rest))
           (.field (r.label.forward label) (relabelProbe r q))) ↔
      (if key=label then Probe.step (r.pull casts) G value q else
        Probe.step (r.pull casts) G (.record rest) (.field label q))
    simp only [r.label.forward_eq]
    split
    · exact val q
    · exact tail label q

/-- Every observation is invariant under simultaneous renaming of field
labels, nominal families, probe arguments and both endpoints of casts. -/
theorem holds_iff (r : Relabel) (casts : CastTable) (depth : Nat)
    {p : Polarity} (t : Ty Empty p) (q : Probe) :
    (relabelProbe r q).holdsAt casts depth (relabelTy r t) ↔ q.holdsAt (r.pull casts) depth t := by
  induction depth generalizing p t q casts with
  | zero => exact step_iff r casts (fun {_} _ _ => True) (fun {_} _ _ => True) (fun {_} _ _ => Iff.rfl) t q
  | succ depth ih =>
    apply step_iff r casts _ _ _ t q
    intro polarity a d
    constructor
    · intro known test needed
      exact (ih casts a test).mp (known (relabelProbe r test)
        ((ih CastTable.empty d test).mpr needed))
    · intro known test needed
      obtain ⟨raw,rfl⟩ := probe_surjective r test
      exact (ih casts a raw).mpr (known raw ((ih CastTable.empty d raw).mp needed))

theorem accepts_iff (r : Relabel) (casts : CastTable) (t : MonoTy) (d : Demand) :
    Accepts casts (relabelTy r t) (relabelTy r d) ↔ Accepts (r.pull casts) t d := by
  constructor
  · intro known k q needed
    exact (holds_iff r casts k t q).mp (known k (relabelProbe r q)
      ((holds_iff r CastTable.empty k d q).mpr needed))
  · intro known k q needed
    obtain ⟨before,rfl⟩ := probe_surjective r q
    exact (holds_iff r casts k t before).mpr (known k before
      ((holds_iff r CastTable.empty k d before).mp needed))

theorem subtype_iff (r : Relabel) (l t : MonoTy) :
    Subtype (relabelTy r l) (relabelTy r t) ↔ Subtype l t := by
  constructor
  · intro known c d fits
    rw [← r.pull_surjective c] at fits ⊢
    exact (accepts_iff r _ l d).mp
      (known _ (relabelTy r d) ((accepts_iff r _ t d).mpr fits))
  · intro known c d fits
    obtain ⟨before,rfl⟩ := ty_surjective r d
    exact (accepts_iff r c l before).mpr (known _ _ ((accepts_iff r c t before).mp fits))

theorem coherence_iff (r : Relabel) (input : Demand) (output : MonoTy) :
    (∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (relabelTy r output) → q.holdsAt c k (relabelTy r input)) ↔
    (∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k output → q.holdsAt c k input) := by
  constructor
  · intro known casts depth q source
    rw [← r.pull_surjective casts] at source ⊢
    exact (holds_iff r _ depth input q).mp
      (known _ depth (relabelProbe r q) ((holds_iff r _ depth output q).mpr source))
  · intro known casts depth q source
    obtain ⟨before,rfl⟩ := probe_surjective r q
    exact (holds_iff r casts depth input before).mpr
      (known _ depth _ ((holds_iff r casts depth output before).mp source))

end Yulang.Goal.TypeRelabel
