import Fresh.EffectSubtract

/-! One type-argument slot with two observations. The payload side is
    a union of producers. A value sent back to an unknown continuation
    must satisfy every consumer. No equation identifies the producers. -/
namespace Fresh.Effect
open Interval
open Named (Term Value eval)

structure Parameter where
  lower : List Term
  upper : List Term
  deriving Repr, DecidableEq

namespace Parameter

def merge (x y : Parameter) : Parameter := ⟨x.lower ++ y.lower,x.upper ++ y.upper⟩

def Receives (a : Parameter) (v : Center.Declarations) (ρ : Substitution) (x : Value) :=
  ∃ t ∈ a.lower, Center.Le v x (eval ρ t)

def Resumes (a : Parameter) (v : Center.Declarations) (ρ : Substitution) (x : Value) :=
  ∀ t ∈ a.upper, Center.Le v x (eval ρ t)

theorem receive_union (a b : Parameter) (v ρ x) :
    (a.merge b).Receives v ρ x ↔ a.Receives v ρ x ∨ b.Receives v ρ x := by
  simp only [merge,Receives,List.mem_append,or_and_right,exists_or]

theorem resume_intersection (a b : Parameter) (v ρ x) :
    (a.merge b).Resumes v ρ x ↔ a.Resumes v ρ x ∧ b.Resumes v ρ x := by
  simp only [merge,Resumes,List.forall_mem_append]

theorem receive_upper (a : Parameter) (v ρ y) :
    (∀ x, a.Receives v ρ x → Center.Le v x y) ↔
      ∀ t ∈ a.lower, Center.Le v (eval ρ t) y := by
  constructor
  · exact fun h t m => h _ ⟨t,m,Center.refl _ _⟩
  · rintro h x ⟨t,m,l⟩; exact Center.trans l (h t m)

/-- Forwarding an arbitrary received value to any continuation is a
    separate demand. Merely constructing the row never requires this. -/
def Forward (a : Parameter) (v : Center.Declarations) (ρ : Substitution) :=
  ∀ x, a.Receives v ρ x → a.Resumes v ρ x

def forwarding (a : Parameter) : Center.System :=
  a.upper.flatMap fun t => a.lower.map fun u => .le u t

theorem forward_exact (a : Parameter) (v ρ) :
    Center.Satisfies v a.forwarding ρ ↔ a.Forward v ρ := by
  simp only [Center.Satisfies,forwarding,List.forall_mem_flatMap,List.forall_mem_map,Center.Meaning]
  constructor
  · exact fun h x m t mt => (receive_upper a v ρ _).mpr (h t mt) x m
  · exact fun h t mt => (receive_upper a v ρ _).mp (fun x m => h x m t mt)

end Parameter

/-- Direction of one family parameter in one operation's signature.
    Operation-local parameters never index the family. -/
structure Role where
  payload : Bool
  response : Bool

abbrev Signature := Key → Nat → Role

def ArmInput.parameter (a : ArmInput) (sig : Signature) (i : Nat) : Parameter :=
  let ts := a.instances.filterMap (fun xs => xs[i]?)
  let mode := sig a.key i
  ⟨if mode.payload then ts else [],if mode.response then ts else []⟩

namespace Groups
variable {n : Nat}

/-- The parameter is shared by the act. A handler can project just the
    operations it handles. Each projection keeps the same signed position. -/
def parameter (x : Groups n) (sig : Signature) (p i : Nat)
    (weight : Fin n → Int) (handles : Nat → Bool) : Parameter :=
  let selected := (x.slot p).filter fun u =>
    handles u.op && decide (∀ j, u.weight j = weight j)
  let side := fun (dir : Role → Bool) => selected.filterMap fun u =>
    if dir (sig ⟨p,u.op⟩ i) then u.args[i]? else none
  ⟨side Role.payload,side Role.response⟩

theorem parameter_merge (x y : Groups n) (sig p i weight handles) :
    (x.merge y).parameter sig p i weight handles =
      (x.parameter sig p i weight handles).merge (y.parameter sig p i weight handles) := by
  simp only [parameter,merge,Parameter.merge,List.filter_append,List.filterMap_append]

def atArm (x : Groups n) (sig : Signature) (k : Key) (i : Nat) (z : Place n) :=
  x.parameter sig k.parent i (z k.parent) (· == k.op)

theorem arm_exact (x : Groups n) (sig k i z) (t : Term) :
    let a := x.atArm sig k i z
    (t ∈ a.lower ↔ (sig k i).payload = true ∧
      ∃ u ∈ x.slot k.parent, u.mark k.parent = origin z.zone k ∧ u.args[i]? = some t) ∧
    (t ∈ a.upper ↔ (sig k i).response = true ∧
      ∃ u ∈ x.slot k.parent, u.mark k.parent = origin z.zone k ∧ u.args[i]? = some t) := by
  have side (dir : Role → Bool) :
      let selected := (x.slot k.parent).filter fun u =>
        u.op == k.op && decide (∀ j, u.weight j = z k.parent j)
      (t ∈ selected.filterMap (fun u =>
        if dir (sig ⟨k.parent,u.op⟩ i) then u.args[i]? else none)) ↔
      dir (sig k i) = true ∧
        ∃ u ∈ x.slot k.parent, u.mark k.parent = origin z.zone k ∧ u.args[i]? = some t := by
    cases k with
    | mk p op =>
      simp only [List.mem_filterMap,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
        decide_eq_true_eq,Occurrence.mark,origin,Place.zone,Mark.mk.injEq,Key.mk.injEq,
        true_and]
      constructor
      · rintro ⟨u,⟨m,e,w⟩,h⟩
        subst op
        split at h
        · exact ⟨by assumption,u,m,⟨rfl,funext w⟩,h⟩
        · contradiction
      · rintro ⟨d,u,m,⟨e,w⟩,h⟩
        exact ⟨u,⟨m,e,congrFun w⟩,by rw [e,ite_eq_left d]; exact h⟩
  exact ⟨side Role.payload,side Role.response⟩

theorem captured_parameter (x : Groups n) (sig k i z) (t : Term) :
    let a := (x.capture z k).parameter sig i
    let b := x.atArm sig k i z
    (t ∈ a.lower ↔ t ∈ b.lower) ∧ (t ∈ a.upper ↔ t ∈ b.upper) := by
  have e := x.arm_exact sig k i z t
  have eq : t ∈ (x.capture z k).instances.filterMap (fun xs => xs[i]?) ↔
      ∃ u ∈ x.slot k.parent, u.mark k.parent = origin z.zone k ∧ u.args[i]? = some t := by
    simp [capture,and_assoc]
  change (_ ↔ _ ∈ (x.atArm sig k i z).lower) ∧ (_ ↔ _ ∈ (x.atArm sig k i z).upper)
  have key : (x.capture z k).key = k := rfl
  rw [e.1,e.2]
  simp only [ArmInput.parameter,key]
  cases (sig k i).payload <;> cases (sig k i).response <;> simp [eq]

end Groups
end Fresh.Effect
