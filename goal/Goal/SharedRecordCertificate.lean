import Goal.SharedDemandCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedRecordCertificate

open SharedGroundModel SharedCertificate

/-- Both domains are interpreted without casts by the frozen arrow rule.
Recognize a universal argument or a shared equal domain without expansion. -/
def domainCheck {n : Nat} (t : Table n) (actual wanted : Ty (Fin n) .demand) : Bool :=
  decide (SharedAlias.root t actual = .any) ||
    decide (SharedAlias.root t actual = SharedAlias.root t wanted)

theorem domain_sound {n : Nat} (t : Table n) (actual wanted : Ty (Fin n) .demand)
    (checked : domainCheck t actual wanted = true) :
    ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k (actual.subst (expand t)) →
      q.holdsAt CastTable.empty k (wanted.subst (expand t)) := by
  rcases Bool.or_eq_true_iff.mp checked with universal | same
  · have any := congrArg (fun d : Ty (Fin n) .demand => d.subst (expand t))
      (of_decide_eq_true universal)
    rw [SharedAlias.root_expands] at any
    rw [any]
    intro k q seen
    cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction
  · have eq := congrArg (fun d : Ty (Fin n) .demand => d.subst (expand t))
      (of_decide_eq_true same)
    rw [SharedAlias.root_expands,SharedAlias.root_expands] at eq
    rw [eq]
    exact fun _ _ obs => obs

def compare {n : Nat} (t : Table n) : Nat → Ty (Fin n) .producer → Ty (Fin n) .producer → Bool
  | 0,_,_ => false
  | fuel+1,source,target =>
    let left := readRoot t source
    let right := readRoot t target
    if left=right then true
    else
      match left,right with
      | .never,_ => true
      | _,.any => true
      | .arrow input output,.arrow wanted result =>
        domainCheck t input wanted && compare t fuel output result
      | .record here,.record there =>
        (fieldLabels there).all fun label =>
          match readField there label with
          | none => true
          | some ask =>
            match readField here label with
            | none => false
            | some offer => compare t fuel offer ask
      | _,_ => false

theorem compare_sound {n : Nat} (t : Table n) (fuel : Nat)
    (source target : Ty (Fin n) .producer) (yes : compare t fuel source target = true) :
    Subtype (source.subst (expand t)) (target.subst (expand t)) := by
  induction fuel generalizing source target with
  | zero => contradiction
  | succ fuel ih =>
    rw [← readRoot_expands t source,← readRoot_expands t target]
    unfold compare at yes
    dsimp only at yes
    split at yes
    · rename_i eq
      rw [eq]
      exact Order.subtype_refl _
    · split at yes
      · rename_i left eq
        rw [eq]
        exact Order.never_is_bottom _
      · rename_i eq _
        rw [eq]
        intro casts need accepted k q seen
        have held := accepted k q seen
        cases k <;> cases q <;> simp_all [Ty.subst,Probe.holdsAt,Probe.step]
        all_goals exact CastExtension.triv _ _ _
      · rename_i input output wanted result sameL sameR
        rw [sameL,sameR]
        obtain ⟨safe,below⟩ := Bool.and_eq_true_iff.mp yes
        have inc := domain_sound t input wanted safe
        exact Order.subtype_trans (FunctionOrder.arrow_domain _ inc)
          (FunctionOrder.arrow_result (ih output result below) _)
      · rename_i left right sameL sameR
        rw [sameL,sameR]
        apply RecordOrder.covariant
        intro l field seen
        rw [read_walks_with_subst] at seen
        cases raw : readField right l with
        | none => simp [raw] at seen
        | some need =>
          simp [raw] at seen
          subst field
          have correct := List.all_eq_true.mp yes l (read_label right l need raw)
          cases picked : readField left l with
          | none => simp [raw,picked] at correct
          | some got =>
            exact ⟨got.subst (expand t),by simp [read_walks_with_subst,picked],
              ih got need (by simpa [raw,picked] using correct)⟩
      · contradiction

def checkBound {n : Nat} (t : Table n) (fuel : Nat) : Bound (Fin n) → Bool
  | .subtype p q => compare t fuel p q
  | .accepts p d => SharedDemandCertificate.accepts t p d

def coherentSlot {n : Nat} (t : Table n) (i : Fin n) : Bool :=
  decide (definition t .demand i = .never) ||
    decide (definition t .producer i = .any)

theorem coherent_slot_sound {n : Nat} (t : Table n) (i : Fin n)
    (yes : coherentSlot t i = true) :
    ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (expand t .producer i) → q.holdsAt c k (expand t .demand i) := by
  rcases Bool.or_eq_true_iff.mp yes with bottom | onlyTrivial
  · have code : definition t .demand i = .never := of_decide_eq_true bottom
    have eq := definition_expands t .demand i
    rw [code] at eq
    rw [← eq]
    exact fun c k q _ => FunctionOrder.neverProbe c k q
  · have code : definition t .producer i = .any := of_decide_eq_true onlyTrivial
    have eq := definition_expands t .producer i
    rw [code] at eq
    rw [← eq]
    intro c k q held
    cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction

def certifyWidth (s : Scheme) (table : Table s.parameters) (fuel : Nat) : Bool :=
  (List.finRange s.parameters).all (coherentSlot table) &&
    s.bounds.all (checkBound table fuel)

theorem width_certificate_sound (s : Scheme) (table : Table s.parameters) (fuel : Nat)
    (verified : certifyWidth s table fuel = true) : TypeRelabel.Model s (expand table) := by
  obtain ⟨compatible,bounds⟩ := Bool.and_eq_true_iff.mp verified
  refine ⟨?_,?_⟩
  · intro i
    exact coherent_slot_sound table i (List.all_eq_true.mp compatible i (by simp))
  · intro b member
    have picked := List.all_eq_true.mp bounds b member
    cases b with
    | subtype p q => exact compare_sound table fuel p q picked
    | accepts p d => exact (SharedDemandCertificate.accepts_iff table p d).mp picked

def widthExample (n : Nat) : Scheme :=
  let last : Fin (n+2) := Fin.last (n+1)
  let prior : Fin (n+2) := (Fin.last n).castSucc
  ⟨n+2,.subtype (.param last) (.record (.cons 0 (.param prior) .nil)) ::
    DuplicationBudget.binaryBounds (n+1),.param last⟩

#guard !certify (widthExample 2) (towerTable 3)
#guard certifyWidth (widthExample 2) (towerTable 3) 2
#guard certifyWidth (widthExample 71) (towerTable 72) 2

#print axioms compare_sound
#print axioms width_certificate_sound
end Yulang.Goal.SharedRecordCertificate
