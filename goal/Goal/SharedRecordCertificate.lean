import Goal.SharedCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedRecordCertificate

open SharedGroundModel SharedCertificate

def readField {α : Type} {p : Polarity} :
    RecordTy α p → Nat → Option (Ty α p)
  | .nil,_ => none
  | .cons label value tail,requested =>
    if label=requested then some value else readField tail requested

def fieldLabels {α : Type} {p : Polarity} : RecordTy α p → List Nat
  | .nil => []
  | .cons label _ rest => label::fieldLabels rest

theorem read_walks_with_subst {α : Type} {p : Polarity} (fs : RecordTy α p)
    (a : (q : Polarity) → α → Ty Empty q) (label : Nat) :
    CastExtension.fieldAt (fs.subst a) label = (readField fs label).map (Ty.subst a) := by
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs =>
      CastExtension.fieldAt (fs.subst a) label = (readField fs label).map (Ty.subst a)) (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro p; rfl
  case cons =>
    intro p key ty rest _ ih
    by_cases eq : key=label <;> simp [RecordTy.subst,readField,CastExtension.fieldAt,eq,ih]

theorem read_label {α : Type} {p : Polarity} (fs : RecordTy α p) (label : Nat)
    (value : Ty α p) (known : readField fs label = some value) : label ∈ fieldLabels fs := by
  revert value
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => ∀ value, readField fs label = some value → label ∈ fieldLabels fs) (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro p v bad; simp [readField] at bad
  case cons =>
    intro p key value rest _ ih target ready
    by_cases here : key=label
    · subst key
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih target (by simpa [readField,here] using ready))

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
  | .accepts _ _ => false

def certifyWidth (s : Scheme) (table : Table s.parameters) (fuel : Nat) : Bool :=
  (List.finRange s.parameters).all (fun i => decide (definition table .demand i = .never)) &&
    s.bounds.all (checkBound table fuel)

theorem width_certificate_sound (s : Scheme) (table : Table s.parameters) (fuel : Nat)
    (verified : certifyWidth s table fuel = true) : TypeRelabel.Model s (expand table) := by
  obtain ⟨compatible,bounds⟩ := Bool.and_eq_true_iff.mp verified
  refine ⟨?_,?_⟩
  · intro i c k q _
    have defn : definition table .demand i = .never :=
      of_decide_eq_true (List.all_eq_true.mp compatible i (by simp))
    have expand := definition_expands table .demand i
    rw [defn] at expand
    rw [← expand]
    exact FunctionOrder.neverProbe _ _ _
  · intro b member
    have picked := List.all_eq_true.mp bounds b member
    cases b with
    | subtype p q => exact compare_sound table fuel p q picked
    | accepts p d => contradiction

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
