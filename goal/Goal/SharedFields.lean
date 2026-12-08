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

theorem labels_subst {α : Type} {p : Polarity} (fs : RecordTy α p)
    (a : (q : Polarity) → α → Ty Empty q) :
    GroundCheck.labels (fs.subst a) = fieldLabels fs := by
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun _ rows => GroundCheck.labels (rows.subst a) = fieldLabels rows)
    (t := fs)
  all_goals intros; simp_all [GroundCheck.labels,fieldLabels,RecordTy.subst]

end Yulang.Goal.SharedRecordCertificate
