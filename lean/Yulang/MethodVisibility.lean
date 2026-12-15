import Fresh.ModuleScope
import Yulang.MethodResolution
import Yulang.RigidRecordFields
import Yulang.UnifiedInference

/-!
§2.2–3 and §6.4. The receiver head and name locate one declaration in
its companion. This is the case without a later role or effect candidate.
The chain includes the selecting scope itself. It belongs to the source
occurrence, independent of when the receiver's field layout becomes known.
-/
namespace Yulang.UnifiedInference.MethodVisibility

open Fresh.ModuleScope (Access Origin visible allowed)
open MethodResolution (Scope Site Reference known resolve freeze)
open StructuralBase (Ty IsRecord Subtype)
open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open RecursiveEffects (Scheme)

structure Pending where
  name : Nat
  ancestors : List Nat
  band : Nat
  scope : Scope

structure Member where
  companion : Nat
  band : Nat
  access : Access
  declaration : Nat

def origin (p : Pending) (m : Member) : Origin :=
  if m.companion ∈ p.ancestors then .lexical
  else if p.band = m.band then .sameBand else .otherBand

def Accessible (p : Pending) (m : Member) : Prop :=
  m.companion ∈ p.ancestors ∨ m.access = .publicName ∨
    (p.band = m.band ∧ m.access = .band)

theorem accessible_iff (p : Pending) (m : Member) :
    visible (origin p m) m.access = true ↔ Accessible p m := by
  rw [allowed]
  by_cases inside : m.companion ∈ p.ancestors
  · simp [Accessible, origin, inside]
  by_cases same : p.band = m.band <;> simp [Accessible, origin, inside, same]

variable {Row : Type} (p : Pending) (m : Member) (fields : Ty Row)

def finish : Site Row :=
  ⟨p.name, p.scope, some fields,
    if visible (origin p m) m.access then .unique m.declaration else .missing⟩

theorem direct_iff (key : Nat) :
    freeze (finish p m fields) = some (.direct key) ↔
      fields.lookup p.name = none ∧ Accessible p m ∧ m.declaration = key := by
  rw [MethodResolution.freeze_exact, ← accessible_iff]
  cases access : visible (origin p m) m.access <;>
    simp [MethodResolution.Selects, finish, access]

theorem field_first {v : Ty Row} (found : fields.lookup p.name = some v) :
    resolve (finish p m fields) = .unique (.field p.name) :=
  MethodResolution.known_field_priority fields p.name v found _

theorem missing_iff :
    resolve (finish p m fields) = .missing ↔
      fields.lookup p.name = none ∧ ¬ Accessible p m := by
  rw [← accessible_iff]
  cases found : fields.lookup p.name <;>
    cases access : visible (origin p m) m.access <;>
      simp [resolve, finish, known, found, access]

theorem private_exact (priv : m.access = .privateName) :
    freeze (finish p m fields) = some (.direct m.declaration) ↔
      fields.lookup p.name = none ∧ m.companion ∈ p.ancestors := by
  simp [direct_iff, Accessible, priv]

/-- In particular, a public constructor does not expose a private method.
If the field fallback asks for this label, even a wider record with
additional fields is insufficient when it lacks the selected label. -/
theorem outside_private (priv : m.access = .privateName)
    (outside : m.companion ∉ p.ancestors) (layout : IsRecord fields)
    (absent : fields.lookup p.name = none) (leRow : Row → Row → Prop) :
    resolve (finish p m fields) = .missing ∧
    ∀ expected, ¬ Subtype leRow fields (.record p.name expected .emptyRecord) := by
  refine ⟨(missing_iff ..).mpr ⟨absent, by simp [Accessible, priv, outside]⟩, ?_⟩
  intro expected sub
  obtain ⟨v, present⟩ := (RigidRecordFields.proper_fields layout (.field .empty)
    (RigidSemanticRecords.old_subtype sub)).1 p.name expected (StructuralBase.lookup_first ..)
  rw [absent] at present
  cases present

variable {n : Nat} {Key Atom : Type} [DecidableEq Key] {a b : Shape}
    (receiver : Expr n Key Atom [] a) (body : Nat → Expr n Key Atom [a] b)

/-- Infer only the direct-method branch. Field projection has its own
elaboration, never the body of the hidden declaration. -/
def inferDirect : Option (Nat × Scheme Key (Fin n) Empty) :=
  match freeze (finish p m fields) with
  | some (.direct key) => some (key, infer [] (.last (.letE receiver (body key))))
  | _ => none

theorem inferred_iff (key : Nat) (scheme : Scheme Key (Fin n) Empty) :
    inferDirect p m fields receiver body = some (key, scheme) ↔
      freeze (finish p m fields) = some (.direct key) ∧
      infer [] (.last (.letE receiver (body key))) = scheme := by
  unfold inferDirect
  cases freeze (finish p m fields) with
  | none => simp
  | some ref =>
    cases ref with
    | field | role => simp
    | direct k =>
      simp only [Option.some.injEq, Prod.mk.injEq, Reference.direct.injEq]
      exact and_congr_right (fun same => by rw [same])

theorem call_exact (key : Nat) (result : CoreComp n Key) :
    (∃ scheme, inferDirect p m fields receiver body = some (key, scheme) ∧
      Instance scheme Empty.elim result) ↔
      (fields.lookup p.name = none ∧ Accessible p m ∧ m.declaration = key) ∧
      CoreTyping [] (erase (.letE receiver (body key))) result := by
  rw [← direct_iff]
  have exactCall : Instance (infer (α := Empty) [] (.last (.letE receiver (body key))))
      Empty.elim result ↔ CoreTyping [] (erase (.letE receiver (body key))) result :=
    infer_exact [] _ Empty.elim result [] (RecursiveEffects.EnvRel.nil _ _ _ _)
  constructor
  · rintro ⟨scheme, found, typed⟩
    obtain ⟨chosen, rfl⟩ := (inferred_iff ..).mp found
    exact ⟨chosen, exactCall.mp typed⟩
  · rintro ⟨chosen, typed⟩
    exact ⟨_, (inferred_iff ..).mpr ⟨chosen, rfl⟩, exactCall.mpr typed⟩

theorem call_sound (key : Nat) (scheme : Scheme Key (Fin n) Empty) (result : CoreComp n Key)
    (found : inferDirect p m fields receiver body = some (key, scheme))
    (typed : Instance scheme Empty.elim result) :
    (fields.lookup p.name = none ∧ Accessible p m ∧ m.declaration = key) ∧
    ∀ depth, SafePrefix result depth
      ((eval Env.nil receiver).bind fun v => eval (Env.cons (.pure v) Env.nil) (body key)) := by
  obtain ⟨chosen, rfl⟩ := (inferred_iff ..).mp found
  exact ⟨(direct_iff ..).mp chosen, fun depth =>
    sound (α := Empty) [] _ Empty.elim result Env.nil depth typed
      ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩⟩

/-- An internal call to a constant method succeeds for any typable
receiver. The receiver still runs, with its full row. -/
theorem lexical_success (literal : Atom) (result : CoreComp n Key)
    (inside : m.companion ∈ p.ancestors)
    (absent : fields.lookup p.name = none)
    (source : Instance (infer (α := Empty) [] (.last receiver)) Empty.elim result) :
    ∃ scheme, inferDirect p m fields receiver (fun _ => .lit literal) =
        some (m.declaration, scheme) ∧
      Instance scheme Empty.elim (.base .unit, result.2) := by
  apply (call_exact ..).mpr
  refine ⟨⟨absent, Or.inl inside, rfl⟩, ?_⟩
  have receiverTyped : CoreTyping [] (erase receiver) result :=
    (infer_exact [] (.last receiver) Empty.elim result []
      (RecursiveEffects.EnvRel.nil _ _ _ _)).mp source
  have constant : CoreTyping [.mono (result.1, InfiniteRowHygiene.emptyRow)]
      (.lit .unit) (.base .unit, InfiniteRowHygiene.emptyRow) :=
    .lit ⟨.refl _, fun _ h => h⟩
  exact .letComputed receiverTyped constant ⟨.refl _, fun _ h => h.elim id False.elim⟩

end Yulang.UnifiedInference.MethodVisibility
