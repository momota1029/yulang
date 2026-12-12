import Goal.LegacyInference
import Goal.MixedForm

set_option warningAsError true
set_option autoImplicit false

section FusedFieldProof

set_option maxHeartbeats 2000000

namespace Yulang.Goal.Impl.FieldFusion
open FiniteTree

private def Live (s : Scheme) : Prop := ∃ t, s.Instance t

/-- Pure construction of the same packet as one successful legacy
selection. This does not assume a model of its input or of its output. -/
def next (s : Scheme) (label : Nat) : Scheme :=
  (Records.project s label).getD (Records.bounded s label)

def packet (s : Scheme) (labels : List Nat) : Scheme :=
  match labels with
  | [] => s
  | label :: later => packet (next s label) later

theorem next_eligible (s : Scheme) (label : Nat) (h : eligible s = true) :
    eligible (next s label) = true := by
  cases route : Records.project s label with
  | none => simpa [next,route] using eligible_record_bounded s label h
  | some out => simpa [next,route] using eligible_record_project s out label h route

private theorem same_side_of_visible_projection (s out : Scheme) (label : Nat)
    (result : Records.project s label = some out) : Live out ↔ Live s := by
  obtain ⟨_,_,_,_,rfl⟩ := Records.project_shape s label out result
  constructor <;> rintro ⟨t,a,valid,bounds,rfl⟩
  all_goals
    refine ⟨_,a,valid,?_,rfl⟩
    intro row member
    cases row <;> exact bounds _ member

theorem next_model_projects (s : Scheme) (label : Nat) (h : Live (next s label)) : Live s := by
  cases route : Records.project s label with
  | none =>
    obtain ⟨t,inst⟩ : Live (Records.bounded s label) := by simpa [next,route] using h
    obtain ⟨u,model,_⟩ := Records.bounded_unpack s label t inst
    exact ⟨u,model⟩
  | some out =>
    exact (same_side_of_visible_projection s out label route).mp (by simpa [next,route] using h)

theorem packet_eligible (s : Scheme) (labels : List Nat) (h : eligible s = true) :
    eligible (packet s labels) = true := by
  induction labels generalizing s with
  | nil => exact h
  | cons label rest ih => exact ih _ (next_eligible s label h)

theorem packet_model_projects (s : Scheme) (labels : List Nat) (h : Live (packet s labels)) : Live s := by
  induction labels generalizing s with
  | nil => exact h
  | cons label rest ih => exact next_model_projects s label (ih _ h)

/-- The original semantics of a chain: every intermediate field selection
may inspect the packet it returns. -/
def stepwise (s : Except InferError Scheme) (labels : List Nat) : Except InferError Scheme :=
  match labels with
  | [] => s
  | label :: rest => stepwise (selectUncapped label s) rest

private theorem stepwise_error (err : InferError) (labels : List Nat) :
    stepwise (.error err) labels = .error err := by
  induction labels with
  | nil => rfl
  | cons label rest ih => exact ih

private theorem can_select (s : Scheme) (label : Nat) (h : eligible s = true)
    (live : Live (next s label)) : selectUncapped label (.ok s) = .ok (next s label) := by
  cases route : Records.project s label with
  | some out => simp [selectUncapped,next,route]
  | none =>
    have check : LexicalWitness.decideEmitted (Records.bounded s label) = true :=
      (LexicalWitness.decide_emitted_exact _ (eligible_record_bounded s label h)).mpr
        (by simpa [next,route,Live] using live)
    simp [selectUncapped,next,route,check]

private theorem select_witness (s out : Scheme) (label : Nat) (h : eligible s = true)
    (source : Live s) (equation : selectUncapped label (.ok s) = .ok out) :
    out = next s label ∧ Live out := by
  cases route : Records.project s label with
  | some v =>
    have equal : v = out := by simpa [selectUncapped,route] using equation
    subst out
    exact ⟨by simp [next,route],(same_side_of_visible_projection s v label route).mpr source⟩
  | none =>
    by_cases check : LexicalWitness.decideEmitted (Records.bounded s label) = true
    · have equal : Records.bounded s label = out := by simpa [selectUncapped,route,check] using equation
      subst out
      exact ⟨by simp [next,route],
        (LexicalWitness.decide_emitted_exact _ (eligible_record_bounded s label h)).mp check⟩
    · simp [selectUncapped,route,check] at equation

private theorem final_model_selects (s : Scheme) (labels : List Nat) (h : eligible s = true)
    (model : Live (packet s labels)) : stepwise (.ok s) labels = .ok (packet s labels) := by
  induction labels generalizing s with
  | nil => rfl
  | cons label rest ih =>
    have later : Live (packet (next s label) rest) := model
    have first : Live (next s label) := packet_model_projects _ _ later
    simp only [stepwise,packet,can_select s label h first]
    exact ih _ (next_eligible s label h) later

private theorem stepwise_return (s : Scheme) (labels : List Nat) (h : eligible s = true)
    (start : Live s) (out : Scheme) (ret : stepwise (.ok s) labels = .ok out) :
    out = packet s labels ∧ Live out := by
  induction labels generalizing s with
  | nil =>
    have eq : s = out := Except.ok.inj ret
    subst out
    exact ⟨rfl,start⟩
  | cons label rest ih =>
    rw [stepwise] at ret
    cases first : selectUncapped label (.ok s) with
    | error why =>
      rw [first,stepwise_error] at ret
      contradiction
    | ok nextOut =>
      obtain ⟨rfl,model⟩ := select_witness s nextOut label h start first
      exact ih _ (next_eligible s label h) model (first ▸ ret)

def validate : Except InferError Scheme → Except InferError Scheme
  | .error why => .error why
  | .ok s => if LexicalWitness.decideEmitted s then .ok s else .error .untypable

theorem validate_one_packet (s : Scheme) (labels : List Nat) (h : eligible s = true)
    (start : Live s) :
    validate (.ok (packet s labels)) = stepwise (.ok s) labels := by
  by_cases live : Live (packet s labels)
  · have check := (LexicalWitness.decide_emitted_exact _ (packet_eligible s labels h)).mpr live
    simp only [validate,check,ite_true]
    exact (final_model_selects s labels h live).symm
  · have check : ¬ LexicalWitness.decideEmitted (packet s labels) = true :=
      fun yes => live ((LexicalWitness.decide_emitted_exact _ (packet_eligible s labels h)).mp yes)
    simp only [validate,ite_eq_right check]
    cases old : stepwise (.ok s) labels with
    | error why => cases why; rfl
    | ok out =>
      obtain ⟨rfl,soln⟩ := stepwise_return s labels h start out old
      exact False.elim (live soln)

#print axioms validate_one_packet
end Yulang.Goal.Impl.FieldFusion

namespace Yulang.Goal.Impl.FieldFusion

private def defer (initial : Except InferError Scheme) (labels : List Nat) : Except InferError Scheme :=
  match initial with
  | .error why => .error why
  | .ok s => .ok (packet s labels)

private theorem source_ready (env : Env) (e : Expr) (s : Scheme)
    (ret : inferLegacyUncapped env e = .ok s) : FiniteTree.eligible s = true ∧ Live s := by
  have old : inferLegacy env e = .ok s := (inferLegacyUncapped_eq env e).symm.trans ret
  exact ⟨inferLegacyUncapped_eligible env e s ret,(legacy_returns_are_sound env e s old).1⟩

private theorem validate_source (env : Env) (e : Expr) (labels : List Nat) :
    validate (defer (inferLegacyUncapped env e) labels) =
      stepwise (inferLegacyUncapped env e) labels := by
  cases got : inferLegacyUncapped env e with
  | error why => exact (stepwise_error why labels).symm
  | ok s =>
    obtain ⟨eligible,live⟩ := source_ready env e s got
    exact validate_one_packet s labels eligible live

/-- Preserve the nearest successful base-path return (which has priority),
collecting labels only along consecutive field fallbacks. -/
def collect (env : Env) (e : Expr) (pending : List Nat) : Except InferError Scheme :=
  match e with
  | .field src label =>
    match inferBaseUncapped env e with
    | .ok s => defer (.ok s) pending
    | .error _ => collect env src (label::pending)
  | source => defer (inferLegacyUncapped env source) pending
termination_by structural e

theorem validate_collect (env : Env) (e : Expr) :
    ∀ labels, validate (collect env e labels) = stepwise (inferLegacyUncapped env e) labels := by
  apply Expr.rec
    (motive_1 := fun e => ∀ pending, validate (collect env e pending) =
      stepwise (inferLegacyUncapped env e) pending)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := e)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; apply validate_source)
  case field =>
    intro src label ih pending
    cases top : inferBaseUncapped env (.field src label) with
    | ok s =>
      have old : inferLegacyUncapped env (.field src label) = .ok s := by
        rw [inferLegacyUncapped.eq_1,top]
      simpa only [collect,top,old] using validate_source env (.field src label) pending
    | error why =>
      have old : inferLegacyUncapped env (.field src label) =
          selectUncapped label (inferLegacyUncapped env src) := by
        rw [inferLegacyUncapped.eq_1,top]
      simpa only [collect,top,old,stepwise] using ih (label::pending)

def inferLegacyFields (env : Env) (e : Expr) : Except InferError Scheme :=
  match e with
  | .field src label =>
    match inferBaseUncapped env e with
    | .ok s => .ok s
    | .error _ => validate (collect env src [label])
  | source => inferLegacyUncapped env source

/-- Fusion preserves the entire public compatibility result, including
the meaning and order of every appended row, on every resolved source. -/
theorem inferLegacyFields_eq (env : Env) (source : Expr) :
    inferLegacyFields env source = inferLegacyUncapped env source := by
  cases source <;> try rfl
  case field src label =>
    cases top : inferBaseUncapped env (.field src label) with
    | ok s => rw [inferLegacyFields,inferLegacyUncapped.eq_1,top]
    | error why =>
      rw [inferLegacyFields,inferLegacyUncapped.eq_1,top]
      exact validate_collect env src [label]

#print axioms inferLegacyFields
#print axioms inferLegacyFields_eq

end Yulang.Goal.Impl.FieldFusion

end FusedFieldProof

namespace Yulang.Goal.Impl

/-- Preserve every previously successful public return. A negative
result from the former caller is not a type error until the verified
canonical source preparation and exact signer have also failed. -/
def infer (env : Env) (source : Expr) : Except InferError Scheme :=
  match FieldFusion.inferLegacyFields env source with
  | .ok s => .ok s
  | .error _ => PreparedScope.inferCanonical env source

theorem keepLegacy (env : Env) (source : Expr) (s : Scheme)
    (kept : inferLegacy env source = .ok s) : infer env source = .ok s := by
  simp [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,kept]

theorem keepBase (env : Env) (source : Expr) (s : Scheme)
    (kept : inferBase env source = .ok s) : infer env source = .ok s :=
  keepLegacy env source s (keepBaseLegacy env source s kept)

theorem implemented_returns_are_sound : Sound infer := by
  intro env source s actual
  cases earlier : inferLegacy env source with
  | error why => exact PreparedScope.canonical_sound _ _ _ (by simpa [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,earlier] using actual)
  | ok old =>
    have eq : old = s := by simpa [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,earlier] using actual
    subst old
    exact legacy_returns_are_sound _ _ _ earlier

theorem complete_infer : Complete infer := by
  intro env source target typed
  cases earlier : inferLegacy env source with
  | ok s => exact ⟨s,keepLegacy _ _ _ earlier⟩
  | error why =>
    obtain ⟨s,got⟩ := PreparedScope.canonical_complete env source target typed
    exact ⟨s,by simpa only [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,earlier] using got⟩

theorem public_returned_principal (env : Env) (source : Expr) (s : Scheme)
    (returned : infer env source = .ok s) (t : MonoTy) (typed : Typing env source t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  cases earlier : inferLegacy env source with
  | ok old =>
    have eq : old = s := by simpa [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,earlier] using returned
    subst old
    exact ApplyPrincipal.legacy_returned_is_principal _ _ _ earlier t typed
  | error why =>
    exact PreparedScope.canonical_returned_principal _ _ _ (by simpa [infer,FieldFusion.inferLegacyFields_eq,inferLegacyUncapped_eq,earlier] using returned) t typed

theorem principal_infer : Principal infer := by
  intro env source target typed
  obtain ⟨s,returned⟩ := complete_infer env source target typed
  obtain ⟨u,inst,lower⟩ := public_returned_principal env source s returned target typed
  exact ⟨s,u,returned,inst,lower⟩

/-- A client can send any reported packet to the finite-tree checker
without first proving a syntax property or supplying a witness. -/
theorem returned_packet_eligible (env : Env) (source : Expr) (out : Scheme)
    (ret : infer env source = .ok out) : FiniteTree.eligible out = true := by
  cases earlier : inferLegacyUncapped env source with
  | ok original =>
    have same : original = out := by simpa [infer,FieldFusion.inferLegacyFields_eq,earlier] using ret
    subst out
    exact inferLegacyUncapped_eligible env source original earlier
  | error why =>
    have fromCanonical : PreparedScope.inferCanonical env source = .ok out := by
      simpa [infer,FieldFusion.inferLegacyFields_eq,earlier] using ret
    unfold PreparedScope.inferCanonical at fromCanonical
    split at fromCanonical
    · rename_i packet ready
      cases fromCanonical
      rw [← MixedMono.runLexical_compile] at ready
      obtain ⟨formed,hop,rfl,_,_⟩ := MixedMono.runLexical_shape _ _ _ ready
      apply FiniteTree.mixed_eligible
      rwa [MixedMono.lexicalEmission_original]
    · contradiction

/-- Both the declarative semantics and the executable exact checker
certify the original packet; no normalized existential assignment escapes. -/
theorem returned_packet_exact (env : Env) (source : Expr) (out : Scheme)
    (ret : infer env source = .ok out) :
    FiniteTree.eligible out = true ∧ LexicalWitness.decideEmitted out = true := by
  have ready := returned_packet_eligible env source out ret
  have model := (implemented_returns_are_sound env source out ret).1
  exact ⟨ready,(LexicalWitness.decide_emitted_exact _ ready).mpr model⟩

#print axioms returned_packet_eligible
#print axioms returned_packet_exact

#print axioms infer
#print axioms implemented_returns_are_sound
#print axioms complete_infer
#print axioms principal_infer

end Yulang.Goal.Impl
