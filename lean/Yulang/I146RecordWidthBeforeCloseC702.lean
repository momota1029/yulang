import Yulang.I146FamilyRecordPublicC702
import Yulang.I145LambdaPublicC698

/-! A verified eager discharge for a record-width test that the
late reader already accepts. It is valid under every interpretation,
even when the record mentions the newly allocated formal. -/
namespace Yulang.I146.C702.Records

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Emitter
open Yulang.I145.C698.Relation (ExactAt Lower)
open Yulang.I146.C700.Relocation (code_identity_on_used)

def earlyWidth : Need n → Bool
  | .val (.record _ _ _) .emptyRecord => true
  | _ => false

theorem every_dropped_width_check_holds (γ : Name n → Computation) (q : Need n)
    (drop : earlyWidth q = true) : q.Holds γ := by
  unfold earlyWidth at drop
  split at drop
  · exact cheap_named_check_is_valid γ (.record _ _ _)
  · cases drop

def trimWidth (b : Step n) : Step n :=
  {b with needs := b.needs.filter (fun q => !earlyWidth q)}

theorem discharge_changes_no_model_of_the_body (γ : Name n → Computation) (b : Step n) :
    AllNeeds γ (trimWidth b).needs ↔ AllNeeds γ b.needs := by
  constructor
  · intro before q mem
    by_cases drop : earlyWidth q = true
    · exact every_dropped_width_check_holds γ q drop
    · apply before q
      exact List.mem_filter.mpr ⟨mem,by rw [Bool.eq_false_iff.mpr drop]; rfl⟩
  · intro before q mem
    exact before q (List.mem_filter.mp mem).1

theorem discharge_preserves_independent_source_meaning (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (t : CommonEffectRecursiveSource.Expr s)
    (γ : Name n → Computation) (b : Step n) (ready : ExactAt S Γ t γ b) :
    ExactAt S Γ t γ (trimWidth b) := by
  intro out
  exact (ready out).trans (and_congr (discharge_changes_no_model_of_the_body γ b).symm Iff.rfl)

def afterWidth (key : Name n) (b : Step n) : Option (Step n) := makeLambda key (trimWidth b)

def plainClosure (key : Name n) (body : Step n) : Step n :=
  ⟨.pure (.arrow (.var key) (.var key) body.code.ty body.code.row),[],
    some ⟨key,[],false,body.code⟩⟩

theorem afterWidth_reconstructs_exactly_the_unrestricted_formal (key : Name n) (body : Step n)
    (known : ∀ q ∈ body.needs, Cheap q) :
    afterWidth key body = some (plainClosure key body) := by
  have valid (q : Need n) (m : q ∈ (trimWidth body).needs) : q.trivial = true := by
    obtain ⟨inBody,keep⟩ := List.mem_filter.mp m
    cases known q inBody with
    | unit | empty => rfl
    | record tag h t => exact False.elim (by cases keep)
  have run (qs : List (Need n)) (p : Bounds n) (h : ∀ q ∈ qs, q.trivial = true) :
      qs.foldlM (collect key) p = some p := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.foldlM_cons,collect,h q List.mem_cons_self,ite_true,bind,Option.bind_some]
      exact ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
  unfold afterWidth makeLambda
  rw [run _ _ valid]
  have bodySame : body.code.subst (select key (.var key)) = body.code := by
    apply code_identity_on_used
    intro j _
    by_cases same : j = key
    · subst j; simp [select]
    · simp [select,same]
  simp only [bind,Option.bind_some,Option.pure_def]
  change some
    (⟨.pure (.arrow (.var key) (.var key)
      (body.code.subst (select key (.var key))).ty (body.code.subst (select key (.var key))).row),
      [],some ⟨key,[],false,body.code⟩⟩ : Step n) = _
  rw [bodySame]
  rfl

theorem real_bound_record_width_inside_lambda_is_no_longer_an_obstruction (key : Name n) (body : Step n)
    (known : ∀ q ∈ body.needs, Cheap q) :
    ∃ result, afterWidth key body = some result ∧ result.needs = [] :=
  ⟨_,afterWidth_reconstructs_exactly_the_unrestricted_formal key body known,rfl⟩

end Yulang.I146.C702.Records
