import Yulang.I146CapturedRecordSourceC703

/-! The uses of an earlier polymorphic identity in an ordinary
body are actual saved reads. Fresh slots are allocated before
the argument is read and no code mentions the temporary formal
after substitution. The ordinary counter is deliberately not
rewound. -/
namespace Yulang.I146.C703.Capture

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Parametric (valuesPositive)
open Yulang.I146.C702.Records (afterWidth plainClosure fieldStep afterWidth_reconstructs_exactly_the_unrestricted_formal)
open Yulang.I146.C702.Records.Policy (visitWith body_grammar_without_lambdas_is_independent_of_close)
open Yulang.I146.C702.Records.Open (closed_data_uses_common_source_rules)
open Yulang.I146.C701.FamilyData (visit_family_data)

variable {n : Nat} {table : Table n}

def identityStep (j : Nat) : Step n :=
  plainClosure (localName j) ⟨.var (localName j),[],none⟩

def savedIdentity (j : Nat) : Saved n := .poly (identityStep j) j (j+1)

def idAst : Resolved 1 := .lam (.var 0)

theorem actual_identity_definition_allocates_its_own_formal
    (table : Table n) (env : List (Saved n)) (j : Nat) :
    visitWith afterWidth table env idAst j = some (identityStep j,j+1) := by
  change (do let out ← afterWidth (localName j) ⟨.var (localName j),[],none⟩
             some (out,j+1)) = _
  rw [afterWidth_reconstructs_exactly_the_unrestricted_formal _ _ (fun _ h => by cases h)]
  rfl

theorem actual_poly_identity_use_allocates_a_distinct_local_interval
    (first next : Nat) : use (savedIdentity (n := n) first) next = (identityStep next,next+1) := by
  have nam : move (n := n) first (first+1) next (localName first) = localName next := by
    simp [move,localName]
  simp only [savedIdentity,use,identityStep,plainClosure,Step.rename,Step.purify,
    CompTerm.pure,CompTerm.rename,TyTerm.rename,RowTerm.rename,Frame.rename,
    CompTerm.var,List.map_nil,Option.map_some,nam]
  have span : first+1-first = 1 := by omega
  rw [span]

theorem applying_the_saved_identity_returns_the_actual_argument_code
    (next : Nat) (a : Step n) :
    apply (identityStep next) a = some ⟨a.code,a.needs,none⟩ := by
  change applyFrame ⟨localName next,[],false,.var (localName next)⟩ (identityStep next) a = _
  unfold applyFrame
  dsimp only
  have sub : (CompTerm.var (localName next) : Code n).subst (select (localName next) a.code) = a.code := by
    cases a.code
    simp [CompTerm.var,CompTerm.subst,TyTerm.subst,RowTerm.subst,select]
  rw [sub]
  cases a
  simp [identityStep,plainClosure,CompTerm.pure,join,CompTerm.var,valuesPositive]

theorem actual_field_has_no_open_local_frame (f : Field table) (formal : Code n) :
    (f.step formal).frame = none := by
  induction f with
  | formal => rfl
  | data e => cases e <;> rfl
  | via _ _ ih => exact ih
  | pair _ _ _ _ => rfl
  | variant _ _ _ => rfl

def SavedAt (env : List (Saved n)) (j : Nat) : Prop :=
  ∃ original, env[j]? = some (savedIdentity original)

theorem actual_captured_identity_fields_use_their_own_result_code
    (f : Field table) (env : List (Saved n)) (formal : Code n) (next : Nat)
    (root : env[0]? = some (.mono formal)) (known : ∀ j ∈ f.reads, SavedAt env j) :
    visitWith afterWidth table env f.ast next = some (f.step formal,next+f.tickets) := by
  induction f generalizing next with
  | formal =>
    simp only [Field.ast,Field.step,Field.tickets,visitWith,root,bind,Option.bind_some,Option.pure_def,
      use,Nat.add_zero]
  | data e =>
    rw [Field.ast,body_grammar_without_lambdas_is_independent_of_close _ _ _ (closed_data_uses_common_source_rules e),
      visit_family_data]
    rfl
  | via j a A =>
    obtain ⟨origin,read⟩ := known j List.mem_cons_self
    rw [Field.ast,visitWith]
    simp only [bind]
    have useFn : visitWith (s := 1) afterWidth table env (.var j) next =
        some (identityStep next,next+1) := by
      simp only [visitWith,read,bind,Option.bind_some,Option.pure_def,
        actual_poly_identity_use_allocates_a_distinct_local_interval]
    rw [useFn]
    simp only [Option.bind_some,A (next+1) (fun i m => known i (List.mem_cons_of_mem _ m)),
      applying_the_saved_identity_returns_the_actual_argument_code,Option.pure_def,Field.step,Field.tickets]
    have fold := actual_field_has_no_open_local_frame a formal
    cases result : a.step formal with
    | mk code needs frame =>
      simp only [result] at fold
      subst frame
      simp only [Nat.add_assoc]
  | pair left right L R =>
    rw [Field.ast,visitWith]
    simp only [bind,L next (fun j m => known j (List.mem_append_left _ m)),Option.bind_some,
      R (next+left.tickets) (fun j m => known j (List.mem_append_right _ m)),Option.pure_def,
      Field.step,Field.tickets,Nat.add_assoc]
  | variant k a A =>
    rw [Field.ast,visitWith]
    simp only [bind,A next known,Option.bind_some,Option.pure_def,Field.step,Field.tickets]

theorem actual_captured_record_discharge_keeps_each_id_read_in_the_counter
    (fs : Spine table) (env : List (Saved n)) (formal : Code n) (next : Nat)
    (root : env[0]? = some (.mono formal)) (known : ∀ j ∈ readNames fs, SavedAt env j) :
    visitWith afterWidth table env (source fs) next = some (step formal fs,next+tickets fs) := by
  induction fs generalizing next with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨tag,f⟩
    rw [source,visitWith]
    simp only [bind,actual_captured_identity_fields_use_their_own_result_code f env formal next root
      (fun j m => known j (List.mem_append_left _ m)),Option.bind_some]
    rw [ih (next+f.tickets) (fun j m => known j (List.mem_append_right _ m))]
    simp only [Option.bind_some,Option.pure_def,step,fieldStep,tickets,Nat.add_assoc,Step.combine]

end Yulang.I146.C703.Capture
