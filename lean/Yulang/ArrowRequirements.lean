import Yulang.ArrowAssurance

/-!
The declarations can be linked even if the client environment has no
inhabitants. Only the projected slots need inputs. In particular a
closed library can have any number of recursively computed helpers,
and requires no runtime inputs.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Requirements

open Assurance (Source compile query support prepare)
open DictionaryParameters (Decls Assignment ValidDecls Reachable Resolved)
open OperationPackets (Protocol Interface Related)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedJudgment (Bindings)
open QualifiedExecution (Scheme)
open Link (Inputs Ready)
open Session (Client)

variable {n : Nat} {Key Atom α : Type}
    {M : Machine n Key Atom} {api : Interface n Key Atom}
    {p : Protocol Key Atom α} {δ : Decls n Key Atom} {σ : Assignment n Key α}
    {src : Source n Key Atom α} {cut : Nat} {before after : List (Client n Key Atom α)}
    {published : Scheme n Key α} {c : CoreComp n Key}

/-- Every source position, including an unused one, has a nonempty
pure family over exactly the preceding helper programs. -/
theorem position {hs : Helpers.Programs n Key Atom} {bs final : Bindings n Key}
    {i : Nat} {h : Program n Key Atom}
    (checked : Helpers.Derives M api hs bs final) (found : hs[i]? = some h) :
    ∃ prior t, Helpers.Derives M api (hs.take i) bs prior ∧ Helpers.Family M api prior h t := by
  induction checked generalizing i with
  | nil => simp at found
  | cons one uses _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj found
      obtain ⟨t,member⟩ := one
      exact ⟨_,t,.nil,member⟩
    | succ i =>
      obtain ⟨prior,t,prefixes,member⟩ := ih (i := i) found
      exact ⟨prior,t,.cons one uses prefixes,member⟩

variable [DecidableEq Key]

/-- Supplying only the projected slots suffices for the whole method
table. No typing or environment interpretation of any client slot
outside the projection occurs in the hypotheses. -/
theorem projected (valid : ValidDecls δ)
    (ok : compile δ M p src cut before after = some published)
    (typed : QualifiedExecution.Instance δ published σ c) :
    ∃ inherited, Capture.Picks src.outer src.indices inherited ∧
      ∀ bs, Related (p.eval σ.outer) σ.outer inherited bs →
        (∃ final, Helpers.Derives M (p.eval σ.outer) src.helpers bs final) ∧
        ∀ env, Inputs M (p.eval σ.outer) bs env →
          ∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
            Ready δ σ M (p.eval σ.outer)
              (Link.table δ σ src.methods (Helpers.install src.helpers env) src.requires) g := by
  rw [Assurance.compile_eq,prepare] at ok
  obtain ⟨_,present,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨inherited,selected,rfl⟩ := Option.map_eq_some_iff.mp present
  obtain ⟨_,accepted,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨required,body⟩ := (Assurance.require_iff _).mp typed
  obtain ⟨resolved,run⟩ := Catalog.sound valid accepted body
  refine ⟨inherited,Capture.select_iff.mp selected,?_⟩
  intro bs related
  obtain ⟨final,rule⟩ := (Helpers.generate_iff related).mp required
  refine ⟨⟨final,rule⟩,?_⟩
  intro env inputs g reach
  have ready := run (Helpers.install src.helpers env) (fun _ =>
    ⟨final,(rule.related related).rename Sum.inr _ rfl,rule.inputs inputs⟩)
  exact ⟨resolved g reach,ready.1 g reach⟩

/-- Closed declarations need no client inputs, even when some helpers
call earlier ones and even if the only observer is the type checker. -/
theorem closed (empty : src.indices = []) (valid : ValidDecls δ)
    (ok : compile δ M p src cut before after = some published)
    (typed : QualifiedExecution.Instance δ published σ c) :
    (∃ final, Helpers.Derives M (p.eval σ.outer) src.helpers [] final) ∧
    ∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
      Ready δ σ M (p.eval σ.outer)
        (Link.table δ σ src.methods (Helpers.install src.helpers []) src.requires) g := by
  obtain ⟨inherited,picked,proof⟩ := projected valid ok typed
  rw [empty] at picked
  cases picked
  obtain ⟨helpers,ready⟩ := proof [] (RecursiveEffects.EnvRel.nil _ _ _ _)
  exact ⟨helpers,ready [] (by intro _ _ _ h; simp at h)⟩

/-- Neither a missing projection nor a local capture produces a public
scheme. This test does not depend on whether any method is requested. -/
theorem invalid_capture (δ : Decls n Key Atom) (M : Machine n Key Atom)
    (p : Protocol Key Atom α) (cut : Nat) (before after : List (Client n Key Atom α))
    (invalid : ¬ ∃ inherited, Capture.Picks src.outer src.indices inherited) :
    compile δ M p src cut before after = none := by
  rw [Assurance.compile_eq,prepare]
  cases h : Capture.select src.outer src.indices with
  | none => rfl
  | some ctx => exact (invalid ⟨ctx,Capture.select_iff.mp h⟩).elim

/-- Characterize the two possible failures to produce a scheme. Type
and effect obligations instead restrict the instances of that scheme. -/
theorem publishes (δ : Decls n Key Atom) (M : Machine n Key Atom)
    (p : Protocol Key Atom α) (src : Source n Key Atom α) (cut : Nat)
    (before after : List (Client n Key Atom α)) :
    (∃ s, compile δ M p src cut before after = some s) ↔
    (∃ inherited, Capture.Picks src.outer src.indices inherited) ∧
      ∀ i ∈ δ.library.cores, ∃ body, src.methods i = some body := by
  rw [Assurance.compile_eq,prepare]
  cases selected : Capture.select src.outer src.indices with
  | none => simp [← Capture.select_iff,selected]
  | some ctx =>
    have present := Exists.intro ctx (Capture.select_iff.mp selected)
    simp only [Option.map_some,Option.bind_some,Catalog.infer,present,true_and]
    split <;> rename_i check <;>
      simp only [query,Session.Client.code,List.all_eq_true,Option.isSome_iff_exists] at check
    · exact ⟨fun _ => check,fun _ => ⟨_,rfl⟩⟩
    · exact iff_of_false (by simp) check

private theorem required {ctx : RecursiveExecution.Ctx n Key α}
    {hs : Helpers.Programs n Key Atom} {h : Program n Key Atom}
    (solution : (Helpers.generate M p hs ctx).required.Holds
      (InfiniteOperationalCorrespondence.Model n Key)
      (InfiniteOperationalCorrespondence.rowView n Key) σ.outer)
    (used : h ∈ hs) :
    ∃ prior c, Instance (Helpers.generalize M p prior h) σ.outer c := by
  induction hs generalizing ctx with
  | nil => contradiction
  | cons first tail ih =>
    simp only [Helpers.generate,RecursiveEffects.Formula.Holds] at solution
    rcases List.mem_cons.mp used with eq | later
    · subst h
      obtain ⟨c,typed⟩ := solution.1
      exact ⟨ctx,c,by unfold Instance; exact typed⟩
    · exact ih solution.2 later

/-- An immediate, unhandled request in any helper makes the whole
scheme uninhabited, even if its code and dictionary are unused and the
client allows every effect. No environment interpretation is needed. -/
theorem immediate_request {key : Key} {value : Term n Key Atom}
    (bad : .finish (.request key value) ∈ src.helpers)
    (ok : compile δ M p src cut before after = some published) :
    ¬ QualifiedExecution.Instance δ published σ c := by
  intro typed
  rw [Assurance.compile_eq,prepare] at ok
  obtain ⟨_,present,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp present
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨prior,d,checked⟩ := required ((Assurance.require_iff _).mp typed).1 bad
  erw [Helpers.generalize,RecursiveExecution.tie_exact] at checked
  unfold Instance at checked
  erw [RecursiveEffects.Formula.holds_rename,inferGroups,infer,
    Projection.propagate_exact,RecursiveEffects.principal,Term.erase,RecursiveEffects.generate] at checked
  obtain ⟨_,_,_,row⟩ := checked
  exact row _ (.inr (.inl rfl))

end Yulang.UnifiedInference.ArrowPackets.Requirements
