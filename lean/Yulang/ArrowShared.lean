import Yulang.ArrowSession

/-!
After an assignment and an environment of helpers have been chosen,
assemble one method job per distinct reachable goal for a batch of
calls. No sharing of caller arguments, intermediate stacks, replies or
computed results is assumed. Even in the presence of malformed calls,
the job of each other caller is unchanged.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Session

open Roles (Goal argsSize)
open DictionaryParameters
open InfiniteOperationalCorrespondence (CoreComp)
open OperationPackets (Protocol)
open RecursiveExecution (Ctx)
open Link (Bodies Jobs Outer Ready Runs Table)

variable {n : Nat} {Key Atom α : Type}

structure Call (n : Nat) (Key Atom α : Type) where
  query : Client n Key Atom α
  env : Jobs n Key Atom

variable (δ : Decls n Key Atom) (σ : Assignment n Key α)
    (bodies : Bodies n Key Atom) (helpers : Jobs n Key Atom)

def joint (calls : List (Call n Key Atom α)) : Table n Key Atom :=
  Link.table δ σ bodies helpers (calls.flatMap (fun x => x.query.requires))

def launch (cache : Table n Key Atom) (x : Call n Key Atom α) : Option (Job n Key Atom) :=
  (Link.args cache σ.nominal x.env x.query.requires).map (.code x.query.body)

def run (calls : List (Call n Key Atom α)) : List (Option (Job n Key Atom)) :=
  let cache := joint δ σ bodies helpers calls
  calls.map (launch σ cache)

/-- A method depends on strictly smaller goals. Two tables containing
the goal therefore agree even on failures to assemble its children. -/
theorem agree {left right : List Goal} (g : Goal)
    (l : Reachable δ σ left g) (r : Reachable δ σ right g) :
    Link.table δ σ bodies helpers left g = Link.table δ σ bodies helpers right g := by
  rw [Link.table_eq δ σ _ _ l,Link.table_eq δ σ _ _ r]
  unfold Link.entry
  split
  · rename_i i chosen
    have each (q) (m : q ∈ i.constraints) :
        Link.table δ σ bodies helpers left (q.subst (premises i g)) =
          Link.table δ σ bodies helpers right (q.subst (premises i g)) := by
      have child : q.subst (premises i g) ∈ children δ σ g := by
        unfold children
        rw [chosen]
        exact List.mem_map_of_mem m
      exact agree _ (.child l child) (.child r child)
    rw [Link.args_eq helpers i.constraints each]
  · rfl
termination_by argsSize g.args
decreasing_by exact smaller δ σ g _ child

variable {calls : List (Call n Key Atom α)} {x : Call n Key Atom α} {g : Goal}

private theorem reach :
    Reachable δ σ (calls.flatMap (fun t => t.query.requires)) g ↔
      ∃ t ∈ calls, Reachable δ σ t.query.requires g := by
  constructor
  · intro shared
    induction shared with
    | root q mem =>
      obtain ⟨t,found,required⟩ := List.mem_flatMap.mp mem
      exact ⟨t,found,.root _ required⟩
    | child _ child ih =>
      obtain ⟨t,found,parent⟩ := ih
      exact ⟨t,found,.child parent child⟩
  · rintro ⟨t,found,h⟩
    induction h with
    | root q mem => exact .root _ (List.mem_flatMap.mpr ⟨t,found,mem⟩)
    | child _ child ih => exact .child ih child

theorem entry_eq (mem : x ∈ calls) (required : Reachable δ σ x.query.requires g) :
    joint δ σ bodies helpers calls g = Link.table δ σ bodies helpers x.query.requires g :=
  agree δ σ bodies helpers g ((reach δ σ).mpr ⟨x,mem,required⟩) required

theorem launch_eq (mem : x ∈ calls) :
    launch σ (joint δ σ bodies helpers calls) x =
      Link.start δ σ (x.query.code bodies) helpers x.env := by
  have eq := Link.args_eq (θ := σ.nominal) x.env x.query.requires
    (fun q hit => entry_eq δ σ bodies helpers mem (.root q hit))
  unfold launch
  rw [eq]
  rfl

/-- Exact list equality preserves failed links, request stacks and all
responses, not just equality at a bounded observation depth. -/
theorem run_eq (xs : List (Call n Key Atom α)) :
    run δ σ bodies helpers xs =
      xs.map (fun q => Link.start δ σ (q.query.code bodies) helpers q.env) :=
  List.map_congr_left (fun _ mem => launch_eq δ σ bodies helpers mem)

private theorem drop_repeat {ys : List Goal} (dup : ¬ ys.Nodup) :
    ∃ zs, ys ⊆ zs ∧ zs.length < ys.length := by
  induction ys with
  | nil => exact (dup List.nodup_nil).elim
  | cons y ys ih =>
    by_cases mem : y ∈ ys
    · exact ⟨ys,List.cons_subset.mpr ⟨mem,List.Subset.refl ys⟩,by simp⟩
    · obtain ⟨zs,sub,lt⟩ := ih (fun ok => dup (List.nodup_cons.mpr ⟨mem,ok⟩))
      exact ⟨y :: zs,List.cons_subset.mpr ⟨.head _,fun _ h => .tail _ (sub h)⟩,by simp [lt]⟩

/-- Number of entry constructions. Each closure vertex contributes
exactly one step of the table builder. A shared subgoal anywhere in
the transitive closures suffices for a strict decrease. -/
theorem entries (xs : List (Call n Key Atom α)) :
    let shared := closure δ σ (xs.flatMap (fun t => t.query.requires))
    let separate := xs.flatMap (fun t => closure δ σ t.query.requires)
    shared.Nodup ∧ (∀ q, q ∈ shared ↔ q ∈ separate) ∧
    shared.length ≤ separate.length ∧ (¬ separate.Nodup → shared.length < separate.length) := by
  intro shared separate
  have once : shared.Nodup := closure_unique δ σ _
  have exactKeys (q : Goal) : q ∈ shared ↔ q ∈ separate := by
    simp only [shared,separate,List.mem_flatMap,closure_exact,reach]
  have subset : shared ⊆ separate := fun i mem => (exactKeys i).mp mem
  refine ⟨once,exactKeys,once.length_le_of_subset subset,?_⟩
  intro dup
  obtain ⟨zs,sub,lt⟩ := drop_repeat dup
  exact Nat.lt_of_le_of_lt (once.length_le_of_subset (subset.trans sub)) lt

variable [DecidableEq Key] {M : Machine n Key Atom} {p : Protocol Key Atom α}
    {support : Ctx n Key (Nat ⊕ α)} {c : CoreComp n Key}

/-- Pointwise equality of every finite response path, for any interface.
Even an ill-typed or nonterminating sibling may share this table. -/
theorem paths (mem : x ∈ calls) (machine : Machine n Key Atom)
    (api : OperationPackets.Interface n Key Atom) (last : Job n Key Atom) :
    (∃ start, launch σ (joint δ σ bodies helpers calls) x = some start ∧ Walk machine api start last) ↔
    (∃ start, Link.start δ σ (x.query.code bodies) helpers x.env = some start ∧
      Walk machine api start last) := by
  rw [launch_eq δ σ bodies helpers mem]

/-- A public instance for this client suffices. Other clients supply
additional roots only, never evidence or execution hypotheses. -/
theorem sound {cut : Nat} {published : QualifiedExecution.Scheme n Key α}
    (mem : x ∈ calls) (valid : ValidDecls δ)
    (ok : use δ M p support bodies cut x.query = some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : ∀ θ, Outer δ σ M p θ support helpers) :
    let cache := joint δ σ bodies helpers calls
    (∀ g, Reachable δ σ x.query.requires g →
      Resolved δ σ g ∧ Ready δ σ M (p.eval σ.outer) cache g) ∧
    (Outer δ σ M p σ.nominal x.query.ctx x.env →
      Runs M (p.eval σ.outer) c (launch σ cache x)) := by
  rw [use,prepared_exact] at ok
  obtain ⟨solved,run⟩ := Catalog.sound valid ok typed
  obtain ⟨entries,safe⟩ := run helpers outer
  constructor
  · intro g required
    refine ⟨solved g required,?_⟩
    unfold Link.Ready
    rw [entry_eq δ σ bodies helpers mem required]
    exact entries g required
  · rw [launch_eq δ σ bodies helpers mem]
    exact safe x.env

/-- Read a result directly from the batch. Repeated clients remain in
their original positions and may each have a different environment. -/
theorem at_index {cut i : Nat} {published : QualifiedExecution.Scheme n Key α}
    (selected : calls[i]? = some x) (valid : ValidDecls δ)
    (ok : (batch δ M p support bodies cut (calls.map Call.query)).2[i]? = some (some published))
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : ∀ θ, Outer δ σ M p θ support helpers) :
    (∀ g, Reachable δ σ x.query.requires g →
      Resolved δ σ g ∧ Ready δ σ M (p.eval σ.outer) (joint δ σ bodies helpers calls) g) ∧
    (Outer δ σ M p σ.nominal x.query.ctx x.env →
      Runs M (p.eval σ.outer) c ((run δ σ bodies helpers calls)[i]?.join)) := by
  have accepted : use δ M p support bodies cut x.query = some published := by
    rw [use,prepared_exact]
    simpa only [batch_exact,List.getElem?_map,selected,Option.map_some,Option.some.injEq] using ok
  have mem := List.mem_of_getElem? selected
  simpa only [run,List.getElem?_map,selected,Option.map_some,Option.join_some] using
    sound δ σ bodies helpers mem valid accepted typed outer

end Yulang.UnifiedInference.ArrowPackets.Session
