import Yulang.LoadedDictionaries

/-! §2.3, §6. Compute file dependencies from a finite snapshot.
An import offers zero, one or several layouts. Only reachable files
must have a unique choice for every import. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Files.Discovery

open DictionaryParameters
variable {File : Type}

private inductive Task (File : Type) where
  | visit (file : File)
  | finish (file : File)

private def Task.file : Task File → File
  | .visit f | .finish f => f

private def child : List File → Option (Task File)
  | [f] => some (.visit f)
  | _ => none

variable [DecidableEq File] (imports : Imports File)

/-- A file leaves the available set when scheduled. A second visit before
completion is a back edge. A completed dependency can be shared. -/
private def walk (available done : List File) (work : List (Task File)) : Option (List File) :=
  match work with
  | [] => some done
  | .visit f :: rest =>
    if f ∈ done then walk available done rest
    else if f ∈ available then
      walk (available.erase f) done ((imports f).filterMap child ++ .finish f :: rest)
    else none
  | .finish f :: rest =>
    if f ∉ done ∧ ∀ xs ∈ imports f, ∃ x ∈ done, xs = [x] then
      walk available (f :: done) rest
    else none
termination_by (available.length, work.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    rename_i h
    rw [List.length_erase_of_mem h]
    have := List.length_pos_of_mem h
    omega
  · exact Prod.Lex.right _ (by simp)

def load (manifest : List File) (root : File) : Option (List File) :=
  walk imports manifest.eraseDups [] [.visit root]

inductive Ordered : List File → Prop where
  | nil : Ordered []
  | cons {f done} (fresh : f ∉ done)
      (ready : ∀ xs ∈ imports f, ∃ x ∈ done, xs = [x])
      (tail : Ordered done) : Ordered (f :: done)

variable (root : File) {manifest files : List File}

private theorem walk_valid (available done : List File) (work : List (Task File))
    (ok : walk imports available done work = some files)
    (order : Ordered imports done)
    (known : available ⊆ manifest)
    (prev : ∀ f ∈ done, Loaded imports root f ∧ f ∈ manifest)
    (next : ∀ t ∈ work, Loaded imports root t.file)
    (started : ∀ f, Task.finish f ∈ work → f ∈ manifest) :
    Ordered imports files ∧ (∀ f ∈ files, Loaded imports root f ∧ f ∈ manifest) ∧
    done ⊆ files ∧ ∀ t ∈ work, t.file ∈ files := by
  induction available, done, work using walk.induct imports with
  | case1 =>
    simp only [walk, Option.some.injEq] at ok
    subst files
    exact ⟨order, prev, List.Subset.refl _, by simp⟩
  | case2 a d f rest mem ih =>
    rw [walk, ite_eq_left mem] at ok
    obtain ⟨ord, valid, sub, todo⟩ := ih ok order known prev
      (fun t h => next t (List.mem_cons_of_mem _ h))
      (fun x h => started x (List.mem_cons_of_mem _ h))
    refine ⟨ord, valid, sub, fun t h => ?_⟩
    rcases List.mem_cons.mp h with rfl | m
    · exact sub mem
    · exact todo _ m
  | case3 a d f rest fresh mem ih =>
    rw [walk, ite_eq_right fresh, ite_eq_left mem] at ok
    have reach : Loaded imports root f := next _ List.mem_cons_self
    have kids : ∀ t ∈ (imports f).filterMap child, ∃ x, t = .visit x ∧ [x] ∈ imports f := by
      intro t m
      obtain ⟨xs, edge, eq⟩ := List.mem_filterMap.mp m
      unfold child at eq
      split at eq
      · exact ⟨_, (Option.some.inj eq).symm, edge⟩
      · contradiction
    specialize ih ok order (fun _ h => known (List.mem_of_mem_erase h)) prev
    have todo : ∀ t ∈ (imports f).filterMap child ++ .finish f :: rest, Loaded imports root t.file := by
      intro t m
      rcases List.mem_append.mp m with k | tail
      · obtain ⟨x, rfl, edge⟩ := kids t k
        exact .child reach edge
      · rcases List.mem_cons.mp tail with rfl | m
        · exact reach
        · exact next _ (List.mem_cons_of_mem _ m)
    have pending : ∀ x, Task.finish x ∈ (imports f).filterMap child ++ .finish f :: rest → x ∈ manifest := by
      intro x m
      rcases List.mem_append.mp m with k | tail
      · obtain ⟨_, eq, _⟩ := kids _ k
        contradiction
      · rcases List.mem_cons.mp tail with eq | m
        · cases eq
          exact known mem
        · exact started _ (List.mem_cons_of_mem _ m)
    obtain ⟨ord, valid, sub, queued⟩ := ih todo pending
    refine ⟨ord, valid, sub, fun t h => ?_⟩
    rcases List.mem_cons.mp h with rfl | m
    · exact queued (.finish f) (List.mem_append_right _ List.mem_cons_self)
    · exact queued _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  | case4 _ _ _ _ fresh missing => simp [walk, fresh, missing] at ok
  | case5 a d f rest ready ih =>
    rw [walk, ite_eq_left ready] at ok
    have valid : ∀ x ∈ f :: d, Loaded imports root x ∧ x ∈ manifest := by
      intro x h
      rcases List.mem_cons.mp h with rfl | m
      · exact ⟨next _ List.mem_cons_self, started _ List.mem_cons_self⟩
      · exact prev _ m
    obtain ⟨ord, all, sub, todo⟩ := ih ok (.cons ready.1 ready.2 order) known valid
      (fun t h => next t (List.mem_cons_of_mem _ h))
      (fun x h => started x (List.mem_cons_of_mem _ h))
    refine ⟨ord, all, fun _ h => sub (List.mem_cons_of_mem _ h), fun t h => ?_⟩
    rcases List.mem_cons.mp h with rfl | m
    · exact sub List.mem_cons_self
    · exact todo _ m
  | case6 _ _ _ _ bad => rw [walk, ite_eq_right bad] at ok; contradiction

theorem edges (ordered : Ordered imports files) :
    ∀ f ∈ files, ∀ xs ∈ imports f,
      ∃ x ∈ files, xs = [x] ∧ files.idxOf f < files.idxOf x := by
  induction ordered with
  | nil => simp
  | @cons head tail fresh ready _ ih =>
    intro f m xs h
    rcases List.mem_cons.mp m with rfl | mem
    · obtain ⟨x, xm, eq⟩ := ready _ h
      have ne : f ≠ x := fun e => fresh (e.symm ▸ xm)
      exact ⟨x, List.mem_cons_of_mem _ xm, eq, by simp [List.idxOf_cons, ne]⟩
    · obtain ⟨x, xm, eq, lt⟩ := ih _ mem _ h
      have ne : head ≠ x := fun e => fresh (e.symm ▸ xm)
      have nf : head ≠ f := fun e => fresh (e.symm ▸ mem)
      exact ⟨x, List.mem_cons_of_mem _ xm, eq, by simpa [List.idxOf_cons, ne, nf]⟩

theorem exact_load (ok : load imports manifest root = some files) :
    Ordered imports files ∧ files ⊆ manifest ∧ ∀ f, f ∈ files ↔ Loaded imports root f := by
  obtain ⟨order, all, _, pending⟩ := walk_valid imports root manifest.eraseDups [] [.visit root] ok
    .nil (manifest := manifest) (by simp [List.subset_def]) (by simp)
    (by simp [Task.file, Loaded.start]) (by simp)
  refine ⟨order, fun _ m => (all _ m).2, fun f => ⟨fun m => (all f m).1, ?_⟩⟩
  intro h
  induction h with
  | start => exact pending _ List.mem_cons_self
  | child _ edge ih =>
    obtain ⟨x, m, eq, _⟩ := edges imports order _ ih _ edge
    exact (List.cons.inj eq).1.symm ▸ m

/-- Every nonempty path from a reachable file moves strictly forward
in the returned list, so a reachable cycle cannot pass discovery. -/
theorem acyclic (ok : load imports manifest root = some files) {f : File}
    (reached : Loaded imports root f) :
    ¬ Relation.TransGen (fun a b => [b] ∈ imports a) f f := by
  obtain ⟨order, _, exactFiles⟩ := exact_load imports root ok
  have step : ∀ a ∈ files, ∀ b, [b] ∈ imports a → b ∈ files ∧ files.idxOf a < files.idxOf b := by
    intro a m b edge
    obtain ⟨x, hx, eq, lt⟩ := edges imports order _ m _ edge
    cases eq
    exact ⟨hx, lt⟩
  have path : ∀ b, Relation.TransGen (fun a b => [b] ∈ imports a) f b →
      b ∈ files ∧ files.idxOf f < files.idxOf b := by
    intro b p
    induction p with
    | single e => exact step f ((exactFiles f).mpr reached) _ e
    | tail _ e ih =>
      have next := step _ ih.1 _ e
      exact ⟨next.1, Nat.lt_trans ih.2 next.2⟩
  exact fun cycle => Nat.lt_irrefl _ (path f cycle).2

/-- A trace accepted by the previous checker and a successful discovery
give identical visibility, regardless of file or edge order. -/
theorem agrees {n : Nat} {Key α : Type} (owner : Roles.Impl → File) (σ : Assignment n Key α)
    {other : List File} {trace : List (File × File)}
    (ok : load imports manifest root = some files)
    (checked : check imports root trace = some other) :
    restrict owner σ files = restrict owner σ other := by
  have same : ∀ i, decide (owner i ∈ files) = decide (owner i ∈ other) := by
    intro i
    simp only [decide_eq_decide, (exact_load imports root ok).2.2,
      (exact_files imports root checked).1]
  simp only [restrict, same]

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
variable (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
  (src : Source n Key Atom)

def infer (snapshot : List File) : Option (List File × Artifact δ Γ α) :=
  match load imports snapshot root with
  | none => none
  | some loaded => (QualifiedExecution.infer δ p Γ ctx src).map (fun out => (loaded, out))

theorem sound (owner : Roles.Impl → File) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : infer imports root δ p Γ ctx src manifest = some (files, out))
    (typed : Instance δ (scheme δ Γ out) (restrict owner σ files) c)
    (inputs : EnvRel δ p Γ ctx (restrict owner σ files) env) :
    SafePrefix δ p Γ out (restrict owner σ files) c env depth ∧
    (files ⊆ manifest ∧ ∀ f, f ∈ files ↔ Loaded imports root f) ∧
    (∀ f ∈ files, ∀ xs ∈ imports f,
      ∃ x ∈ files, xs = [x] ∧ files.idxOf f < files.idxOf x) ∧
    ∀ g, Reachable δ (restrict owner σ files) src.requires g →
      ∃ i, Roles.candidates (scope δ (restrict owner σ files)).cores g = [i] ∧
        Loaded imports root (owner i) ∧ σ.visible i = true := by
  unfold infer at ok
  split at ok
  · contradiction
  · rename_i loaded found
    obtain ⟨actual, inferred, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨ordered, all⟩ := exact_load imports root found
    obtain ⟨safe, visible⟩ := sound_of_exact imports root owner σ δ p Γ ctx src out c env depth
      all.2 valid inferred typed inputs
    exact ⟨safe, all, edges imports ordered, visible⟩

end Yulang.UnifiedInference.QualifiedExecution.Files.Discovery
