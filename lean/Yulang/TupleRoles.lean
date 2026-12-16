import Yulang.SharedDictionaries

/-! A tuple tail is a sequence of types. The empty and nonempty cases
are disjoint. A payload may itself be a tuple, without being flattened.
The representation below is internal to matching, not a surface syntax. -/
namespace Yulang.UnifiedInference.QualifiedExecution.TupleRoles

open Roles
open DictionaryParameters

structure Family where
  role : Nat
  wrapper : Nat
  tuple : Nat
  format : Nat
  decl : Nat

variable (d : Family)

def cons (a b : Term) : Term := .app d.tuple [a,b]

def tuple : List Term → Term
  | [] => .app d.tuple []
  | a :: rest => cons d a (tuple rest)

def TupleKind (t : Term) := ∃ xs, tuple d xs = t

theorem kind_cons (a b : Term) : TupleKind d (cons d a b) ↔ TupleKind d b := by
  constructor
  · rintro ⟨_ | ⟨x,xs⟩, h⟩
    · cases h
    · simp only [tuple, cons, Term.app.injEq, List.cons.injEq] at h
      exact ⟨xs,h.2.2.1⟩
  · rintro ⟨xs,rfl⟩
    exact ⟨a :: xs,rfl⟩

theorem kind_cases (t : Term) : TupleKind d t ↔
    t = tuple d [] ∨ ∃ a b, t = cons d a b ∧ TupleKind d b := by
  constructor
  · rintro ⟨xs,rfl⟩
    cases xs with
    | nil => exact .inl rfl
    | cons a xs => exact .inr ⟨a,tuple d xs,rfl,xs,rfl⟩
  · rintro (rfl | ⟨a,b,rfl,h⟩)
    · exact ⟨[],rfl⟩
    · exact (kind_cons ..).mpr h

theorem tuple_injective (xs ys : List Term) (h : tuple d xs = tuple d ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [tuple, cons]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [tuple, cons, Term.app.injEq, List.cons.injEq] at h
      rw [h.2.1, ih ys h.2.2.1]

def draw (x : Term) : Goal := ⟨d.role, [x,.app d.format []]⟩

def paragraph (t : Term) : Goal := draw d (.app d.wrapper [t])

def rule : Impl :=
  ⟨d.role, (paragraph d (cons d (.var 0) (.var 1))).args,
    [draw d (.var 0), paragraph d (.var 1)], d.decl⟩

theorem decreasing : (rule d).WellFormed := by
  intro c h
  simp only [rule, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;>
    simp [rule, draw, paragraph, cons, argsSize, Term.size, argsOccurrences, Term.occurrences] <;>
    intro v <;> split <;> split <;> omega

def assignPair (x t : Term) : Subst := fun i => if i = 0 then x else t

theorem matches_cons (x t : Term) :
    Matches (rule d) (paragraph d (cons d x t)) :=
  ⟨rfl, assignPair x t, rfl⟩

theorem misses_empty : ¬Matches (rule d) (paragraph d (tuple d [])) := by
  rintro ⟨_,s,h⟩
  cases h

/-- A visible, structurally decreasing rule is insufficient on its own.
The resolver must also check head uniqueness and both children. -/
theorem resolve_step (is : List Impl) (wf : WellFormed is) (visible : rule d ∈ is)
    (x t : Term) :
    resolve is wf (paragraph d (cons d x t)) = .resolved ↔
      candidates is (paragraph d (cons d x t)) = [rule d] ∧
      resolve is wf (draw d x) = .resolved ∧ resolve is wf (paragraph d t) = .resolved := by
  let goal := paragraph d (cons d x t)
  have present : rule d ∈ candidates is goal := mem_candidates.mpr ⟨visible,matches_cons d x t⟩
  have first := matched_constraint (g := goal) (decreasing d) (assignPair x t) rfl
    (c := draw d (.var 0)) (.head _)
  have rest := matched_constraint (g := goal) (decreasing d) (assignPair x t) rfl
    (c := paragraph d (.var 1)) (.tail _ (.head _))
  rw [resolve_resolved_iff]
  constructor
  · rintro ⟨i,sel,all⟩
    have eq : rule d = i := List.mem_singleton.mp (sel ▸ present)
    subst i
    have a := all _ (.head _)
    have b := all _ (.tail _ (.head _))
    rw [first] at a
    rw [rest] at b
    exact ⟨sel,a,b⟩
  · rintro ⟨sel,a,b⟩
    refine ⟨_,sel,fun c h => ?_⟩
    change c ∈ [draw d (.var 0), paragraph d (.var 1)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [first]; exact a
    · rw [rest]; exact b


def Unambiguous (is : List Impl) : List Term → Prop
  | [] => True
  | x :: xs => candidates is (paragraph d (cons d x (tuple d xs))) = [rule d] ∧
      Unambiguous is xs

theorem resolve_tuple (is : List Impl) (wf : WellFormed is) (visible : rule d ∈ is)
    (xs : List Term) :
    resolve is wf (paragraph d (tuple d xs)) = .resolved ↔
      Unambiguous d is xs ∧ (∀ x ∈ xs, resolve is wf (draw d x) = .resolved) ∧
      resolve is wf (paragraph d (tuple d [])) = .resolved := by
  induction xs with
  | nil => simp [Unambiguous]
  | cons x xs ih =>
    rw [tuple.eq_2 d x xs, resolve_step d is wf visible, ih, Unambiguous, List.forall_mem_cons]
    simp only [and_assoc, and_left_comm, and_comm]


variable {n : Nat} {Key Atom α : Type}
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

theorem child_goals (x t : Term)
    (unique : candidates (scope δ σ).cores (paragraph d (cons d x t)) = [rule d]) :
    children δ σ (paragraph d (cons d x t)) = [draw d x,paragraph d t] := by
  let g := paragraph d (cons d x t)
  have first := matched_constraint (g := g) (decreasing d) (assignPair x t) rfl
    (c := draw d (.var 0)) (.head _)
  have rest := matched_constraint (g := g) (decreasing d) (assignPair x t) rfl
    (c := paragraph d (.var 1)) (.tail _ (.head _))
  unfold children
  rw [unique]
  let θ := matchingSubst (rule d).head g.args
  change [Goal.subst θ (draw d (.var 0)), Goal.subst θ (paragraph d (.var 1))] = _
  unfold θ
  rw [first,rest]
  rfl

theorem reachable (roots : List Goal) (xs : List Term)
    (reach : Reachable δ σ roots (paragraph d (tuple d xs)))
    (unique : Unambiguous d (scope δ σ).cores xs) :
    (∀ x ∈ xs, Reachable δ σ roots (draw d x)) ∧
    Reachable δ σ roots (paragraph d (tuple d [])) := by
  induction xs with
  | nil => exact ⟨by simp,reach⟩
  | cons x xs ih =>
    obtain ⟨sel,rest⟩ := unique
    have kids := child_goals d δ σ x (tuple d xs) sel
    rw [tuple.eq_2 d x xs] at reach
    obtain ⟨hs,base⟩ := ih (.child reach (by rw [kids]; simp)) rest
    rw [List.forall_mem_cons]
    exact ⟨⟨.child reach (by rw [kids]; simp),hs⟩,base⟩


/-- In the qualified core the selected implementations for the individual
elements and the empty case have their own associated outputs and rows. -/
theorem sound [DecidableEq Key] (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (xs : List Term) (visible : rule d ∈ (scope δ σ).cores)
    (reach : Reachable δ σ src.requires (paragraph d (tuple d xs)))
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧ Unambiguous d (scope δ σ).cores xs ∧
    (∀ x ∈ xs, Resolved δ σ (draw d x)) ∧ Resolved δ σ (paragraph d (tuple d [])) := by
  obtain ⟨safe,resolved,_⟩ := QualifiedExecution.sound δ p Γ ctx src out σ c env depth
    valid ok typed inputs
  have wf := DictionaryParameters.decreasing δ σ
  have root := (RoleConstraints.resolve_exact _ wf _).mpr (resolved _ reach).1
  have unique := ((resolve_tuple d _ wf visible xs).mp root).1
  obtain ⟨elems,base⟩ := reachable d δ σ src.requires xs reach unique
  exact ⟨safe,unique,fun x h => resolved _ (elems x h),resolved _ base⟩

end Yulang.UnifiedInference.QualifiedExecution.TupleRoles
