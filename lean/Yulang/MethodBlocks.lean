import Yulang.LinkedMembers
import Yulang.WithScope

/-! §6. An impl may bind intermediate computations under a method lambda.
Embedding a source block in a term preserves the code of every binding.
Only the suffix sees a new local, including when linking companion names. -/
namespace Yulang.UnifiedInference

open FieldInference (Term Layout Program Compiles Emits shapes)
open OperationalTyping (Expr Env)
open PartialEvaluation (Result)
variable {n : Nat} {Key Atom : Type}

namespace FieldInference.Program

def inside : Program n Key Atom → Term n Key Atom
  | .last t => t
  | .bind x xs => .letE x xs.inside

variable (δ : FieldInference.Decls n Key Atom) {Γ : List Layout} {l : Layout}
  {src : Program n Key Atom} {b : Block n Key Atom (shapes Γ) l.shape}

theorem emits (h : Compiles δ Γ src l b) : Emits δ Γ src.inside l (code b) := by
  induction h with
  | last e => exact e
  | bind rhs _ ih => exact .letE rhs ih

theorem exact_inside (src : Program n Key Atom) (Γ : List Layout)
    (l : Layout) (e : Expr n Key Atom (shapes Γ) l.shape) :
    Emits δ Γ src.inside l e ↔ ∃ block, Compiles δ Γ src l block ∧ code block = e := by
  refine ⟨?_, fun ⟨_, h, eq⟩ => eq ▸ emits δ h⟩
  induction src generalizing Γ l with
  | last t => exact fun h => ⟨.last e, .last h, rfl⟩
  | bind x xs ih =>
    intro h
    simp only [inside] at h
    cases h with
    | letE lhs body =>
      obtain ⟨rest, ok, eq⟩ := (ih _ _ _ body)
      cases eq
      exact ⟨_, .bind lhs ok, rfl⟩

theorem link (d : CompanionInference.Decls n Key Atom) (names : List CompanionInference.Name)
    (depth : Nat) (src : Program n Key Atom) :
    CompanionInference.link d names depth src.inside =
      (CompanionInference.entry d names depth src).map inside := by
  induction src generalizing depth with
  | last t => simp [inside, CompanionInference.entry, Function.comp_def]
  | bind x xs ih =>
    simp only [inside, CompanionInference.link, CompanionInference.entry, ih]
    cases CompanionInference.link d names depth x <;>
      cases CompanionInference.entry d names (depth+1) xs <;> rfl


/-- The two executable paths agree on rejection as well as on both the
layout and the complete code. The proof does not compare constraint
representations at potentially generalizable top-level bindings. -/
theorem elaborate_inside (src : Program n Key Atom) (Γ : List Layout) :
    (elaborate δ Γ src.inside).map (fun v => (⟨v.layout, v.expr⟩ :
      Σ a : Layout, Expr n Key Atom (shapes Γ) a.shape)) =
    (lower δ Γ src).map (fun v => ⟨v.layout, code v.block⟩) := by
  induction src generalizing Γ with
  | last t =>
    simp only [inside, lower]
    cases elaborate δ Γ t <;> rfl
  | bind t ts ih =>
    rw [inside, elaborate, lower]
    cases head : elaborate δ Γ t with
    | none => rfl
    | some rhs =>
      specialize ih (rhs.layout :: Γ)
      cases a : elaborate δ (rhs.layout :: Γ) ts.inside <;>
        cases b : lower δ (rhs.layout :: Γ) ts <;>
        simp [a, b] at ih ⊢
      rename_i u v
      rcases u with ⟨l,e,_⟩
      rcases v with ⟨k,block,_⟩
      simp at ih
      obtain ⟨rfl, eq⟩ := ih
      cases eq
      exact ⟨rfl, HEq.rfl⟩

open OperationPackets (Interface BlockTyping Typing erase Protocol compile Related compile_exact)
open InfiniteOperationalCorrespondence (CoreComp CoreBinding)

private theorem head_value (t : RecursiveEffects.Expr Key Key (Fin n))
    (h : nonexpansive (.head []) t = true) : t.isValue = true := by
  have aux (x : Bool) (ok : (if x then some 0 else (none : Option Nat)).isSome = true) : x = true := by
    cases x <;> simp_all
  cases t <;> first | rfl | contradiction | exact aux _ h

theorem placed_typing (api : Interface n Key Atom) (h : Compiles δ Γ src l b)
    (bs : List (CoreBinding n Key)) (c : CoreComp n Key)
    (typed : BlockTyping api b bs c) : Typing api bs (erase api.describe (code b)) c := by
  induction h generalizing bs c with
  | last => exact typed
  | bind _ _ ih =>
    simp only [code, erase]
    rw [BlockTyping] at typed
    split at typed
    · rename_i isVal
      obtain ⟨⟨_, rhs⟩, body⟩ := typed
      exact .letValue (head_value _ isVal) rhs (ih _ _ body)
    · obtain ⟨_, _, rhs, body, cap⟩ := typed
      exact .letComputed rhs (ih _ _ body) cap

theorem preserves_instances [DecidableEq Key] {α : Type}
    (api : Protocol Key Atom α) (ctx : RecursiveEffects.SchemeEnv Key (Fin n) α)
    (ρ : α → CoreComp n Key) (bs : List (CoreBinding n Key)) (c : CoreComp n Key)
    (related : Related (api.eval ρ) ρ ctx bs) (h : Compiles δ Γ src l b)
    (typed : Instance (compile api ctx b) ρ c) :
    Instance (compile api ctx (.last (code b))) ρ c := by
  apply (compile_exact _ _ _ _ _ _ related).mpr
  exact placed_typing δ _ h _ _ ((compile_exact _ _ _ _ _ _ related).mp typed)

end FieldInference.Program

namespace MethodBlocks

open OperationPackets (Interface Typing erase Protocol compile Related compile_exact)
open InfiniteOperationalCorrespondence (CoreComp CoreBinding)
open OperationalTyping (Shape)

variable {key : Key} {Γ : List Shape} {s : Shape} {block : Block n Key Atom Γ s}

/-- An immediate operation in an initializer at any position. A handler
around the operation would be a different initializer. -/
inductive Sends (key : Key) : {Γ : List Shape} → {s : Shape} → Block n Key Atom Γ s → Prop where
  | here : Sends key (.bind stages (.request key payload) rest)
  | later : Sends key rest → Sends key (.bind stages rhs rest)

theorem required (api : Interface n Key Atom) (sent : Sends key block)
    (bs : List (CoreBinding n Key)) (c : CoreComp n Key)
    (typed : Typing api bs (erase api.describe (code block)) c) : c.2 (Directed.raw key) := by
  induction sent generalizing bs c with
  | here =>
    simp only [code, erase] at typed
    cases typed with
    | letValue value => contradiction
    | letComputed rhs _ le =>
      cases rhs with
      | request _ _ row => exact le.2 _ (Or.inl (row _ (Or.inr (.inl rfl))))
  | later _ ih =>
    simp only [code, erase] at typed
    cases typed with
    | letValue _ _ body => exact ih _ _ body
    | letComputed _ body le => exact le.2 _ (Or.inr (ih _ _ body))

theorem instance_row [DecidableEq Key] {α : Type}
    (api : Protocol Key Atom α) (ctx : RecursiveEffects.SchemeEnv Key (Fin n) α)
    (ρ : α → CoreComp n Key) (bs : List (CoreBinding n Key)) (c : CoreComp n Key)
    (related : Related (api.eval ρ) ρ ctx bs) (sent : Sends key block)
    (typed : Instance (compile api ctx (.last (code block))) ρ c) :
    c.2 (Directed.raw key) :=
  required _ sent bs c ((compile_exact _ _ _ _ _ _ related).mp typed)

end MethodBlocks
end Yulang.UnifiedInference
