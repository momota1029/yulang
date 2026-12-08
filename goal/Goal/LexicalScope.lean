import Goal.LexicalWitness
import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LexicalScope

open Lexical

/-- Scope only: this does not assert type inhabitation, absence of recursive
constraints, or success of the constructive witness check. -/
def Scoped (ambient depth : Nat) : Expr → Prop
  | .var i => i < depth + ambient
  | .lit _ => True
  | .lam body => Scoped ambient (depth+1) body
  | .app fn arg => Scoped ambient depth fn ∧ Scoped ambient depth arg
  | _ => False

theorem emits_when_scoped (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank) (expr : Expr) :
    ∀ depth start,
      Scoped env.locals.length depth expr → start + slots bank expr ≤ n →
      ∃ pack, emit env.locals bank n depth start expr = some pack := by
  apply Expr.rec (motive_1 := fun e =>
    ∀ depth start, Scoped env.locals.length depth e → start + slots bank e ≤ n →
      ∃ pack, emit env.locals bank n depth start e = some pack)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro value _ _ _ _
    exact ⟨_,rfl⟩
  case var =>
    intro i depth start h fit
    have scope : i < depth + env.locals.length := h
    have room : start + max 1 bank ≤ n := fit
    by_cases localUse : i < depth
    · have startFits : start < n := by
        have one : 1 ≤ max 1 bank := Nat.le_max_left _ _
        omega
      exact ⟨⟨.param ⟨start,startFits⟩,[],[(i,.param ⟨start,startFits⟩)]⟩,
        by simp [emit, localUse,startFits]⟩
    · have loc : i-depth < env.locals.length := by omega
      let sig := env.locals[i-depth]
      have position : env.locals[i-depth]? = some sig := List.getElem?_eq_getElem loc
      have wide := bankEnough sig (List.mem_of_getElem? position)
      have bankLe : bank ≤ max 1 bank := Nat.le_max_right _ _
      have startFits : start + sig.parameters ≤ n := by omega
      exact ⟨⟨renamedSignature sig start startFits,[],[]⟩,by simp [emit,localUse,position,startFits]⟩
  case lam =>
    intro body ih depth start h fit
    obtain ⟨pack,done⟩ := ih (depth+1) start h fit
    exact ⟨⟨.arrow (meet (here pack.needs)) pack.body,pack.bounds,outer pack.needs⟩,
      by simp [emit,done]⟩
  case app =>
    intro fn arg fIH aIH depth start h fit
    have bounds : start+ (2+slots bank fn+slots bank arg) ≤ n := fit
    have fresh : start+1<n := by omega
    have pair : Scoped env.locals.length depth fn ∧ Scoped env.locals.length depth arg := h
    obtain ⟨f,emitted⟩ := fIH depth (start+2) pair.1 (by omega)
    let input : Fin n := ⟨start,by omega⟩
    let output : Fin n := ⟨start+1,fresh⟩
    cases mode : localIndex depth arg with
    | some index => exact ⟨call f input output [] [(index,.param input)],
      by simp [emit,fresh,emitted,mode,input,output]⟩
    | none =>
      obtain ⟨a,found⟩ := aIH depth (start+2+slots bank fn) pair.2 (by omega)
      exact ⟨call f input output (.accepts a.body (.param input) :: a.bounds) a.needs,
        by simp [emit,fresh,emitted,mode,found,input,output]⟩
  all_goals intros; simp [Scoped] at *

theorem needs_in_scope (env : Env) (bank n : Nat) (expr : Expr) :
    ∀ depth start pack, emit env.locals bank n depth start expr = some pack →
      ∀ pair ∈ pack.needs, pair.1 < depth := by
  apply Expr.rec (motive_1 := fun e =>
    ∀ depth start pack, emit env.locals bank n depth start e = some pack →
      ∀ pair ∈ pack.needs, pair.1 < depth)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro v depth start pack h pair mem
    simp [emit] at h
    subst pack
    simp at mem
  case var =>
    intro i depth start pack h pair mem
    by_cases localUse : i < depth
    · by_cases room : start < n
      · simp [emit,localUse,room] at h
        subst pack
        have one := List.mem_singleton.mp mem
        rw [one]
        exact localUse
      · simp [emit,localUse,room] at h
    · cases found : env.locals[i-depth]? with
      | none => simp [emit,localUse,found] at h
      | some sig =>
        by_cases room : start + sig.parameters ≤ n
        · simp [emit,localUse,found,room] at h
          subst pack
          simp at mem
        · simp [emit,localUse,found,room] at h
  case lam =>
    intro e ih depth start pack h pair mem
    cases done : emit env.locals bank n (depth+1) start e with
    | none => simp [emit,done] at h
    | some prior =>
      simp [emit,done] at h
      subst pack
      obtain ⟨origin, used, moved⟩ := List.mem_filterMap.mp mem
      obtain ⟨i,d⟩ := origin
      have originScope := ih (depth+1) start prior done (i,d) used
      cases i with
      | zero => simp at moved
      | succ i =>
        have equal : (i,d) = pair := Option.some.inj moved
        subst pair
        change i < depth
        change i+1 < depth+1 at originScope
        omega
  case app =>
    intro fn arg fIH aIH depth start pack h pair mem
    by_cases room : start+1<n
    · cases found : emit env.locals bank n depth (start+2) fn with
      | none => simp [emit,room,found] at h
      | some fp =>
        cases mode : localIndex depth arg with
        | some i =>
          simp [emit,room,found,mode] at h
          subst pack
          rcases List.mem_cons.mp mem with first | other
          · rw [first]
            exact (localIndex_spec mode).2
          · exact fIH depth (start+2) fp found pair other
        | none =>
          cases taken : emit env.locals bank n depth (start+2+slots bank fn) arg with
          | none => simp [emit,room,found,mode,taken] at h
          | some ap =>
            simp [emit,room,found,mode,taken] at h
            subst pack
            rcases List.mem_append.mp mem with argMem | fnMem
            · exact aIH depth (start+2+slots bank fn) ap taken pair argMem
            · exact fIH depth (start+2) fp found pair fnMem
    · simp [emit,room] at h
  all_goals intros; simp [emit] at *

/-- At the source-computed capacity, every in-scope phrase in the lexical
fragment generates a closed packet. No search-depth premise is required. -/
theorem generate_of_scoped (env : Env) (expr : Expr)
    (scope : Scoped env.locals.length 0 expr) : ∃ scheme, generate env expr = some scheme := by
  let bank := Intro.signatureCapacity env.locals
  let n := slots bank expr
  obtain ⟨pack,done⟩ := emits_when_scoped env bank n Intro.le_signatureCapacity expr 0 0 scope
    (by simp [n])
  have empty : pack.needs = [] := by
    cases same : pack.needs with
    | nil => rfl
    | cons head tail =>
      have used : head ∈ pack.needs := by simp [same]
      exact False.elim (Nat.not_lt_zero _ (needs_in_scope env bank n expr 0 0 pack done _ used))
  refine ⟨⟨n,pack.bounds,pack.body⟩,?_⟩
  change (match emit env.locals bank n 0 0 expr with
      | some out => if out.needs.isEmpty then some (⟨n,out.bounds,out.body⟩ : Scheme) else none
      | none => none) = some ⟨n,pack.bounds,pack.body⟩
  simp [done,empty]

end Yulang.Goal.LexicalScope
