import Fresh.IntervalWhereSolver

/-! Fresh nominal heads as universally quantified parameters.
    Replacing an entire fresh application is monotone for every variance.
    A problem's own constructors are all below the chosen length. -/
namespace Fresh.Interval.Universal
open Named (Term Value eval)
open Center (Declarations Le)

def limit : Term → Nat
  | .app k t => max (k.utf8ByteSize + 1) (limit t)
  | .arr a b => max (limit a) (limit b)
  | _ => 0

def fresh : Nat → String
  | 0 => ""
  | n+1 => fresh n ++ "X"

theorem fresh_size (n) : (fresh n).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fresh,String.utf8ByteSize_append,ih]; rfl

def marker (n i : Nat) := fresh (n+i)

def rigid (n i : Nat) : Value := .app (marker n i) .any

def replace (n : Nat) (ρ : Named.Env) : Value → Value
  | .var i => i.elim
  | .any => .any
  | .atom b => .atom b
  | .app k a =>
    if k.utf8ByteSize < n then .app k (replace n ρ a) else ρ (k.utf8ByteSize - n)
  | .arr a b => .arr (replace n ρ a) (replace n ρ b)

theorem replace_rigid (n ρ i) : replace n ρ (rigid n i) = ρ i := by
  simp [replace,rigid,marker,fresh_size,Nat.not_lt_of_ge (Nat.le_add_right n i)]

theorem replace_mono {d : Declarations} {a b : Value} (le : Le d a b) (n ρ) :
    Le d (replace n ρ a) (replace n ρ b) := by
  cases a <;> cases b <;> simp only [Le] at le
  all_goals try contradiction
  all_goals try exact show Le _ _ .any from by simp [Le]
  · subst_vars; exact Center.refl _ _
  · rename_i k a l b
    obtain ⟨rfl,h⟩ := le
    rw [replace,replace]
    split
    · simp only [Le,true_and]
      cases e : d k <;> simp only [e] at h ⊢
      · exact replace_mono h n ρ
      · exact replace_mono h n ρ
      · rw [h]
    · exact Center.refl _ _
  · simp only [replace,Le]
    exact ⟨replace_mono le.1 _ _,replace_mono le.2 _ _⟩
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; simp_all only [Named.Tree.app.sizeOf_spec,Named.Tree.arr.sizeOf_spec] <;> omega

theorem replace_eval {n t} (h : limit t ≤ n) (ρ σ) :
    replace n ρ (eval σ t) = eval (replace n ρ ∘ σ) t := by
  induction t with
  | app k t ih =>
    obtain ⟨l,r⟩ := Nat.max_le.mp h
    rw [eval,replace,ite_eq_left (show k.utf8ByteSize < n from l),ih r,eval]
  | arr a b ha hb =>
    obtain ⟨l,r⟩ := Nat.max_le.mp h
    rw [eval,replace,ha l,hb r,eval]
  | _ => rfl

open Scc.Constrained (vars vars_exact)

def edges (cs : Center.System) := cs.flatMap Center.expand

def support (cs) := (edges cs).flatMap (fun e => vars e.1 ++ vars e.2)

def bound (cs) := ((edges cs).map fun e => max (limit e.1) (limit e.2)).sum

theorem edges_exact (d cs σ) :
    Center.Satisfies d cs σ ↔ ∀ e ∈ edges cs, Le d (eval σ e.1) (eval σ e.2) := by
  constructor
  · intro h e m
    obtain ⟨c,mem,hc⟩ := List.mem_flatMap.mp m
    exact (Center.expand_exact _ _ _).mpr (h c mem) _ hc
  · exact fun h c m => (Center.expand_exact _ _ _).mp fun _ mem =>
      h _ (List.mem_flatMap.mpr ⟨c,m,mem⟩)

theorem transport {d cs σ τ} (h : Center.Satisfies d cs σ)
    (eq : ∀ i ∈ support cs, σ i = τ i) : Center.Satisfies d cs τ := by
  rw [edges_exact] at h ⊢
  intro e m
  have sub (i) (mi : i ∈ vars e.1 ++ vars e.2) :=
    eq i (List.mem_flatMap.mpr ⟨e,m,mi⟩)
  obtain ⟨l,r⟩ := List.forall_mem_append.mp sub
  rw [← vars_exact _ l,← vars_exact _ r]
  exact h e m

theorem instantiate {d cs σ} (h : Center.Satisfies d cs σ) (ρ) :
    Center.Satisfies d cs (replace (bound cs) ρ ∘ σ) := by
  rw [edges_exact] at h ⊢
  intro e m
  have le : max (limit e.1) (limit e.2) ≤ bound cs :=
    by
      have mem : max (limit e.1) (limit e.2) ∈ ((edges cs).map fun p => max (limit p.1) (limit p.2)) :=
        List.mem_map_of_mem m
      obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
      rw [bound,eq,List.sum_append,List.sum_cons]
      omega
  obtain ⟨l,r⟩ := Nat.max_le.mp le
  rw [← replace_eval l,← replace_eval r]
  exact replace_mono (h e m) _ _

end Fresh.Interval.Universal
