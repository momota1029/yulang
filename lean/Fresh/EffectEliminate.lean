import Fresh.EffectParametric

/-! Compile the universally quantified part of a signature to ordinary
    interval constraints. The same free centers occur on both sides. -/
namespace Fresh.Effect.Parametric
open Interval
open Named (Term Value eval)
open Center (Meaning System)

def plug (i : Nat) (b : Base) (t : Term) :=
  Universal.subst (fun j => if j = i then .atom b else .var j) t

theorem plug_eval (ρ i b t) : eval ρ (plug i b t) = eval (vary ρ i (.atom b)) t := by
  induction t with
  | var j => by_cases e : j = i <;> simp [plug,Universal.subst,eval,vary,e]
  | any | atom => rfl
  | app _ _ ih => exact congrArg _ ih
  | arr _ _ l h => simp only [plug,Universal.subst,eval] at *; rw [l,h]

def instanceAt (i : Nat) (b : Base) (cs : System) : System :=
  (cs.flatMap Center.expand).map fun e => .le (plug i b e.1) (plug i b e.2)

theorem instance_exact (v ρ i b cs) :
    Center.Satisfies v (instanceAt i b cs) ρ ↔ Center.Satisfies v cs (vary ρ i (.atom b)) := by
  simp only [instanceAt,Center.Satisfies,List.forall_mem_map,List.forall_mem_flatMap,Meaning,plug_eval]
  exact forall_congr' fun _ => forall_congr' fun _ => Center.expand_exact ..

def eliminate (i : Nat) (cs : System) :=
  instanceAt i .int cs ++ instanceAt i .str cs

theorem eliminate_exact (v ρ i cs) :
    Center.Satisfies v (eliminate i cs) ρ ↔ ∀ x, Center.Satisfies v cs (vary ρ i x) := by
  rw [eliminate,show ∀ a b, Center.Satisfies v (a ++ b) ρ ↔ Center.Satisfies v a ρ ∧ Center.Satisfies v b ρ
    from fun _ _ => List.forall_mem_append,instance_exact,instance_exact]
  constructor
  · rintro ⟨l,r⟩ x c mem
    apply (Center.expand_exact ..).mp
    intro e h
    exact (two v ρ i e.1 e.2).mp ⟨(Center.expand_exact ..).mpr (l c mem) e h,
      (Center.expand_exact ..).mpr (r c mem) e h⟩ x
  · exact fun all => ⟨all _,all _⟩

theorem uniform (v ρ i cs y) :
    Center.Satisfies v (eliminate i cs) (vary ρ i y) ↔ Center.Satisfies v (eliminate i cs) ρ := by
  have eq (x) : vary (vary ρ i y) i x = vary ρ i x := by
    funext j
    by_cases e : j = i <;> simp [vary,e]
  simp only [eliminate_exact,eq]

theorem solve_exact (v i cs base) :
    (∃ out, Center.infer v (eliminate i cs ++ base) = some out) ↔
    ∃ ρ, (∀ x, Center.Satisfies v cs (vary ρ i x)) ∧ Center.Satisfies v base ρ := by
  rw [Center.infer_exact]
  apply exists_congr
  intro ρ
  rw [← eliminate_exact]
  exact List.forall_mem_append

end Fresh.Effect.Parametric
