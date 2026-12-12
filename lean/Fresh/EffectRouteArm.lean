import Fresh.EffectRoute

/-! Check every installed arm, including shadowed and unused arms.
    The selection theorem does not assume a type for the instance
    chosen at a particular call. -/
namespace Fresh.Effect.Route
open Interval ArmScope
variable {h : Nat} {β : Type}

theorem First.member {o : Mark h} {s : Stack h β} {f t} (hit : First o s f t) :
    f ∈ s ∧ o = f.target ∧ ∀ g ∈ t, g ∈ s := by
  induction hit with
  | @hit f s eq =>
    refine ⟨.head _,eq,?_⟩
    cases e : f.mode
    · simp only [Frame.resume,e]; exact fun _ m => .tail _ m
    · simp [Frame.resume,e]
  | skip _ _ ih =>
    refine ⟨.tail _ ih.1,ih.2.1,?_⟩
    intro g mem
    exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (ih.2.2 g))

def check (s : Stack h Arm) (v : Center.Declarations) :=
  s.all fun f => f.arm.check v

theorem check_exact (s : Stack h Arm) (v) :
    check s v = true ↔ ∀ f ∈ s, f.arm.Valid v := by
  simp only [check,List.all_eq_true,Arm.check_exact]

theorem selected {s : Stack h Arm} {o f t v} (checked : check s v = true)
    (hit : pick o s = some (f,t)) :
    f.target = o ∧ f.arm.types.Independent f.arm.outer ∧
      (∀ ρ, f.arm.At v ρ) ∧ check t v = true := by
  obtain ⟨mem,eq,sub⟩ := ((pick_exact ..).mp hit).member
  have all := (check_exact ..).mp checked
  exact ⟨eq.symm,(all _ mem).1,(all _ mem).2,(check_exact ..).mpr fun g m => all g (sub g m)⟩

def Frame.map (f : Frame h β) (g : β → γ) : Frame h γ := ⟨f.target,f.mode,g f.arm⟩

theorem map_pick (s : Stack h β) (o) (g : β → γ) :
    pick o (s.map (·.map g)) =
      (pick o s).map (fun (f,t) => (f.map g,t.map (·.map g))) := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    simp only [List.map_cons,pick,show (f.map g).target = f.target from rfl,ih]
    by_cases eq : o = f.target
    · simp only [eq,ite_true,Option.map_some,Frame.resume]
      cases e : f.mode <;> simp [Frame.map,e]
    · simp [eq,Function.comp_def]

def iteration (m : Nat) := Arm.twice (Twice.Arm.iterate m).body

theorem iteration_checked (s : Stack h Nat) (v) :
    check (s.map (·.map iteration)) v = true := by
  simp only [check,List.all_eq_true,List.forall_mem_map,Frame.map,iteration,Arm.compatible]
  exact fun _ _ => rfl

end Fresh.Effect.Route
