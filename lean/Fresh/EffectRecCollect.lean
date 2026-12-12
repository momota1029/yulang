import Fresh.EffectRecTarget

/-! A terminal projection has a finite, principal structural lower
    bound even when the action graph contains infinitely many paths.
    The terminal check is essential: nested tags must not disappear. -/
namespace Fresh.Effect.Branch.Regular.Structural
variable {N : Type} {n : Nat}

def join : List (Ground n) → Ground n
  | [] => .bottom
  | t :: ts => .union t (join ts)

theorem join_exact (ts : List (Ground n)) (b) :
    Subtype (join ts) b ↔ ∀ t ∈ ts, Subtype t b := by
  induction ts with
  | nil => exact ⟨by simp,fun _ => .bottom _⟩
  | cons t ts ih =>
    rw [join,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨.trans (.unionLeft ..) h,.trans (.unionRight ..) h⟩,
      fun ⟨l,r⟩ => .unionElim l r⟩

variable [DecidableEq N]

def collected (g : Table N (Ground n)) (i : N) : List (Ground n) :=
  (g.filter fun e => decide (e.1 = i)).map (fun e => scalar e.2.symbol)

theorem collected_exact (rs : System N (Ground n)) (i t) :
    t ∈ collected (solve rs) i ↔ ∃ x, Path (solve rs) i x ∧ scalar (symbol x) = t := by
  rw [collected,List.mem_map]
  constructor
  · rintro ⟨⟨j,h⟩,m,rfl⟩
    obtain ⟨e,rfl⟩ := (show (j,h) ∈ solve rs ∧ j = i from
      ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩)
    obtain ⟨x,d⟩ := productive e
    exact ⟨x,path_iff.mpr ⟨_,e,d⟩,congrArg scalar d.symbol_eq⟩
  · rintro ⟨x,p,rfl⟩
    obtain ⟨h,m,d⟩ := path_iff.mp p
    exact ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩,congrArg scalar d.symbol_eq.symm⟩

def collect (g : Table N (Ground n)) (i : N) : Option (Ground n) :=
  if (Target.bare (.top : Ground n)).demand.check g i 0 then some (join (collected g i))
  else none

theorem collect_exact (rs : System N (Ground n)) (i b) :
    (∃ a, collect (solve rs) i = some a ∧ Subtype a b) ↔
      ∀ x, Path (solve rs) i x → (Target.bare b).demand.Allows 0 x := by
  simp only [Target.bare_exact]
  constructor
  · rintro ⟨a,eq,h⟩ x p
    unfold collect at eq
    split at eq
    · rename_i ok
      cases eq
      refine ⟨(Target.bare_exact .. |>.mp ((Demand.check_exact ..).mp ok x p)).1,?_⟩
      exact (join_exact ..).mp h _ ((collected_exact ..).mpr ⟨x,p,rfl⟩)
    · contradiction
  · intro f
    have ok : (Target.bare (.top : Ground n)).demand.check (solve rs) i 0 = true :=
      (Demand.check_exact ..).mpr fun x p =>
        (Target.bare_exact ..).mpr ⟨(f x p).1,.top _⟩
    refine ⟨join (collected (solve rs) i),by simp only [collect,ok,ite_true],(join_exact ..).mpr ?_⟩
    intro t m
    obtain ⟨x,p,rfl⟩ := (collected_exact ..).mp m
    exact (f x p).2

end Fresh.Effect.Branch.Regular.Structural
