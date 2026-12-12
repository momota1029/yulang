import Fresh.EffectOpenRest

/-! Plug open rows into a previously generated plan. This substitution
    is simultaneous and may leave all payload variables unresolved. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure Sub (n : Nat) where
  vals : Nat → Ty := Ty.var
  rows : Nat → Eff n := Eff.var

def Sub.pull (s : Sub n) (a : Assignment n) : Assignment n :=
  ⟨fun i => (s.vals i).read a.vals,fun i => (s.rows i).read a.rows⟩

def Ty.sub (s : Sub n) : Ty → Ty
  | .fixed d => .fixed d
  | .var i => s.vals i
  | .plus x y => .plus (x.sub s) (y.sub s)
  | .tagged t x => .tagged t (x.sub s)
  | .bound p x => .bound p (x.sub s)
  | .miss p x => .miss p (x.sub s)
  | .visible x y => .visible (x.sub s) (y.sub s)

def Eff.sub (s : Sub n) : Eff n → Eff n
  | .fixed xs => .fixed xs
  | .var i => s.rows i
  | .plus x y => .plus (x.sub s) (y.sub s)
  | .without ms x => .without ms (x.sub s)

def Test.sub (s : Sub n) : Test → Test
  | .impossible => .impossible
  | .closed d => .closed (d.sub s)
  | .integer d => .integer (d.sub s)
  | .boolean d => .boolean (d.sub s)

def Plan.sub (p : Plan n) (s : Sub n) : Plan n :=
  ⟨⟨p.out.vals.sub s,p.out.row.sub s⟩,p.tests.map (Test.sub s)⟩

theorem Ty.read_sub (s : Sub n) (a d) :
    (Ty.sub s d).read a.vals = d.read (s.pull a).vals := by
  induction d <;> simp only [sub,read, *] <;> rfl

theorem Eff.read_sub (s : Sub n) (a r) :
    (Eff.sub s r).read a.rows = r.read (s.pull a).rows := by
  induction r <;> simp only [sub,read, *] <;> rfl

theorem Test.check_sub (s : Sub n) (a t) :
    (Test.sub s t).check a.vals = t.check (s.pull a).vals := by
  cases t <;> simp only [sub,check,Ty.read_sub]

theorem Plan.close_sub (p : Plan n) (s a) :
    (p.sub s).close a = p.close (s.pull a) := by
  simp only [close,sub,List.all_map,Function.comp_def,Test.check_sub,Result.read,
    Eff.erase,Ty.read_sub,Eff.read_sub]

theorem instantiate (x : Term n) (Γ s a t) :
    ((plan x Γ).sub s).close a = some t ↔ x.Typing (Γ.read (s.pull a)) t := by
  rw [Plan.close_sub,exact]

theorem instantiate_catch (z : Zone n) (m ops vs Γ r s a t) :
    ((catchPlan z m ops vs Γ r).sub s).close a = some t ↔
      (handler z m ops.compile vs.compile).Typing (Γ.read (s.pull a)) (r.read (s.pull a)) t := by
  rw [Plan.close_sub,catch_exact]

def insert (t : String) (j : Nat) : Sub n :=
  {vals := fun i => if i = 1 then .tagged t (.var j) else .var i}

def headTail (t : String) : Ty := .plus (.tagged t (.var 0)) (.var 1)

theorem later_payload (t j) :
    let p := (one (n := n) t (.var 0) (headTail t)).sub (insert t j)
    p.limits = [] ∧ p.out.vals.reduce = .plus (.var 0) (.var j) :=
  ⟨one_covered (n := n) t 0 j,one_payload (n := n) t 0 j⟩

theorem later_integer (t j names a base v ρ x y)
    (l : names 0 = some x) (r : names j = some y) :
    let p := (one (n := n) t (.isZero (.var 0)) (headTail t)).sub (insert t j)
    (∃ out, p.infer names a base [] v = some out ∧ Interval.Center.Admits v out ρ) ↔
    Interval.Center.Satisfies v base ρ ∧
      Interval.Center.Le v (Interval.Named.eval ρ x) (.atom .int) ∧
      Interval.Center.Le v (Interval.Named.eval ρ y) (.atom .int) :=
  one_integer (n := n) t 0 j names a base v ρ x y l r

end Fresh.Effect.Branch.Open
