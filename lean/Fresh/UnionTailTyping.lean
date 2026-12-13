import Fresh.UnionTailCompile

/-! Type the original tail branches against a caller's handler stack.
    Jumps share the usual SCC assignment. No evaluation depth, inferred
    scheme or instruction sequence occurs in the source judgment. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method.Mixed (Pick)
variable {n : Nat}

def Tree.Check (hs : List (Pick n)) (fs : Frames n) (ks : List Nat) (use : Accept) (s : Env Base) (ns : List Nat) :
    Tree n → Prop
  | .leaf x t => ∃ out, (wrap hs (plug fs ks t)).Typing {} out ∧ out.row = [] ∧
      ∀ a ∈ out.vals, ∃ k, Action.kind a = some k ∧ s x k
  | .jump x f a _ => Typed use s ns a ∧ use f (s a.slot) (s x)
  | .split x test a b =>
    Typed use s ns test ∧ Sub (s test.slot) (atom .bool) ∧
    a.Check hs fs ks use s ns ∧ b.Check hs fs ks use s ns ∧ Sub (join (s a.slot) (s b.slot)) (s x)

def Part.Check (c : Choices n) (fs : Frames n) (use : Accept) (s : Env Base) (ns : List Nat) : Part n → Prop
  | .scalar x => Typed use s ns x
  | .dispatch a => a.val.Check use s ns
  | .producer r t ks => t.Check (lookup c r) fs ks use s ns

theorem Tree.check_iff (t : Tree n) (fuel hs fs ks use s ns) :
    Typed use s ns (t.lower fuel hs fs ks) ↔ t.Check hs fs ks use s ns := by
  induction t with
  | leaf x t =>
    simp only [lower,Typed,Check,Action.Admits,Action.prepare,Action.fromInput,
      ActionInput.Typing,Fresh.Effect.Branch.Method.Source.Typing]
    exact ⟨fun ⟨p,⟨_,h⟩,rest⟩ => ⟨p.summary,h,rest⟩,
      fun ⟨out,h,rest⟩ => ⟨⟨_,out⟩,⟨rfl,h⟩,rest⟩⟩
  | jump => rfl
  | split _ _ _ _ ih jh => simp only [lower,Typed,Check,ih,jh,slot_eq]

theorem Part.check_iff (t : Part n) (fuel c fs use s ns) :
    Typed use s ns (t.lower fuel c fs) ↔ t.Check c fs use s ns := by
  cases t <;> simp only [lower,Check,Tree.check_iff]
  exact Cases.Ready.typed _ _ _ _

namespace Package
variable (p : Package n)

def localCalls (ids : List Nat) (prev : Accept) (s : Env Base) : Accept :=
  fun f a b => if f ∈ ids then Sub a (s (p.decl f).param) ∧ Sub (s (p.decl f).part.slot) b
    else prev f a b

def Group (c : Choices n) (ids : List Nat) (prev : Accept) (s : Env Base) :=
  ∀ i ∈ ids, (p.decl i).part.Check c p.frames (p.localCalls ids prev s) s [(p.decl i).param]

def Solution (c : Choices n) (r : Accept) := ∀ i ∈ p.names,
  let ids := (p.lower []).deps.members i
  (∃ s, p.Group c ids r s) ∧
  ∀ a b, r i a b ↔ ∃ s, p.Group c ids r s ∧
    Sub a (s (p.decl i).param) ∧ Sub (s (p.decl i).part.slot) b

def Supports (i : Nat) (a : Base) (r : Ty Base) :=
  p.Closed ∧ i ∈ p.names ∧ ∃ c, p.Selected c ∧ ∃ rel, p.Solution c rel ∧ rel i (atom a) r

theorem group_iff (c ids r s) : GroupTyped (p.lower c).defs ids r s ↔ p.Group c ids r s := by
  have h : localUse (p.lower c).defs ids r s = p.localCalls ids r s := by
    funext i a b
    simp only [localUse,lower,Part.slot_eq,localCalls]
  rw [GroupTyped,h]
  simp only [lower,Part.check_iff,Group]

theorem solution_iff (c r) : (p.lower c).Solution r ↔ p.Solution c r := by
  simp only [Module.Solution,Module.Law,deps_eq,group_iff,Solution]
  simp only [lower,Part.slot_eq]

theorem supports_iff {c} (ok : p.Selected c) (i a r) :
    p.Supports i a r ↔ (p.lower c).Supports i a r := by
  simp only [Supports,Module.Supports,closed_eq,solution_iff,← resolved,(p.resolved c).mpr ok,
    Option.some.injEq,exists_eq_left']
  rfl

end Package

end Fresh.Interval.UnionFlow.Tail
