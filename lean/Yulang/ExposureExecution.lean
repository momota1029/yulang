import Yulang.ExposureDisplays

/-!
# A single module decision from raw structural roots

No premise supplies a list of already discovered weak receivers.
The reference uses the old, expanded search for each individual root.
The evaluator shares the three modes of every exposed position, then
uses the directional weak dictionary solver on the same predecessor table.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure

open WeakDisplays (Demands Role Known resolve)
open WeakDisplays.Rust (Result Execute Work)
open Region (Lower)
open Upper (Cap)

def Describes (g : Layout) (d e : Demands) :=
  ∀ r i, i ∈ given e r ↔ Selected g d r i

/-- Judgement with neither enumeration order nor a choice of role
representatives. The right-hand side may describe a rejection. -/
def Judgment (g : Layout) (low : Nat → Lower) (c : Array Cap) (d : Demands) (out : Result) :=
  ∃ e, Describes g d e ∧ resolve (sources g) low c e = out

def AllKnown (g : Layout) (low : Nat → Lower) (c : Array Cap) (d : Demands) :=
  ∀ r i, Selected g d r i → Known (sources g) low c i

def initial (g : Layout) (d : Demands) := Packed.initial (expanded g) (seed (roots g d))
def Stage (g : Layout) (d : Demands) := PackedDispatch.Rust.Run (expanded g) (initial g d)

def Steps (g : Layout) (low : Nat → Lower) (c : Array Cap) (d : Demands)
    (m p : Nat) (xs : List Nat) (out : Result) :=
  ∃ b, Stage g d m b ∧ Execute (sources g) low c (outputs g b.table) p xs out

def Limit (g : Layout) (m p : Nat) (xs : List Nat) :=
  m ≤ 3*g.size + 2*Local.arcCount (expanded g) ∧ Work (sources g) p xs

variable {g : Layout} {d e f : Demands} {m p : Nat} {xs : List Nat}
    {low : Nat → Lower} {c : Array Cap} {out : Result}

theorem Describes.same (a : Describes g d e) (b : Describes g d f) :
    e.Equivalent f :=
  ⟨fun i => (a .display i).trans (b .display i).symm,
   fun i => (a .debug i).trans (b .debug i).symm⟩

theorem Describes.ids (a : Describes g d e) (i : Nat) :
    i ∈ e.ids ↔ ∃ r, Selected g d r i := by
  rw [WeakDisplays.Demands.ids,List.mem_append]
  constructor
  · rintro (w|w)
    · exact ⟨.display,(a _ _).mp w⟩
    · exact ⟨.debug,(a _ _).mp w⟩
  · rintro ⟨r,w⟩
    cases r
    · exact .inl ((a .display _).mpr w)
    · exact .inr ((a .debug _).mpr w)

theorem Describes.ready (a : Describes g d e) :
    WeakDisplays.Ready (sources g) low c e.ids ↔ AllKnown g low c d := by
  constructor
  · exact fun h r i w => h i ((a.ids i).mpr ⟨r,w⟩)
  · intro h i k
    obtain ⟨r,w⟩ := (a.ids i).mp k
    exact h r i w

theorem Judgment.unique {y : Result} (a : Judgment g low c d out) (b : Judgment g low c d y) :
    out = y := by
  obtain ⟨e,t,rfl⟩ := a
  obtain ⟨f,u,rfl⟩ := b
  exact WeakDisplays.order _ _ _ _ (t.same u)

theorem valid_iff : Valid g ↔ Bounded (expanded g) := by
  refine ⟨expanded_bounded,?_⟩
  intro ok s t lt e
  have b := ok ((succ g s (key t)).mpr ⟨lt,by simpa using e⟩)
  simpa only [size,key_lt] using b

variable (ok : Valid g)
include ok

theorem measured {b : Packed.Buffer 2} (h : Stage g d m b) :
    b = run g d ∧ m ≤ 3*g.size + 2*Local.arcCount (expanded g) := by
  obtain ⟨n,k,r⟩ := cost ok d
  obtain ⟨rfl,rfl⟩ := (PackedDispatch.Rust.finishes_iff.mpr r).unique h
  exact ⟨rfl,k⟩

theorem stages (h : Steps g low c d m p xs out) :
    Judgment g low c d out ∧ Limit g m p xs := by
  obtain ⟨b,w,t⟩ := h
  obtain ⟨rfl,limit⟩ := measured ok w
  exact ⟨⟨_,selected_iff ok d, WeakDisplays.Rust.complete (before_bound ok) t⟩,
    limit,WeakDisplays.Rust.bounded (before_bound ok) t⟩

theorem equivalent :
    Judgment g low c d out ↔ ∃ m p xs, Steps g low c d m p xs out ∧ Limit g m p xs := by
  constructor
  · rintro ⟨e,se,h⟩
    let actual := outputs g (run g d).table
    have same : actual.Equivalent e := Describes.same (selected_iff ok d) se
    have eq : resolve (sources g) low c actual = out :=
      (WeakDisplays.order _ _ _ _ same).trans h
    obtain ⟨m,lim,pass⟩ := cost ok d
    obtain ⟨p,xs,last,bound⟩ :=
      (WeakDisplays.Rust.execute_iff (before_bound ok)).mpr eq
    exact ⟨m,p,xs,⟨_,PackedDispatch.Rust.finishes_iff.mpr pass,last⟩,lim,bound⟩
  · rintro ⟨_,_,_,h,_⟩
    exact (stages ok h).1

theorem accepted :
    (∃ m p xs a, Steps g low c d m p xs (.ok a)) ↔ AllKnown g low c d := by
  constructor
  · rintro ⟨m,p,xs,a,h⟩
    obtain ⟨e,se,r⟩ := (stages ok h).1
    exact se.ready.mp ((WeakDisplays.accepted_iff (before_bound ok) _ _ _).mp ⟨a,r⟩)
  · intro h
    have raw : Describes g d (outputs g (run g d).table) := selected_iff ok d
    obtain ⟨a,r⟩ := (WeakDisplays.accepted_iff (before_bound ok) _ _ _).mpr (raw.ready.mpr h)
    obtain ⟨m,p,xs,w,_⟩ := (equivalent ok).mp ⟨_,raw,r⟩
    exact ⟨m,p,xs,a,w⟩

end Yulang.UnifiedInference.SccProjection.Exposure
