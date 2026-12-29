import Yulang.DisjointInputs

/-!
# Shared arguments at different optional depths (§4.1, §6.5)

Consider two uses of the same argument as elements of a fixed sequence,
one beneath more option constructors than the other. After peeling
common constructors the residual intersection with a scalar is empty.
The original intersection can nevertheless contain nil. At an any tail
the deeper of the two requirements suffices.

The model uses distinct tags for empty and present. It assumes that the
same declared element type reaches both uses, the option constructor has
been selected and no casts intervene. Rust graph discovery is separate.
-/
namespace Yulang.OptionInputs
open CaseValues

variable {F : Type}

def nilValue : Value F := .variant 0 (.record [])
def just (v : Value F) : Value F := .variant 1 v

def opt (a : Ty F) : Ty F := fun v =>
  v = nilValue ∨ ∃ y, v = just y ∧ a y

def nest : Nat → Ty F → Ty F
  | 0, a => a
  | n+1, a => opt (nest n a)

def wrap : Nat → Value F → Value F
  | 0, v => v
  | n+1, v => just (wrap n v)

theorem intersection (a b : Ty F) :
    Ty.inter (opt a) (opt b) = opt (Ty.inter a b) := by
  funext v
  apply propext
  simp only [Ty.inter, opt]
  constructor
  · rintro ⟨rfl | ⟨x, rfl, hx⟩, h⟩
    · exact .inl rfl
    · rcases h with bad | ⟨y, eq, hy⟩
      · simp [just, nilValue] at bad
      · have : x = y := by simpa [just] using eq
        exact .inr ⟨x, rfl, hx, this.symm ▸ hy⟩
  · rintro (rfl | ⟨y, rfl, hx, hy⟩)
    · exact ⟨.inl rfl, .inl rfl⟩
    · exact ⟨.inr ⟨y, rfl, hx⟩, .inr ⟨y, rfl, hy⟩⟩

theorem same_depth (n : Nat) (a b : Ty F) :
    Ty.inter (nest n a) (nest n b) = nest n (Ty.inter a b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nest, nest, intersection, ih, nest]

theorem add (n m : Nat) (a : Ty F) : nest (n+m) a = nest n (nest m a) := by
  induction n with
  | zero => simp [nest]
  | succ n ih => rw [Nat.succ_add, nest, ih, nest]

theorem peel (n m : Nat) (a : Ty F) (v : Value F) :
    nest (n+m) a (wrap m v) ↔ nest n a v := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [nest, wrap, opt, just, nilValue] using ih

theorem scalar_meet (n k : Nat) (base : Ty F)
    (cap : Ty.Le base DisjointInputs.scalar) :
    Ty.inter (nest n base) (nest (n+(k+1)) base) = nest n Ty.never := by
  rw [add, same_depth]
  suffices Ty.inter base (nest (k+1) base) = Ty.never by rw [this]
  funext v
  apply propext
  constructor
  · rintro ⟨hv, rfl | ⟨y, rfl, _⟩⟩ <;> exact cap _ hv
  · exact False.elim

theorem any_meet (n k : Nat) :
    Ty.inter (nest n (Ty.any (F := F))) (nest (n+k) Ty.any) = nest (n+k) Ty.any := by
  rw [add, same_depth]
  have h : Ty.inter Ty.any (nest k (Ty.any (F := F))) = nest k Ty.any := by
    funext v
    simp [Ty.inter, Ty.any]
  rw [h]

theorem residual (n k : Nat) (base : Ty F) (v : Value F)
    (cap : Ty.Le base DisjointInputs.scalar) :
    (nest (n+(k+1)) base v ∧ nest (n+(k+1)) base (wrap (k+1) v)) ↔
      nest n Ty.never v := by
  rw [peel, and_comm]
  exact congrFun (scalar_meet n k base cap) v |>.to_iff

theorem unrestricted (n k : Nat) (v : Value F) :
    (nest (n+k) Ty.any v ∧ nest (n+k) Ty.any (wrap k v)) ↔ nest (n+k) Ty.any v := by
  rw [peel, and_comm]
  exact congrFun (any_meet n k) v |>.to_iff

theorem still_inhabited (n : Nat) : nest (n+1) Ty.never (nilValue (F := F)) :=
  Or.inl rfl

namespace Replay

/-- A report describes two distinct requirements on one input. The
endpoint retained by the solver and whether it forces a bottom payload
are observations, not recomputed from the proposed result type. -/
def check (shallow deep : Nat) (top : Bool) (kept : Nat) (bottom : Bool) : Bool :=
  decide (0 < shallow ∧ shallow < deep) &&
    kept == (if top then deep else shallow) && bottom == !top

theorem sound (base : Ty F) (cap : Ty.Le base DisjointInputs.scalar)
    (shallow deep : Nat) (top : Bool) (kept : Nat) (bottom : Bool)
    (ok : check shallow deep top kept bottom = true) :
    let a : Ty F := if top then Ty.any else base
    Ty.inter (nest shallow a) (nest deep a) =
      nest kept (if bottom then Ty.never else a) := by
  cases top <;> simp [check] at ok ⊢
  · rcases ok with ⟨⟨⟨_,lt⟩,rfl⟩,rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, deep = kept+(k+1) := ⟨deep-kept-1, by omega⟩
    exact scalar_meet _ _ _ cap
  · rcases ok with ⟨⟨⟨_,lt⟩,rfl⟩,rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, kept = shallow+k := ⟨kept-shallow, by omega⟩
    exact any_meet _ _

end Replay
end Yulang.OptionInputs
