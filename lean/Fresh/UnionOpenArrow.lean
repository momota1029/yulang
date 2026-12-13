import Fresh.UnionOpenVariance

/-! The two polarities of an invariant interval use opposite endpoints.
    Only the order laws for union and intersection are needed. -/
namespace Fresh.Interval.UnionFlow.OpenFlow

structure Order (T : Type) where
  le : T → T → Prop
  join : T → T → T
  meet : T → T → T
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  join_le : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z
  le_meet : ∀ x y z, le x (meet y z) ↔ le x y ∧ le x z

structure Slot (T : Type) where
  lo : T
  center : T
  hi : T

structure Arrow (T : Type) where
  arg : T
  ret : T

namespace Order
variable {T : Type} (o : Order T)

def provides (a : Slot T) : Arrow T := ⟨o.meet a.hi a.center,o.join a.center a.lo⟩
def expects (b : Slot T) : Arrow T := ⟨o.join b.center b.lo,o.meet b.hi b.center⟩
def below (f g : Arrow T) := o.le g.arg f.arg ∧ o.le f.ret g.ret
def within (a : Slot T) := o.le a.lo a.center ∧ o.le a.center a.hi
def same (x y : T) := o.le x y ∧ o.le y x

theorem arrow (a b : Slot T) :
    o.below (o.provides a) (o.expects b) ↔
      o.within a ∧ o.within b ∧ o.same a.center b.center := by
  simp only [below,provides,expects,o.join_le,o.le_meet]
  constructor
  · rintro ⟨⟨⟨ba,rev⟩,_,lb⟩,⟨⟨ab,fwd⟩,_,la⟩⟩
    exact ⟨⟨o.trans la rev,o.trans fwd ba⟩,⟨o.trans lb fwd,o.trans rev ab⟩,fwd,rev⟩
  · rintro ⟨⟨la,ha⟩,⟨lb,hb⟩,fwd,rev⟩
    have ba := o.trans rev ha
    have ab := o.trans fwd hb
    exact ⟨⟨⟨ba,rev⟩,o.trans lb ba,o.trans lb rev⟩,⟨⟨ab,fwd⟩,o.trans la ab,o.trans la fwd⟩⟩

/-- A point demand forces the actual parameter, even if bottom
    satisfies every one-sided read of the payload. -/
theorem point (a b : Slot T) {t} (lo : b.lo = t) (hi : b.hi = t)
    (cmp : o.below (o.provides a) (o.expects b)) : o.same a.center t := by
  obtain ⟨_,⟨l,h⟩,fwd,rev⟩ := (o.arrow ..).mp cmp
  rw [lo] at l
  rw [hi] at h
  exact ⟨o.trans fwd h,o.trans l rev⟩

end Order

variable {α : Type}

def inclusion (α : Type) : Order (Ty α) where
  le := Sub
  join := join
  meet := fun x y a => x a ∧ y a
  refl := fun _ _ => id
  trans := fun h g a m => g a (h a m)
  join_le := fun _ _ _ => ⟨fun h => ⟨fun a m => h a (.inl m),fun a m => h a (.inr m)⟩,
    fun ⟨l,r⟩ a m => m.elim (l a) (r a)⟩
  le_meet := fun _ _ _ => ⟨fun h => ⟨fun a m => (h a m).1,fun a m => (h a m).2⟩,
    fun ⟨l,r⟩ a m => ⟨l a m,r a m⟩⟩

def Interval.slot (b : Interval α) (s : Env α) : Slot (Ty α) :=
  ⟨fun a => a ∈ b.lo,s b.center,fun a => allowed b.hi a⟩

theorem invariant (a b : Interval α) (s : Env α) :
    let o := inclusion α
    o.below (o.provides (a.slot s)) (o.expects (b.slot s)) ↔
      a.Holds s ∧ b.Holds s ∧ Variance.Rel (s a.center) (s b.center) .invariant := by
  dsimp only
  rw [Order.arrow]
  apply and_congr_right'
  apply and_congr_right'
  exact ⟨fun ⟨h,g⟩ => funext fun x => propext ⟨h x,g x⟩,
    fun (e : s a.center = s b.center) => by
      change Sub (s a.center) (s b.center) ∧ Sub (s b.center) (s a.center)
      rw [e]
      exact ⟨fun _ => id,fun _ => id⟩⟩

/-- (any & a → a | t) ≤ (b | never → t & b). -/
theorem literal_fixed (a b t : Ty α) :
    let o := inclusion α
    o.below (o.provides ⟨t,a,fun _ => True⟩) (o.expects ⟨never,b,t⟩) ↔ a = t ∧ b = t := by
  dsimp only
  rw [Order.arrow]
  change (Sub t a ∧ Sub a _) ∧ (Sub never b ∧ Sub b t) ∧ Sub a b ∧ Sub b a ↔ _
  constructor
  · rintro ⟨⟨ta,_⟩,⟨_,bt⟩,ab,ba⟩
    exact ⟨funext fun x => propext ⟨fun v => bt x (ab x v),ta x⟩,
      funext fun x => propext ⟨bt x,fun v => ab x (ta x v)⟩⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨fun _ => id,fun _ _ => trivial⟩,⟨fun _ h => h.elim,fun _ => id⟩,
      fun _ => id,fun _ => id⟩

end Fresh.Interval.UnionFlow.OpenFlow
