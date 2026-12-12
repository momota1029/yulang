import Fresh.EffectCast

/-! Demand-directed insertion on resolved finite rows. The input row
    of the expected type can come from a higher-order parameter, or
    from the computation on the left of a pipe. -/
namespace Fresh.Effect

abbrev Events (n : Nat) := List (Mark n)

def denotes (xs : Events n) : Row n := fun o => o ∈ xs

def included (xs ys : Events n) := xs.all (fun x => decide (x ∈ ys))

theorem included_exact (xs ys : Events n) :
    included xs ys = true ↔ Below (denotes xs) (denotes ys) := by
  simp only [included,List.all_eq_true,decide_eq_true_eq,Below,denotes]

structure Demand (n : Nat) where
  incoming : Events n
  outgoing : Events n

def Demand.meaning (d : Demand n) : Arrow n := ⟨denotes d.incoming,denotes d.outgoing⟩

/-- none denotes ordinary syntax. some [] denotes a consumer whose
    input contract admits no requests. -/
structure Offer (n : Nat) where
  input : Option (Events n)
  body : Events n

namespace Offer
variable {n : Nat} {P Q R : Type} (s : Offer n) (d : Demand n)

def meaning : Header n :=
  match s.input with
  | none => .omitted (denotes s.body)
  | some a => .action ⟨denotes a,denotes s.body⟩

def check :=
  included s.body d.outgoing && included d.incoming (s.input.getD d.outgoing)

theorem check_exact : s.check d = true ↔ Accepts s.meaning d.meaning := by
  unfold check meaning
  cases s.input <;>
    simp only [Bool.and_eq_true,included_exact,omitted_exact,action_exact,Arrow.Sub,
      Demand.meaning,Option.getD_none,Option.getD_some,and_comm]

def Fn (P Q : Type) : Type :=
  match s.input with
  | none => P → Trace n Q
  | some _ => Trace n P → Trace n Q

def Valid (a : P → Prop) (b : Q → Prop) : s.Fn P Q → Prop := by
  unfold Fn
  cases s.input with
  | none => exact Strict P Q a b (denotes s.body)
  | some xs => exact Handles a b ⟨denotes xs,denotes s.body⟩

def lower : s.Fn P Q → Trace n P → Trace n Q := by
  unfold Fn
  cases s.input with
  | none => exact force
  | some _ => exact id

def insert (f : s.Fn P Q) : Option (Trace n P → Trace n Q) :=
  if s.check d then some (s.lower f) else none

theorem insert_exact (f : s.Fn P Q) (g) :
    s.insert d f = some g ↔ Accepts s.meaning d.meaning ∧ s.lower f = g := by
  rw [insert,← check_exact]
  cases s.check d <;> simp

theorem sound {a : P → Prop} {b : Q → Prop} (f : s.Fn P Q)
    (ok : s.Valid a b f) {g} (h : s.insert d f = some g) : Handles a b d.meaning g := by
  obtain ⟨le,rfl⟩ := (s.insert_exact d f g).mp h
  obtain ⟨_|xs,body⟩ := s
  · exact cast_sound ok le
  · exact Handles.weaken ok ((action_exact _ _).mp le)

def pass (consumer : (Trace n P → Trace n Q) → Trace n R) (f : s.Fn P Q) :=
  (s.insert d f).map consumer

theorem pass_exact (consumer : (Trace n P → Trace n Q) → Trace n R) (f : s.Fn P Q) (x) :
    s.pass d consumer f = some x ↔
      Accepts s.meaning d.meaning ∧ consumer (s.lower f) = x := by
  unfold pass
  simp only [Option.map_eq_some_iff,insert_exact]
  constructor
  · rintro ⟨_,⟨le,rfl⟩,eq⟩; exact ⟨le,eq⟩
  · rintro ⟨le,h⟩; exact ⟨_,⟨le,rfl⟩,h⟩

theorem pass_sound {a : P → Prop} {b : Q → Prop} {c : R → Prop} {out : Row n}
    (consumer : (Trace n P → Trace n Q) → Trace n R)
    (use : ∀ g, Handles a b d.meaning g → (consumer g).Fits out c)
    (f : s.Fn P Q) (ok : s.Valid a b f) {t} (run : s.pass d consumer f = some t) :
    t.Fits out c := by
  obtain ⟨g,h,rfl⟩ := Option.map_eq_some_iff.mp run
  exact use g (s.sound d f ok h)

def pipe (arg : Trace n P) (f : s.Fn P Q) := s.pass d (fun g => g arg) f

theorem pipe_sound {a : P → Prop} {b : Q → Prop} (arg : Trace n P)
    (valid : arg.Fits d.meaning.incoming a) (f : s.Fn P Q) (ok : s.Valid a b f)
    {t} (run : s.pipe d arg f = some t) : t.Fits d.meaning.outgoing b :=
  s.pass_sound d (fun g => g arg) (fun _ h => h arg valid) f ok run

theorem ordinary_pipe (body : Events n) (arg : Trace n P) (f : P → Trace n Q) (t) :
    (Offer.mk none body).pipe d arg f = some t ↔
      (Below (denotes body) d.meaning.outgoing ∧ Below d.meaning.incoming d.meaning.outgoing) ∧
        arg.bind f = t := by
  exact ((Offer.mk none body).pass_exact d (fun g => g arg) f t).trans
    (and_congr (omitted_exact _ _) Iff.rfl)

end Offer
end Fresh.Effect
