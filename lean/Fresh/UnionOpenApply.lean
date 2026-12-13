import Fresh.UnionOpen

/-! Project any number of result columns together. An independent
    instance is chosen per use of a generalized input. All columns
    of that use must come from one model, even through cycles. -/
namespace Fresh.Interval.UnionFlow.OpenFlow
open Projection
variable {α : Type}

abbrev Port := Nat × Option Nat
structure Use where
  param : Nat
  input : Nat
  first : Port
  more : List Port := []

def Use.outputs (u : Use) := u.first :: u.more

def Admit (p : Problem α) (u : Use) (x : Ty α) (r : Env α) :=
  ∃ s, Models p s ∧ Sub x (s u.input) ∧
    ∀ w ∈ u.outputs, Sub (s w.1) (result w.2 r)

abbrev Rule (α : Type) := Cell (List α) (List (α → Bool))

def emit (p : Problem α) (t : Seeds α) (u : Use) (links : Scan) : List (Rule α) :=
  let upper := gates p links
  u.outputs.map fun w =>
    ⟨u.param,w.2,upper,lower t w.1,decide (w.1 ∈ links.seen)⟩

def prepare (p : Problem α) (us : List Use) :=
  let t := gather p
  if check p t then some (us.flatMap fun u => emit p t u (origin p u.input))
  else none

variable [DecidableEq α]

def sparse (α : Type) [DecidableEq α] :
    Storage α (List α) (List (α → Bool)) where
  get := fun x a => decide (a ∈ x)
  empty := []
  add := List.append
  permits := allowed
  fits := fun xs fs => xs.all (allowed fs)
  absent := List.isEmpty
  empty_eq := by simp
  add_eq := by intros; apply Bool.eq_iff_iff.mpr; simp
  fits_eq := by simp [List.all_eq_true]
  absent_eq := by
    intro x
    cases x with
    | nil => simp
    | cons a xs => exact iff_of_false (by simp) (fun h => h a (by simp))

def Valid (p : Problem α) (us : List Use) (xs : Nat → List α) (r : Env α) :=
  (∃ s, Models p s) ∧ ∀ u ∈ us, Admit p u (fun a => a ∈ xs u.param) r

theorem one {p : Problem α} (ok : check p (gather p) = true) (u xs r) :
    (sparse α).Below xs (emit p (gather p) u (origin p u.input)) r ↔
      Admit p u (fun a => a ∈ xs u.param) r := by
  simp only [Storage.Below,emit,List.forall_mem_map,Storage.Accepts,Storage.scheme,
    Scheme.Offers,Storage.ty,Sub,sparse,decide_eq_true_eq,allowed_eq,reaches]
  constructor
  · intro h
    let s : Env α := fun i a => minimum p i a ∨ (a ∈ xs u.param ∧ Components.Path p.edges u.input i)
    have base := model ok
    refine ⟨s,⟨fun _ m => .inl (base.seed _ m),?_,?_⟩,fun _ v => .inr ⟨v,.refl⟩,?_⟩
    · rintro e m a (v|⟨v,path⟩)
      · exact .inl (base.edge e m a v)
      · exact .inr ⟨v,path.next m⟩
    · rintro g m a (v|⟨v,path⟩)
      · exact base.guard g m a v
      · exact (h u.first (.head _)).1 a v g m path
    · rintro w m a (v|⟨v,path⟩)
      · exact (h w m).2.1 a v
      · exact (h w m).2.2 path a v
  · rintro ⟨s,h,arg,out⟩ w m
    exact ⟨fun a v g e path => h.guard g e a (h.push path a (arg _ v)),
      fun a v => out w m a (least h _ a v),
      fun path a v => out w m a (h.push path a (arg _ v))⟩

def infer (p : Problem α) (us : List Use) (xs : Nat → List α) :=
  (prepare p us).bind fun cs => ((sparse α).instantiate xs cs).masks

theorem principal (p : Problem α) (us xs r) :
    (∃ t, infer p us xs = some t ∧ (sparse α).Contains t r) ↔ Valid p us xs r := by
  unfold infer prepare Valid
  rw [← accepted]
  dsimp only
  split
  next h =>
    rw [Option.bind_some,Storage.principal]
    simp only [h,true_and,Storage.Below,List.forall_mem_flatMap]
    exact forall_congr' fun u => forall_congr' fun _ => one h u xs r
  next bad => simp [bad]

theorem complete (p : Problem α) (us xs) :
    (∃ t, infer p us xs = some t) ↔ ∃ r, Valid p us xs r := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨fun i => (sparse α).ty ((sparse α).mask t i),
      (principal ..).mp ⟨t,h,fun _ _ => id⟩⟩
  · rintro ⟨r,h⟩
    obtain ⟨t,ok,_⟩ := (principal ..).mpr h
    exact ⟨_,ok⟩

end Fresh.Interval.UnionFlow.OpenFlow
