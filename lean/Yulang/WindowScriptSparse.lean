import Yulang.WindowInputs
import Yulang.WindowByteSparse

/-!
# Signed dispatch from the operands of a Script request

The ordinary VM carries a Boolean mask, not arbitrary signed coordinates.
An operation-specific comparison stack is derived from the compiler inputs,
closure transfers and real crossing records. The sparse runner below accepts
**any** starting weights. It never seeds the signed state from a measured
mask. We characterize exactly when its selected position agrees with the
observation of the mask machine.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script

open Directed (Occurrence Capturable allowNone raw)
open SignedHandler (cross back)
open Origins (Route Body protections)
open Bridge (Site)
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark pack pack_eq pack_live)

variable {n : Nat} (coord : Nat → Fin n)

def advance (m : Mark n Nat) : List Nat → Mark n Nat
  | [] => m
  | i :: is => (advance m is).move .protect (coord i) allowNone

def withdraw : Mark n Nat → List Nat → Mark n Nat
  | m, [] => m
  | m, i :: is => withdraw (m.move .release (coord i) allowNone) is

theorem inwards (m : Mark n Nat) (xs : List Nat) :
    (advance coord m xs).read = cross (protections coord xs) m.read := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [advance, Mark.move_eq, ih]; rfl

theorem outwards (m : Mark n Nat) (xs : List Nat) :
    (withdraw coord m xs).read = back (protections coord xs) m.read := by
  induction xs generalizing m with
  | nil => rfl
  | cons i is ih => rw [withdraw, ih, Mark.move_eq]; rfl

theorem restored (m : Mark n Nat) (xs : List Nat) :
    (withdraw coord (advance coord m xs) xs).read = m.read := by
  rw [outwards,inwards,SignedHandler.back_cross]

variable {m : Mark n Nat}

theorem arrive (h : m.live) (xs : List Nat) : (advance coord m xs).live := by
  induction xs with
  | nil => exact h
  | cons i is ih => exact Mark.move_live ih _ _ _

theorem leave (h : m.live) (xs : List Nat) : (withdraw coord m xs).live := by
  induction xs generalizing m with
  | nil => exact h
  | cons i is ih => exact ih (Mark.move_live h _ _ _)

def site (m : Mark n Nat) (r : Route) : Site :=
  if r.handles then .present ((advance coord m r.causes).catches m.key)
  else .absent

def sites : Mark n Nat → List Route → List Site
  | _, [] => []
  | m, r :: rs =>
    let next := withdraw coord (advance coord m r.causes) r.causes
    site coord m r :: sites next rs

/-- A coordinate can be revisited more than once. The count is taken
after projection so even aliasing coordinates retain their multiplicity. -/
def Paid (o : Occurrence n Nat) (r : Route) :=
  ∀ i, o.weights i + ((r.causes.map coord).count i : Int) = 0

theorem site_iff (h : m.live) (r : Route) :
    site coord m r = .present true ↔ r.handles = true ∧ Paid coord m.read r := by
  have ok := (advance coord m r.causes).catches_eq (arrive coord h r.causes) m.key
  rw [inwards] at ok
  change _ ↔ Capturable [m.read.key] _ at ok
  rw [Origins.balance] at ok
  cases eq : r.handles <;> simp only [site,eq, Paid, true_and, Bool.false_eq_true,
    ite_true,ite_false, Site.present.injEq, false_and, ok] <;> simp

theorem site_eq (h : m.live) (r : Route) :
    site coord m r =
      Bridge.visible (cross (protections coord r.causes) m.read) (r.key m.read.key) := by
  have eq := (advance coord m r.causes).catches_eq (arrive coord h r.causes) m.key
  rw [inwards] at eq
  change _ ↔ Capturable [m.read.key] _ at eq
  simp only [Capturable,SignedHandler.cross_key,List.mem_singleton,true_and] at eq
  cases b : r.handles <;> simp [site,Bridge.visible,Route.key,b]
  exact Bool.eq_iff_iff.mpr (by simpa using eq)

theorem comparison (body : Route → Body n Atom s) (h : m.live) (rs : List Route) :
    sites coord m rs =
      Bridge.signed m.read (Origins.assemble coord body m.read.key rs) := by
  rw [Origins.signed]
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [sites, site_eq coord h, ih (leave coord (arrive coord h _) _), restored]
    rfl

/-- Independent candidates can share their original sparse root. -/
theorem reusable (h : m.live) (rs : List Route) :
    sites coord m rs = rs.map (site coord m) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have next := leave coord (arrive coord h r.causes) r.causes
    rw [sites,ih next,List.map_cons]
    congr 1
    apply List.map_congr_left
    intro q _
    rw [site_eq coord next,site_eq coord h,restored]

theorem raw_site (h : m.live) (z : ∀ i, m.read.weights i = 0) (r : Route) :
    site coord m r = r.project := by
  have zero : m.read = raw m.read.key := by
    exact Occurrence.ext rfl z
  rw [site_eq coord h,zero,Origins.protected_raw]
  have key : (Directed.ofBarriers m.read.key (r.causes.map coord)).key = m.read.key := rfl
  cases b : r.handles <;>
    simp [Route.key,Route.project,Bridge.visible,b,raw,key,Directed.ofBarriers_zero_iff]
  cases r.causes <;> rfl

theorem missing (h : m.live) (rs : List Route) :
    Bridge.ordinal (sites coord m rs) = none ↔
    ∀ r ∈ rs, r.handles = true → ¬Paid coord m.read r := by
  simp only [Bridge.no_match,reusable coord h,List.mem_map,site_iff coord h,not_exists,
    not_and]

theorem coincide {rs : List Route} {i : Nat} (h : m.live)
    (ordinary : Bridge.ordinal (rs.map Route.project) = some i)
    (chosen : Bridge.ordinal (sites coord m rs) = some i) : ∀ j, m.read.weights j = 0 := by
  rw [reusable coord h] at chosen
  induction rs generalizing i with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.map_cons] at ordinary chosen
    by_cases vis : r.project = .present true
    · by_cases paid : site coord m r = .present true
      · have ok := ((site_iff coord h r).mp paid).2
        have empty : r.causes = [] := by
          by_cases b : r.handles <;> simp [Route.project,b] at vis
          exact vis
        intro j
        simpa only [empty,List.map_nil,List.count_nil,Int.ofNat_zero,Int.add_zero] using ok j
      · rw [vis,Bridge.ordinal] at ordinary
        cases ordinary
        exact False.elim ((Bridge.skipped paid _).1 chosen)
    · by_cases paid : site coord m r = .present true
      · rw [paid,Bridge.ordinal] at chosen
        cases chosen
        exact False.elim ((Bridge.skipped vis _).1 ordinary)
      rw [Bridge.skip_eq vis,Option.map_eq_some_iff] at ordinary
      rw [Bridge.skip_eq paid,Option.map_eq_some_iff] at chosen
      obtain ⟨j,old,rfl⟩ := ordinary
      obtain ⟨k,new,eq⟩ := chosen
      exact ih old (Nat.succ.inj eq ▸ new)

/-- Exact criterion at the resolution of the actual search. A nonzero
initial vector cannot pick any position that the Boolean mask picked.
It can agree with a miss, provided no suffix repays that vector. -/
def Compatible (o : Occurrence n Nat) (pos : Option Nat) (rs : List Route) : Prop :=
  (∀ i, o.weights i = 0) ∨
    (pos = none ∧ ∀ r ∈ rs, r.handles = true → ¬Paid coord o r)

theorem same_iff (h : m.live) (rs : List Route) {pos : Option Nat}
    (ordinary : pos = Bridge.ordinal (rs.map Route.project)) :
    pos = Bridge.ordinal (sites coord m rs) ↔ Compatible coord m.read pos rs := by
  constructor
  · intro same
    cases pos with
    | some i => exact Or.inl (coincide coord h ordinary.symm same.symm)
    | none => exact Or.inr ⟨rfl,(missing coord h rs).mp same.symm⟩
  · rintro (z | ⟨rfl,unpaid⟩)
    · rw [ordinary,reusable coord h,funext (raw_site coord h z)]
    · exact ((missing coord h rs).mpr unpaid).symm

variable {src : Origins.Source} {slots : List Origins.Slot}
    {links : List CallbackDenial.GrantSource} {prior fs : List RequestCrossing.Frame}
    {op cursor : Nat} {hidden masks : List Nat} {current : RequestCrossing.State}
    {actual : RequestSearch.Answer} {active : List Bool}

theorem recorded (ok : Origins.check src slots links prior op hidden masks current cursor
    fs actual active = true) :
    Bridge.observed active actual.2 =
      Bridge.ordinal ((Origins.derive src links prior op cursor fs).map Route.project) := by
  obtain ⟨_,_,_,_,eq,test⟩ := Origins.inputs ok
  subst current
  rw [Origins.projection]
  exact (Bridge.visits test).2.2.2

/-- No additional data from the VM are needed for a signed comparison.
The measured masks participate only in the replay check, never as
coordinates of the sparse mark passed to the executable search. -/
theorem measured (ok : Origins.check src slots links prior op hidden masks current cursor
    fs actual active = true) (debt : Fin n → Int) (body : Route → Body n Atom s) :
    let o : Occurrence n Nat := ⟨op,debt⟩
    let pos := Bridge.observed active actual.2
    let rs := Origins.derive src links prior op cursor fs
    let found := Bridge.ordinal (sites coord (pack o) rs)
    let stack := Origins.assemble coord body op rs
    (pos = found ↔ Compatible coord o pos rs) ∧
    (∀ i, found = some i ↔ Bridge.Earliest (Bridge.signed o stack) i) ∧
    ∀ k d, Bridge.cut found o k stack = some (dispatch o k stack) ∧
      Refines (stack.wrap (.ask o d k.cont)) ((dispatch o k stack).act d) := by
  intro o pos rs found stack
  have eq := same_iff coord (pack_live o) rs (recorded ok)
  rw [pack_eq] at eq
  have spec : found = Bridge.ordinal (Bridge.signed o stack) := by
    dsimp only [found,stack]
    rw [comparison coord body (pack_live o),pack_eq]
  refine ⟨eq,?_,?_⟩
  · rw [spec]
    exact Bridge.earliest _
  · rw [spec]
    exact fun k d => ⟨Bridge.cut_exact ..,dispatch_correct ..⟩

end Yulang.UnifiedInference.SequentialExecution.Windows.Script
