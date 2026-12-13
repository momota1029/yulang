import Fresh.UnionProgramStartup

/-! The full image and the one for an initialization order have the
    same monomorphic entries except for private initializers. The order
    can be checked on the original program and the full entry table. -/
namespace Fresh.Interval.UnionFlow.Returns.Program
open Specialize (key)
open Capture (addr)
variable {n : Nat} (p : Program n)

structure Retains (jobs : List Nat) (full small : Image) : Prop where
  entry : ∀ i a, (load small).read (key i a) =
    if i ∉ jobs ∨ a = .bool then (load full).read (key i a) else none
  run : ∀ d i (v : Value), Cells.Kept jobs i v.kind → ∀ h pending,
    Cells.startup (Cells.loaded (load small) d) i v h pending =
    Cells.startup (Cells.loaded (load full) d) i v h pending

theorem prune {jobs small} (ok : p.boot jobs = some small) :
    ∃ full, p.compile = some full ∧ p.Available jobs ∧
      Cells.Present (load full) (0::jobs) ∧ Retains jobs full small := by
  obtain ⟨c,sel,built⟩ := (p.started ..).mp ok
  obtain ⟨s,least,avail,b,checked,rfl,present⟩ := (Cells.compiled ..).mp built
  refine ⟨build ((p.lower c).lower s) b,(p.built _).mpr ⟨c,sel,?_⟩,
    (p.available_iff c s jobs).mp avail,?_,Cells.lookup _ _ _,
    fun d i v k => Cells.startup_eq avail.2.2 b d k⟩
  · simp only [Heads.Source.compile,((p.lower c).canonical s).mpr least,
      Option.bind_some,Returns.compile,checked,Option.map_some]
  · intro j mem
    obtain ⟨e,hit⟩ := present j mem
    rw [addr,Cells.lookup,ite_eq_left (Or.inr rfl)] at hit
    exact ⟨e,hit⟩

theorem eligible (jobs) : (∃ small, p.boot jobs = some small) ↔
    ∃ full, p.compile = some full ∧ p.Available jobs ∧ Cells.Present (load full) (0::jobs) := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨full,built,avail,present,_⟩ := p.prune ok
    exact ⟨full,built,avail,present⟩
  · rintro ⟨full,ok,avail,present⟩
    obtain ⟨c,sel,built⟩ := (p.built _).mp ok
    obtain ⟨s,hit,code⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨b,checked,rfl⟩ := Option.map_eq_some_iff.mp code
    refine ⟨_,(p.started ..).mpr ⟨c,sel,(Cells.compiled ..).mpr
      ⟨s,(p.lower c).discovered hit,(p.available_iff ..).mpr avail,b,checked,rfl,?_⟩⟩⟩
    intro j mem
    obtain ⟨e,here⟩ := present j mem
    exact ⟨e,by rw [addr,Cells.lookup,ite_eq_left (Or.inr rfl)]; exact here⟩

end Fresh.Interval.UnionFlow.Returns.Program
