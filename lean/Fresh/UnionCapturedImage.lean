import Fresh.UnionCapturedRun

/-! Use the expanded module only for inference. A reader is represented
    in the output by a range descriptor, without a body or call frame. -/
namespace Fresh.Interval.UnionFlow.Captured
open Specialize Capture

structure File where
  layout : Layout
  code : Packed
  returns : List Base
  deriving Repr

def emitFile (p : Layout) (d : Defs) (b : Bank) (ks : List Base) :=
  let m := p.physical d
  File.mk p (pack m (build m b)) ks

def finish (p : Layout) (d : Defs) (b : Bank) : Option File := do
  let physical := p.physical d
  let file := build physical b
  let t := load file
  if p.jobs.all (fun j => (t.read (addr j)).isSome) then
    let e ← t.read (addr 0)
    return ⟨p,pack physical file,e.returns⟩
  else none

def compile (p : Layout) (d : Defs) : Option File :=
  let m := p.expand d
  if p.check && Capture.check m p.jobs then (analyze m).bind (finish p d)
  else none

def File.execute (file : File) (n : Nat) : Option Outcome := do
  let image ← unpack file.code
  let p := file.layout
  return startUp (packedStep p (load image) n) 0 .empty p.jobs

def evaluate (p : Layout) (d : Defs) (n : Nat) :=
  startUp (sourceStep p d n) 0 .empty p.jobs

variable {p : Layout} {d : Defs} {b : Bank} {i : Nat} {file : File}

theorem same (lt : i < p.limit) (d b a) :
    (load (build (p.physical d) b)).read (key i a) =
      (load (build (p.expand d) b)).read (key i a) := by
  have phys : i ∈ (p.physical d).names := List.mem_range.mpr lt
  have ext : i ∈ (p.expand d).names := List.mem_range.mpr (Nat.lt_of_lt_of_le lt (Nat.le_add_right ..))
  have eq : (p.expand d).defs i = d i := by simp [Layout.expand,before lt]
  simp only [Specialize.lookup_entry,phys,ext,↓reduceIte,Specialize.instanceOf,eq]
  rfl

def Checks (p : Layout) (d : Defs) (b : Bank) (e : Entry) :=
  p.Valid ∧ Capture.Ordered (p.expand d) p.jobs ∧ analyze (p.expand d) = some b ∧
  Present (load (build (p.expand d) b)) p.jobs ∧
  (load (build (p.expand d) b)).read (addr 0) = some e

theorem checked (p d file) :
    compile p d = some file ↔ ∃ b e, Checks p d b e ∧ file = emitFile p d b e.returns := by
  simp only [compile]
  split
  next good =>
    simp only [Bool.and_eq_true] at good
    obtain ⟨valid,order⟩ := good
    have wf := p.checked.mp valid
    have sorted := (Capture.checked ..).mp order
    cases ok : analyze (p.expand d) with
    | none =>
      constructor
      · intro h; contradiction
      · rintro ⟨_,_,h,_⟩
        have same := h.2.2.1
        rw [ok] at same
        contradiction
    | some b =>
      let t := load (build (p.physical d) b)
      have test : p.jobs.all (fun j => (t.read (addr j)).isSome) = true ↔
          Present (load (build (p.expand d) b)) p.jobs := by
        rw [List.all_eq_true]
        exact forall_congr' fun j => forall_congr' fun mem => by
          dsimp only [t,addr]
          rw [same ((p.job _).mp mem).2]
          exact Option.isSome_iff_exists
      have lt : 0 < p.limit := Nat.lt_of_lt_of_le wf.1 (Nat.le_add_right ..)
      simp only [finish,Checks,wf,sorted,ok,Option.some.injEq,true_and,bind,Option.bind,
        addr,same lt,and_assoc]
      rw [exists_comm]
      simp only [exists_eq_left']
      split
      next h =>
        have has := test.mp h
        cases (load (build (p.expand d) b)).read (key 0 .bool) <;>
          simp [has,emitFile,eq_comm]
      next h =>
        have miss := mt test.mpr h
        simp [miss]
  next bad =>
    have fail : ¬ (p.Valid ∧ Capture.Ordered (p.expand d) p.jobs) := by
      simpa only [Bool.and_eq_true,Layout.checked,Capture.checked] using bad
    constructor
    · intro h; contradiction
    · rintro ⟨b,e,h,_⟩
      exact False.elim (fail ⟨h.1,h.2.1⟩)

def Supports (p : Layout) (d : Defs) (t : Ty Base) :=
  p.Valid ∧ Capture.Supports (p.expand d) 0 p.jobs t

theorem complete (p d t) :
    Supports p d t ↔ ∃ file, compile p d = some file ∧ ∀ k ∈ file.returns, t k := by
  rw [Supports,Capture.complete]
  constructor
  · rintro ⟨wf,packed,ks,built,upper⟩
    obtain ⟨_,order,all,e,ready,_,has,hit,rfl⟩ := (Capture.prepared ..).mp built
    obtain ⟨b,ok,rfl⟩ := Option.map_eq_some_iff.mp ready
    exact ⟨_,(checked ..).mpr ⟨b,e,⟨wf,order,ok,has,hit⟩,rfl⟩,upper⟩
  · rintro ⟨file,ready,upper⟩
    obtain ⟨b,e,⟨wf,order,ok,has,hit⟩,rfl⟩ := (checked ..).mp ready
    have notJob : 0 ∉ p.jobs := fun h => (Nat.not_le_of_gt wf.1) ((p.job _).mp h).1
    exact ⟨wf,_,e.returns,(Capture.prepared ..).mpr
      ⟨notJob,order,_,e,Option.map_eq_some_iff.mpr ⟨b,ok,rfl⟩,rfl,has,hit,rfl⟩,upper⟩

theorem end_to_end (ok : compile p d = some file) (n) :
    file.execute n = some (evaluate p d n) ∧
    (evaluate p d n).Safe (fun k => k ∈ file.returns) := by
  obtain ⟨b,e,⟨wf,order,accepted,has,main⟩,rfl⟩ := (checked ..).mp ok
  have result := startup wf order accepted n (h := .empty) (by simp [Capture.Valid])
    (pending := p.jobs) (fun i mem miss => False.elim (miss mem)) (List.Subset.refl _) order has main
  refine ⟨?_,result.2⟩
  simp only [File.execute,emitFile,restored_build,bind,Option.bind,pure,Pure.pure]
  exact congrArg some result.1

/-- No reader bodies or specializations are emitted. Descriptor storage
    is one pair of naturals per range, independent of the element count. -/
theorem storage (ok : compile p d = some file) :
    file.layout = p ∧ file.code.bodies.map Prod.fst = List.range p.limit ∧
    file.code.instructions ≤ 3 * volume d (List.range p.limit) + p.limit ∧
    file.code.operands ≤ atoms.length * (p.physical d).deps.calls.length := by
  obtain ⟨b,e,_,rfl⟩ := (checked ..).mp ok
  refine ⟨rfl,?_,?_,operand_size (p.physical d) b⟩
  · simp [emitFile,pack,Layout.physical,Specialize.store,Function.comp_def]
    have unique (xs : List Nat) (nd : xs.Nodup) : xs.eraseDups = xs := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
        rw [List.eraseDups_cons,List.filter_eq_self.mpr ?_,ih tail]
        intro k h
        have ne : k ≠ j := fun eq => notIn (eq ▸ h)
        simp [ne]
    have nd (n start : Nat) : (List.range' start n).Nodup := by
      induction n generalizing start with
      | zero => exact List.nodup_nil
      | succ n ih =>
        rw [List.range',List.nodup_cons]
        exact ⟨fun h => (Nat.not_le_of_gt (Nat.lt_succ_self start)) ((List.mem_range'_1.mp h).1),
          ih _⟩
    exact unique _ (by rw [List.range_eq_range']; exact nd _ _)
  · simpa only [emitFile,Layout.physical,List.length_range] using
      body_size (p.physical d) (build (p.physical d) b)

/-- One relation witnesses all components, initializers, ranges and
    the entry. Only ordinary functions use the expression typing rules.
    Expanded targets supply the dependency graph for the order check. -/
def Typing (p : Layout) (d : Defs) (t : Ty Base) :=
  p.Valid ∧ Capture.Ordered (p.expand d) p.jobs ∧ (p.expand d).Closed ∧
    ∃ rel, Rules p d rel ∧ rel 0 (atom .bool) t

theorem rule_from_entry {m : Module} {e : Entry} {t : Ty Base}
    (hit : (load (build m b)).read (addr i) = some e) (upper : ∀ k ∈ e.returns, t k) :
    read b i (atom .bool) t := by
  obtain ⟨q,out,found,input,eq⟩ := access hit
  rw [eq] at upper
  exact ⟨q,found,(entry_exact ..).mp ⟨out,input,fun k h =>
    upper k (List.mem_filter.mpr ⟨all k,h⟩)⟩⟩

theorem typing_exact (p d t) :
    Typing p d t ↔ ∃ file, compile p d = some file ∧ ∀ k ∈ file.returns, t k := by
  constructor
  · rintro ⟨wf,order,closed,rel,rules,main⟩
    have sol := rules.solution wf order
    have notJob : 0 ∉ p.jobs := fun h => (Nat.not_le_of_gt wf.1) ((p.job _).mp h).1
    have decl (i) (hi : i < p.limit) : i ∈ (p.expand d).names :=
      List.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right ..))
    have root := decl 0 (Nat.lt_of_lt_of_le wf.1 (Nat.le_add_right ..))
    apply (complete ..).mp
    refine ⟨wf,notJob,order,?_,closed,root,rel,sol,main⟩
    intro j mem
    obtain ⟨u,ready⟩ := rules.init j mem
    exact ⟨u,closed,decl j ((p.job _).mp mem).2,rel,sol,ready⟩
  · rintro ⟨file,built,upper⟩
    obtain ⟨b,e,⟨wf,order,ok,has,hit⟩,rfl⟩ := (checked ..).mp built
    obtain ⟨closed,_,sol⟩ := import_ok ok
    have init (j) (mem : j ∈ p.jobs) : ∃ u, read b j (atom .bool) u := by
      obtain ⟨v,entry⟩ := has j mem
      exact ⟨fun _ => True,rule_from_entry entry (by simp)⟩
    exact ⟨wf,order,closed,read b,⟨read_mono b,init,fun i hi _ => sol i hi,
      fun _ hi _ found => index_rule wf order found hi sol init⟩,rule_from_entry hit upper⟩

end Fresh.Interval.UnionFlow.Captured
