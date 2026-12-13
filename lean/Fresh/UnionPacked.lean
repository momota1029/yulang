import Fresh.UnionBodyTape

/-! Store a body once per declared function and keep only the return
    tags and ordered call operands in each concrete entry. -/
namespace Fresh.Interval.UnionFlow.Specialize
open Fresh.Mono (Index)

structure Record where
  pc : Nat
  returns : List Base
  calls : List Nat
  deriving Repr

structure Packed where
  bodies : List (Nat × List Flat.Cell)
  entries : List Record
  deriving Repr

def record (p : Nat × Entry) : Record :=
  ⟨p.1,p.2.returns,operands p.2.code []⟩

def body (d : Defs) (i : Nat) := skeleton (emit (d i).body .ret)

def store (d : Defs) (i : Nat) := (i,Flat.write (body d i) [])

def pack (m : Module) (file : Image) : Packed :=
  ⟨m.names.eraseDups.map (store m.defs),file.map record⟩

def index : List (Nat × Code) → Index Code
  | [] => .empty
  | (i,c)::xs => (index xs).write i c

def restore (t : Index Code) (r : Record) : Option (Nat × Entry) := do
  let c ← t.read (r.pc / 6)
  let (u,[]) ← refill c r.calls | none
  return (r.pc,⟨r.returns,u⟩)

def readBodies (xs : List (Nat × List Flat.Cell)) :=
  xs.mapM fun (i,ts) => (Flat.read ts).map (Prod.mk i)

def unpack (p : Packed) : Option Image := do
  let bodies ← readBodies p.bodies
  p.entries.mapM (restore (index bodies))

theorem read_store (d : Defs) (ns : List Nat) :
    readBodies (ns.map (store d)) = some (ns.map fun i => (i,body d i)) := by
  unfold readBodies
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    simp only [List.map_cons,List.mapM_cons,ih,store,Flat.roundtrip,Option.map_some]
    rfl

def emitPacked (m : Module) := (compile m).map (pack m)

theorem indexed (d : Defs) (is : List Nat) (i) (m : i ∈ is) :
    (index (is.map fun j => (j,body d j))).read i = some (body d i) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [List.map_cons,index,Index.read_write]
    split
    next h => rw [h]
    next h => exact ih ((List.mem_cons.mp m).resolve_left h)

theorem recovers {b d} {is : List Nat} {i a e} (mem : i ∈ is) (made : instanceOf b d i a = some e) :
    restore (index (is.map fun j => (j,body d j))) (record (key i a,e)) = some (key i a,e) := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp made
  have addr : key i a / 6 = i := by cases a <;> simp only [key,tag] <;> omega
  have shape := shared b (start (d i) a) (d i).body (k := .ret) (h := .ret) rfl
  simp only [restore,record,addr,indexed d is i mem,Option.bind_eq_bind,Option.bind_some]
  rw [body,← shape,refill_operands]
  rfl

theorem restored_build (m b) :
    unpack (pack m (build m b)) = some (build m b) := by
  let t := index (m.names.eraseDups.map fun i => (i,body m.defs i))
  have all (x) (h : x ∈ build m b) : restore t (record x) = some x := by
    obtain ⟨⟨i,a⟩,req,made⟩ := List.mem_filterMap.mp h
    obtain ⟨e,hit,rfl⟩ := Option.map_eq_some_iff.mp made
    exact recovers ((request_mem ..).mp req) hit
  simp only [unpack,pack,read_store,Option.bind_eq_bind,Option.bind_some]
  change List.mapM (restore t) ((build m b).map record) = some (build m b)
  generalize build m b = xs at all ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp all
    simp [List.mapM_cons,hit,ih tail]

theorem restored {m file} (ok : compile m = some file) :
    unpack (pack m file) = some file := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact restored_build m b

theorem unpack_emit (m) : (emitPacked m).bind unpack = compile m := by
  unfold emitPacked
  cases h : compile m with
  | none => rfl
  | some file => exact restored h

theorem packed_verified (m) : Verified m ((emitPacked m).bind unpack) := by
  rw [unpack_emit]
  exact verified m

def Packed.instructions (p : Packed) := (p.bodies.map fun x => Flat.count x.2).sum
def Packed.operands (p : Packed) := (p.entries.map fun e => e.calls.length).sum

theorem body_size (m : Module) (file) :
    (pack m file).instructions ≤ 3 * volume m.defs m.names + m.names.length := by
  have bound (ns : List Nat) :
      (ns.map fun i => words (body m.defs i)).sum ≤ (ns.map (weightOf m.defs)).sum := by
    induction ns with
    | nil => exact Nat.le_refl _
    | cons i ns ih =>
      simp only [List.map_cons,List.sum_cons,body,skeleton_size] at ih ⊢
      exact Nat.add_le_add (emitted_size _ .ret) ih
  simp only [Packed.instructions,pack,List.map_map,Function.comp_def,store,Flat.count_write,
    show Flat.count [] = 0 from rfl,Nat.add_zero]
  rw [← weight_sum]
  exact Nat.le_trans (bound _) (Scc.Program.distinct _ _).2

theorem operand_size (m : Module) (b) :
    (pack m (build m b)).operands ≤ atoms.length * m.deps.calls.length := by
  let w (i : Nat) := (m.defs i).body.targets.length
  have eq (ns : List Nat) :
      (Module.mk ns m.defs).deps.calls.length = (ns.map w).sum := by
    induction ns with
    | nil => rfl
    | cons i ns ih =>
      simp only [Module.deps,List.flatMap_cons,List.length_append,List.length_map,
        List.map_cons,List.sum_cons,w] at ih ⊢
      rw [ih]
  have len : m.deps.calls.length = (m.names.map w).sum := eq _
  simp only [Packed.operands,pack,record,List.map_map,Function.comp_def,build,len]
  refine Nat.le_trans (generated_bound b m.defs _ (fun c => (operands c []).length) w ?_) ?_
  · intro i a
    simpa only [plan_calls,operands,List.length_nil,Nat.add_zero,w] using
      call_sites (plan b (start (m.defs i) a) (m.defs i).body).body .ret []
  · rw [(request_weights w _).1]
    exact Nat.mul_le_mul_left _ (Scc.Program.distinct w _).2

theorem module_exact (m : Module) :
    (∃ p, emitPacked m = some p) ↔ m.Closed ∧ ∃ r, m.Solution r := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨file,built,_⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨b,solved,_⟩ := Option.map_eq_some_iff.mp built
    exact ⟨(import_ok solved).1,_,(import_ok solved).2.2⟩
  · rintro ⟨closed,r,sol⟩
    obtain ⟨b,ok⟩ := (infer_exact ..).mpr ((m.solution closed r).mp sol).1
    simp only [emitPacked,compile,analyze,m.closed.mpr closed,↓reduceIte,ok,Option.map_some]
    exact ⟨_,rfl⟩

/-- A single inference pass provides both the artifact and the cost of
    propagation. The packed form, including a possible empty table, is
    the only input to the loader. -/
structure Report where
  packed : Option Packed
  pops : Nat

def produce (m : Module) : Report :=
  let (file,n) := measuredCompile m
  ⟨file.map (pack m),n⟩

def Report.image (r : Report) := r.packed.bind unpack

def Report.entry (r : Report) (i a) :=
  r.image.bind fun file => (load file).read (key i a)

structure Guarantees (m : Module) (out : Report) : Prop where
  success : (∃ p, out.packed = some p) ↔ m.Closed ∧ ∃ r, m.Solution r
  once : m.Closed → ∀ j ∈ m.names,
    (m.groups.filter fun xs => decide (j ∈ xs)).length = 1
  propagation : out.pops ≤ budget m.defs m.groups
  storage : ∀ p, out.packed = some p →
    p.bodies.map Prod.fst = m.names.eraseDups ∧ p.entries.length ≤ atoms.length * m.names.length ∧
    p.instructions ≤ 3 * volume m.defs m.names + m.names.length ∧
    p.operands ≤ atoms.length * m.deps.calls.length
  reload : ∀ p, out.packed = some p → ∃ file, unpack p = some file ∧ compile m = some file
  verified : Verified m out.image
  stable : ∀ ns, (∀ j, j ∈ m.names ↔ j ∈ ns) →
    out.packed.isSome = (produce ⟨ns,m.defs⟩).packed.isSome ∧
    ∀ i a, out.entry i a = (produce ⟨ns,m.defs⟩).entry i a

theorem produced (m) : (produce m).packed = emitPacked m := by
  change (measuredCompile m).1.map (pack m) = _
  rw [(propagation m).1]; rfl

theorem image_eq (m) : (produce m).image = compile m := by
  rw [Report.image,produced,unpack_emit]

/-- Public theorem for resolved unary programs. No choice of entry,
    proposed schedule, inferred scheme, or valid input is required. -/
theorem end_to_end (m) : Guarantees m (produce m) where
  success := by rw [produced,module_exact]
  once := fun h _ mem => m.once h mem
  propagation := (propagation m).2
  storage := by
    intro p ok
    rw [produced] at ok
    obtain ⟨file,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp built
    refine ⟨by simp [pack,store,Function.comp_def],?_,body_size ..,operand_size ..⟩
    simpa only [pack,List.length_map] using (finite built).2.1
  reload := by
    intro p ok
    rw [produced] at ok
    obtain ⟨file,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨_,restored built,built⟩
  verified := by rw [image_eq]; exact verified m
  stable := by
    intro ns same
    constructor
    · apply Bool.eq_iff_iff.mpr
      rw [produced,produced,Option.isSome_iff_exists,Option.isSome_iff_exists,
        module_exact,module_exact]
      cases m
      simp only [Module.Closed,same,Module.solution_congr same]
    · intro i a
      rw [Report.entry,Report.entry,image_eq,image_eq]
      exact reorder_entry same m.defs i a

end Fresh.Interval.UnionFlow.Specialize
