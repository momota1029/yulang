import Fresh.UnionSharing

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
  bodies : List (Nat × Code)
  entries : List Record
  deriving Repr

def record (p : Nat × Entry) : Record :=
  ⟨p.1,p.2.returns,operands p.2.code []⟩

def body (d : Defs) (i : Nat) := skeleton (emit (d i).body .ret)

def pack (m : Module) (file : Image) : Packed :=
  ⟨m.names.eraseDups.map (fun i => (i,body m.defs i)),file.map record⟩

def index : List (Nat × Code) → Index Code
  | [] => .empty
  | (i,c)::xs => (index xs).write i c

def restore (t : Index Code) (r : Record) : Option (Nat × Entry) := do
  let c ← t.read (r.pc / 4)
  let (u,[]) ← refill c r.calls | none
  return (r.pc,⟨r.returns,u⟩)

def unpack (p : Packed) : Option Image := p.entries.mapM (restore (index p.bodies))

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
  have addr : key i a / 4 = i := by cases a <;> simp only [key,tag] <;> omega
  have shape := shared b (start (d i) a) (d i).body (k := .ret) (h := .ret) rfl
  simp only [restore,record,addr,indexed d is i mem,Option.bind_eq_bind,Option.bind_some]
  rw [body,← shape,refill_operands]
  rfl

theorem restored {m file} (ok : compile m = some file) :
    unpack (pack m file) = some file := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  let t := index (m.names.eraseDups.map fun i => (i,body m.defs i))
  have all (x) (h : x ∈ build m b) : restore t (record x) = some x := by
    obtain ⟨⟨i,a⟩,req,made⟩ := List.mem_filterMap.mp h
    obtain ⟨e,hit,rfl⟩ := Option.map_eq_some_iff.mp made
    exact recovers ((request_mem ..).mp req) hit
  change List.mapM (restore t) ((build m b).map record) = some (build m b)
  generalize build m b = xs at all ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp all
    simp [List.mapM_cons,hit,ih tail]

theorem unpack_emit (m) : (emitPacked m).bind unpack = compile m := by
  unfold emitPacked
  cases h : compile m with
  | none => rfl
  | some file => exact restored h

theorem packed_verified (m) : Verified m ((emitPacked m).bind unpack) := by
  rw [unpack_emit]
  exact verified m

end Fresh.Interval.UnionFlow.Specialize
