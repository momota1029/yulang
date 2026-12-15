import Fresh.ScriptReceiverJoin
import Fresh.ScriptEscape

/-! §5.2–3 and §6.3. The value transferred at Yield or Finish is a tag
    and frozen cells. A tag selects a recipe in declaration order.
    Distinct leaves may share a slot. A literal requires no slot. -/
namespace Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort
open Fresh.ScriptEscape RowEq.Dispatch
open Fresh.Interval.Where (Registry Goal)

inductive Recipe where
  | literal (x : Int)
  | slot (i : Nat)
  | record (fields : List Recipe)

abbrev Store := Nat → Option Int

mutual
def eval (get : Store) : Recipe → Option Receiver
  | .literal x => some (.scalar x)
  | .slot i => (get i).map Receiver.scalar
  | .record xs => (fields get xs).map Receiver.record

def fields (get : Store) : List Recipe → Option (List Receiver)
  | [] => some []
  | x :: xs => do return (← eval get x) :: (← fields get xs)
end

-- The layout contains absolute cell indices. Code after relocation uses
-- offsets. This relation permits any ordering and any sharing of cells.
mutual
def Relocated (l : List Nat) : Recipe → Recipe → Prop
  | .literal x, .literal y => x = y
  | .slot i, .slot j => l[j]? = some i
  | .record xs, .record ys => Pairs l xs ys
  | _, _ => False

def Pairs (l : List Nat) : List Recipe → List Recipe → Prop
  | [], [] => True
  | x :: xs, y :: ys => Relocated l x y ∧ Pairs l xs ys
  | _, _ => False
end

abbrev Packet := Closure Int
def freeze (tag : Nat) (l : List Nat) (env : Nat → Int) : Packet :=
  ⟨tag, l.map fun i => .inl (env i)⟩

theorem packed (tag : Nat) (l : List Nat) (env : Nat → Int) (answers : Nat → Answer Int) :
    pack tag (l.map Source.cell) (fun i => .inl (env i)) answers = freeze tag l env := by
  simp [pack,freeze,List.map_map,Function.comp_def,ScriptEscape.read]

def fetch (p : Packet) (i : Nat) : Option Int :=
  match p.fields[i]? with
  | some (.inl v) => some v
  | _ => none

variable {l : List Nat} {tag : Nat} {env : Nat → Int}

mutual
theorem restored {x y : Recipe} (h : Relocated l x y) :
    eval (fetch (freeze tag l env)) y = eval (fun i => some (env i)) x := by
  cases x <;> cases y <;> simp only [Relocated] at h <;> try contradiction
  · cases h; rfl
  · simp [eval,fetch,freeze,List.getElem?_map,h]
  · rw [eval,eval,restoredFields h]

theorem restoredFields {xs ys : List Recipe} (h : Pairs l xs ys) :
    fields (fetch (freeze tag l env)) ys = fields (fun i => some (env i)) xs := by
  cases xs <;> cases ys <;> simp only [Pairs] at h <;> try contradiction
  · rfl
  · rw [fields,fields,restored h.1,restoredFields h.2]
end

abbrev Table := Nat → Option Recipe
def unpack (table : Table) (p : Packet) : Option Receiver := do
  let recipe ← table p.tag
  eval (fetch p) recipe

variable {table : Table} {x y : Recipe} {r : Registry} {s : Slots} {cs : RowEq.Constraints}
  {code : Bodies} {g : Goal} {ops : List Key} {t : Target} {n : Nat}

theorem transfer (entry : table tag = some y) (rel : Relocated l x y) :
    unpack table (freeze tag l env) = eval (fun i => some (env i)) x := by
  rw [← restored (tag := tag) rel]
  simp only [unpack, freeze, entry, bind, Option.bind_some]

theorem dispatch (entry : table tag = some y) (rel : Relocated l x y) :
    (unpack table (freeze tag l env)).bind (resolve r s cs code g) = some (ops,t) ↔
    ∃ u, eval (fun i => some (env i)) x = some u ∧ Warranted r s cs code g u ops t := by
  rw [transfer entry rel,Option.bind_eq_some_iff]
  simp only [RowEq.Dispatch.exact]

-- The type of the packet is a postcondition, not a guarantee that the
-- handler returns. A miss keeps the delimiter, a hit gets the bare suffix.
def Ready (table : Table) (r : Registry) (s : Slots) (cs : RowEq.Constraints)
    (code : Bodies) (g : Goal) (ops : List Key) (p : Packet) : Prop :=
  ∃ t, (unpack table p).bind (resolve r s cs code g) = some (ops,t)

def invoke (table : Table) (r : Registry) (s : Slots) (cs : RowEq.Constraints)
    (code : Bodies) (g : Goal) (arg : Int) (depth : Nat) (op : Key) (a b : Nat)
    (p : Packet) : Trace n (Option Int) :=
  match (unpack table p).bind (resolve r s cs code g) with
  | none => .ret none
  | some (_,t) => RecursiveMember.replay op a b (run t arg depth)

theorem call {q : Row n} {flow : Trace n Packet}
    (h : flow.Fits q (Ready table r s cs code g ops))
    (arg : Int) (depth : Nat) (op : Key) (a b : Nat) :
    (flow.bind (invoke table r s cs code g arg depth op a b)).Fits
      (join (MethodBody.offers ops) q) (fun _ => True) := by
  apply h.bind
  intro p ready
  obtain ⟨t,hp⟩ := ready
  simp only [invoke,hp]
  obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp hp
  exact (RowEq.Dispatch.sound selected arg depth op a b).2

theorem handler {A : Type} {action : Trace n A} {q : Row n} {P : A → Prop}
    (event : Mark n) (guard : Nat → Bool) (ret : A → Trace n Packet)
    (arm : Nat → (Nat → Trace n A) → Trace n Packet)
    (input : action.Fits (fun o => q o ∨ (o = event ∧ ∀ i, guard i = true)) P)
    (value : ∀ x, P x → (ret x).Fits q (Ready table r s cs code g ops))
    (clause : ∀ i k, guard i = true →
      (∀ j, (k j).Fits (fun o => q o ∨ (o = event ∧ ∀ z, guard z = true)) P) →
      (arm i k).Fits q (Ready table r s cs code g ops))
    (arg : Int) (depth : Nat) (op : Key) (a b : Nat) :
    ((action.handle event guard ret arm).bind (invoke table r s cs code g arg depth op a b)).Fits
      (join (MethodBody.offers ops) q) (fun _ => True) := by
  apply call (ops := ops)
  induction action with
  | ret x => exact value x input
  | ask o i k ih =>
    rw [Trace.handle]
    split
    · rename_i hit
      exact clause i k hit.2 input.2
    · rename_i miss
      exact ⟨input.1.elim id (fun h => (miss ⟨h.1,h.2 i⟩).elim),fun j => ih j (input.2 j)⟩

end Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort
