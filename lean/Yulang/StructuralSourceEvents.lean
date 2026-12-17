import Yulang.StructuralSourceBytecode

/-!
# Resolving the strict expression occurrence by occurrence

The public row forgets which site sent an operation and how many times
it was mentioned. Keep those distinctions here. The syntax reader gives
the body and a postorder list of request positions. The ordinary solver
gives a postorder event stream with the chosen input ports, request keys
and signatures. The third input is the actual addressed program.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading

open Call (Op)
open Region (Lower)
open ArrowPackets.Windows.Image (Word)

local instance : DecidableEq Word := fun x y =>
  decidable_of_iff (Instruction.lit x = Instruction.lit y)
    ⟨Instruction.lit.inj,congrArg Instruction.lit⟩

/-- A variable carries a solver port, not a lexical index. A send
carries the start offset of the operation path in the source file. -/
inductive Event where
  | lit (a : Word)
  | read (port : Nat)
  | send (site : Nat) (key : Op) (arg result : Lower)
  | join

/-- Keep omissions in the scope visible even for a bottom signature. -/
inductive Label where
  | lit (a : Word)
  | read (port : Option Nat)
  | send (key : Op) (signature : Option (Lower × Lower))
  | join
  deriving DecidableEq

def Event.label : Event → Label
  | .lit a => .lit a
  | .read port => .read (some port)
  | .send _ k x y => .send k (some (x,y))
  | .join => .join

def Event.site : Event → Option Nat
  | .send i .. => some i
  | _ => none

def Instruction.label (s : Scope) : Instruction → Label
  | .lit w => .lit w
  | .var j => .read (s.formal j)
  | .request k _ => .send k (s.signatures.lookup k)
  | .branch .. => .join

/-- Structural specification. Inspect all children in source order,
including both alternatives and the entire payload of a request. -/
def visits (s : Scope) : Expr Word → List Label
  | .lit w => [.lit w]
  | .var j => [.read (s.formal j)]
  | .ask k x => visits s x ++ [.send k (s.signatures.lookup k)]
  | .branch c x y => visits s c ++ visits s x ++ visits s y ++ [.join]

private theorem labels (s : Scope) (xs : Array Instruction) (e : Expr Word) :
    (post e xs).toList.map (Instruction.label s) =
      xs.toList.map (Instruction.label s) ++ visits s e := by
  induction e generalizing xs <;>
    simp [post,visits,Instruction.label, *,List.append_assoc]

variable (r : Reading) (ops : List Instruction) (sites : List Nat) (events : List Event)

def checkEvents : Bool :=
  r.checkCode ops && decide sites.Nodup &&
    decide (events.filterMap Event.site = sites) &&
    decide (events.map Event.label = ops.map (Instruction.label r.scope))

theorem checkEvents_iff :
    r.checkEvents ops sites events ↔
      decode ops = some r.body ∧ sites.Nodup ∧ events.filterMap Event.site = sites ∧
      ∀ j : Nat, events[j]?.map Event.label = (visits r.scope r.body)[j]? := by
  rw [checkEvents,decode_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  refine and_congr_right fun ok => ?_
  have eq : ops.map (Instruction.label r.scope) = visits r.scope r.body := by
    rw [checkCode,decide_eq_true_eq] at ok
    simpa only [ok,Array.toList_empty,List.map_nil,List.nil_append] using labels r.scope #[] r.body
  rw [eq]
  simp only [← List.getElem?_map]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h j => by rw [h],fun h => List.ext_getElem? h⟩)

variable (ok : r.checkEvents ops sites events)
include ok

theorem code : r.checkCode ops :=
  (r.decode_iff ops).mp ((r.checkEvents_iff ops sites events).mp ok).1

theorem at_pc (i : Nat) :
    events[i]?.map Event.label = ops[i]?.map (Instruction.label r.scope) := by
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [← List.getElem?_map,eq,List.getElem?_map]

theorem read_iff (i port : Nat) :
    events[i]? = some (.read port) ↔
      ∃ j, ops[i]? = some (.var j) ∧ r.scope.formal j = some port := by
  have h := r.at_pc ops sites events ok i
  cases he : events[i]? <;> cases ho : ops[i]? <;> simp [he,ho] at h ⊢
  · rename_i event op
    cases event <;> cases op <;> simp [Event.label,Instruction.label] at h ⊢
    rw [← h,Option.some.injEq]

omit ok

private def Label.isSend : Label → Bool
  | .send .. => true
  | _ => false

/-- Ordinal of the request at this program counter. Nesting matters:
the payload is visited before its enclosing request. -/
def ordinal (s : Scope) (ops : List Instruction) (pc : Nat) :=
  (((ops.map (Instruction.label s)).take pc).filter Label.isSend).length

private theorem counted (xs : List Event) :
    ((xs.map Event.label).filter Label.isSend).length = (xs.filterMap Event.site).length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp [List.filterMap_cons,List.filter_cons,Event.site,Event.label,Label.isSend,ih]

include ok

private theorem position {i site k x y} (hit : events[i]? = some (.send site k x y)) :
    sites[ordinal r.scope ops i]? = some site := by
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have pos := ((r.checkEvents_iff ops sites events).mp ok).2.2.1
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp hit
  rw [ordinal,← eq,← List.map_take,counted,← pos]
  have split := List.take_append_drop i events
  rw [List.drop_eq_getElem_cons lt,h] at split
  conv => lhs; arg 1; rw [← split]
  rw [List.filterMap_append,List.getElem?_append_right (Nat.le_refl _)]
  simp [Event.site]

private theorem sends (i : Nat) (k : Op) (x y : Lower) :
    (∃ site, events[i]? = some (.send site k x y)) ↔
      (∃ arg, ops[i]? = some (.request k arg)) ∧ r.scope.signatures.lookup k = some (x,y) := by
  have h := r.at_pc ops sites events ok i
  cases he : events[i]? <;> cases ho : ops[i]? <;> simp [he,ho] at h ⊢
  rename_i event op
  cases event <;> cases op <;> simp [Event.label,Instruction.label] at h ⊢
  obtain ⟨rfl,h⟩ := h
  simp
  intro eq
  subst k
  simp [← h]

theorem send_iff (i site : Nat) (k : Op) (x y : Lower) :
    events[i]? = some (.send site k x y) ↔
      sites[ordinal r.scope ops i]? = some site ∧
      (∃ arg, ops[i]? = some (.request k arg)) ∧ r.scope.signatures.lookup k = some (x,y) := by
  rw [← r.sends ops sites events ok]
  constructor
  · exact fun hit => ⟨r.position ops sites events ok hit,_,hit⟩
  · rintro ⟨expected,found,hit⟩
    cases Option.some.inj ((r.position ops sites events ok hit).symm.trans expected)
    exact hit

/-- The site list from the reader and the ordinary solver agree in
order, including repeated occurrences of one operation. Each site names
a single request, regardless of whether other requests share its key. -/
theorem one_send (site : Nat) :
    site ∈ sites ↔ ∃ event ∈ events, Event.site event = some site ∧
      ∀ other, other ∈ events ∧ Event.site other = some site → other = event := by
  obtain ⟨_,distinct,pos,atTree⟩ := (r.checkEvents_iff ops sites events).mp ok
  subst sites
  constructor
  · intro mem
    obtain ⟨event,inside,same⟩ := List.mem_filterMap.mp mem
    refine ⟨event,inside,same,?_⟩
    intro other another
    clear ok mem atTree
    induction events with
    | nil => contradiction
    | cons e es ih =>
      rw [List.filterMap_cons] at distinct
      rcases List.mem_cons.mp inside with rfl|inc <;>
        rcases List.mem_cons.mp another.1 with eq|ino
      · exact eq
      · rw [same] at distinct
        exact False.elim ((List.nodup_cons.mp distinct).1
          (List.mem_filterMap.mpr ⟨_,ino,another.2⟩))
      · rw [← eq,another.2] at distinct
        exact False.elim ((List.nodup_cons.mp distinct).1
          (List.mem_filterMap.mpr ⟨_,inc,same⟩))
      · apply ih _ inc ⟨ino,another.2⟩
        split at distinct
        · exact distinct
        · exact (List.nodup_cons.mp distinct).2
  · rintro ⟨_,inside,same,_⟩
    exact List.mem_filterMap.mpr ⟨_,inside,same⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading
