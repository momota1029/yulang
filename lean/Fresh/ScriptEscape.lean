import Fresh.ScriptHandler

/-! Defunctionalized returns from a shallow handler. The tag is the address
    of a site that makes a closure. Its environment contains ordinary values
    and references to immutable answers, never a pointer to an arm frame. -/
namespace Fresh.ScriptEscape
open ScriptHandler Effect.Branch.Machine.Seg

variable {α : Type}

structure Answer (α : Type) where
  owner : Nat
  inner : Saved Frame
  owns : Nat → Bool
  frozen : Cells α
  reply : Nat

inductive Source where
  | cell (index : Nat)
  | answer (owner : Nat)

abbrev Field (α : Type) := Sum α (Answer α)

def read (cells : Cells (Field α)) (arms : Nat → Answer α) : Source → Field α
  | .cell i => cells i
  | .answer id => .inr (arms id)

structure Closure (α : Type) where
  tag : Nat
  fields : List (Field α)

def pack (tag : Nat) (layout : List Source) (cells : Cells (Field α))
    (arms : Nat → Answer α) : Closure α :=
  ⟨tag,layout.map (read cells arms)⟩

def project (c : Closure α) (tag i : Nat) : Option (Field α) :=
  if tag = c.tag then c.fields[i]? else none

theorem exact (tag : Nat) (layout : List Source) (cells : Cells (Field α))
    (arms : Nat → Answer α) (probe i : Nat) :
    project (pack tag layout cells arms) probe i =
      if probe = tag then layout[i]?.map (read cells arms) else none := by
  simp [project,pack,List.getElem?_map]

theorem size (tag : Nat) (layout : List Source) (cells : Cells (Field α))
    (arms : Nat → Answer α) :
    (pack tag layout cells arms).fields.length = layout.length := by
  simp [pack]

def invoke (c : Closure α) (tag i : Nat) (caller : Deck Frame) (back : Nat)
    (live : Cells α) (v : α) : Option (Deck Frame × Cells α) := do
  let .inr k ← project c tag i | none
  return (resume k.inner caller k.owner back false, restart k.owns k.frozen live k.reply v)

/-- An arm may already have returned. The previous caller's frames are
    absent. The captured windows precede a shallow return to the new caller. -/
theorem escape (tag : Nat) (layout : List Source) (cells : Cells (Field α))
    (arms : Nat → Answer α) (i : Nat) (k : Answer α)
    (field : layout[i]?.map (read cells arms) = some (.inr k))
    (caller : Deck Frame) (back : Nat) (live : Cells α) (v : α) :
    (invoke (pack tag layout cells arms) tag i caller back live v).map
      (fun x => (x.1.view,x.2)) =
    some ((saved k.inner).reverse ++ entry k.owner back false :: caller.view,
      restart k.owns k.frozen live k.reply v) := by
  simp [invoke,exact,field,ScriptHandler.stack]

/-- Both calls use the same field. Even the reply cell may have been
    overwritten by the first call. Shared updates survive between calls. -/
theorem twice (tag : Nat) (layout : List Source) (cells : Cells (Field α))
    (arms : Nat → Answer α) (i id : Nat) (field : layout[i]? = some (.answer id))
    (left right : Deck Frame) (a b : Nat) (live : Cells α) (u v : α)
    (run : Deck Frame → Cells α → Cells α) :
    let c := pack tag layout cells arms
    let k := arms id
    let after := run (resume k.inner left k.owner a false) (restart k.owns k.frozen live k.reply u)
    let both := do
      let (stack,locals) ← invoke c tag i left a live u
      invoke c tag i right b (run stack locals) v
    ∃ next, both = some (resume k.inner right k.owner b false,next) ∧
      next k.reply = v ∧
      (∀ j, j ≠ k.reply → k.owns j = true → next j = k.frozen j) ∧
      (∀ j, j ≠ k.reply → k.owns j = false → next j = after j) := by
  dsimp only
  refine ⟨_, ?_, multishot (arms id).owns (arms id).frozen live (arms id).reply u v
    (run (resume (arms id).inner left (arms id).owner a false))⟩
  simp [invoke,exact,field,read]

end Fresh.ScriptEscape
