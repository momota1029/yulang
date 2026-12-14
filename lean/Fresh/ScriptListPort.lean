import Fresh.ScriptLayoutReplay
import Fresh.Primitive

/-! §4.7 and §5.2. A monomorphic operation can carry a list in
    either direction. Constrain the original writer before transferring
    a chunk. A receiver that already knows the representation can
    pass the same immutable value to every resumed computation. -/
namespace Fresh.ScriptList.Port
open Interval.UnionFlow Interval.UnionFlow.OpenFlow Interval.UnionFlow.OpenFlow.Builder
open ScriptLayout.Run ScriptLayout.Replay

def target (b : Base) : Interval.UnionFlow.Ty Base := fun a => Base.below a b

theorem invariant (a b : Base) : target a = target b ↔ a = b := by
  refine ⟨fun eq => Base.antisymm ?_ ?_,fun h => congrArg target h⟩
  · exact show target b a from eq ▸ Base.refl a
  · exact show target a b from eq.symm ▸ Base.refl b

/-- §3.2. Spreading a list reads its elements into a new center.
    Even an empty source contributes its declared element bound. -/
theorem spread (a b : Base) :
    (∀ xs : List Base, (∀ x ∈ xs, target a x) → ∀ x ∈ xs, target b x) ↔ a.below b := by
  exact ⟨fun h => h [a] (by simp [target]) a (.head _),
    fun ab _ ha x m => Base.trans (ha x m) ab⟩

def accepts (lo : List Base) (ports : List Base) (b : Base) :=
  lo.all (fun a => a.below b) && ports.all (fun a => a == b)

/-- A shared weak center for all payload and reply demands, even on a
    computed empty list. A general empty literal gets a fresh center. -/
theorem infer (es : List (Element Base)) (xs : List Base) (i : Nat)
    (ports : List Base) (b : Base) :
    accepts (bind es xs i).lo ports b = true ↔
      ∃ s, (bind es xs i).use ((b::ports).map fun t y => y = target t) s := by
  rw [Builder.shared]
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    List.forall_mem_map,List.forall_mem_cons]
  constructor
  · rintro ⟨fits,pins⟩
    exact ⟨target b,(apply_exact es xs _).mp fits,rfl,
      fun a m => (invariant ..).mpr (pins a m).symm⟩
  · rintro ⟨_,fits,rfl,pins⟩
    exact ⟨(apply_exact es xs _).mpr fits,fun a m => ((invariant ..).mp (pins a m)).symm⟩

variable {α : Type}

structure Conversion (α : Type) where
  tag : α → Base
  cast : Base → α → α
  fixed : ∀ b v, tag v = b → cast b v = v
  typed : ∀ b v, (tag v).below b → tag (cast b v) = b

def transfer (c : Conversion α) (b : Base) (buf : Buffer α) : Buffer α :=
  if (read buf).all (fun v => c.tag v == b) then buf
  else ⟨.leaf ((read buf).map (c.cast b)), trivial⟩

theorem transfer_read (c : Conversion α) (b : Base) (buf : Buffer α) :
    read (transfer c b buf) = (read buf).map (c.cast b) := by
  unfold transfer
  split
  · rename_i same
    exact (List.map_congr_left (fun v m => c.fixed b v
      (beq_iff_eq.mp (List.all_eq_true.mp same v m))) |>.trans (List.map_id _)).symm
  · simp [read,Chunk.flatten_exact,Chunk.items]

theorem receives (c : Conversion α) (b : Base) (buf : Buffer α)
    (lo : List Base) (ports : List Base) (accepted : accepts lo ports b)
    (covered : ∀ v ∈ read buf, c.tag v ∈ lo) :
    ∀ v ∈ read (transfer c b buf), c.tag v = b := by
  rw [transfer_read]
  intro v mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  simp only [accepts,Bool.and_eq_true,List.all_eq_true] at accepted
  exact c.typed b u (accepted.1 _ (covered u m))

theorem reuse (c : Conversion α) (b : Base) (buf : Buffer α)
    (typed : ∀ v ∈ read buf, c.tag v = b) : transfer c b buf = buf := by
  exact ite_eq_left (List.all_eq_true.mpr (fun x m => beq_iff_eq.mpr (typed x m)))

theorem forward (c : Conversion α) (b : Base) (buf : Buffer α)
    (lo : List Base) (ports : List Base) (accepted : accepts lo ports b)
    (covered : ∀ v ∈ read buf, c.tag v ∈ lo) :
    transfer c b (transfer c b buf) = transfer c b buf :=
  reuse c b _ (receives c b buf lo ports accepted covered)

theorem replies (c : Conversion α) (b : Base) (bs : List (Buffer α)) :
    Matching (Represents true)
      (bs.map fun buf => .seq ((read buf).map (c.cast b)))
      (bs.map fun buf => .seq (transfer c b buf).val) := by
  induction bs with
  | nil => exact .nil
  | cons buf bs ih =>
    rw [List.map_cons,List.map_cons,← transfer_read]
    refine .cons ?_ ih
    simp only [read,Chunk.flatten_exact,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact .list _ (transfer c b buf).property

end Fresh.ScriptList.Port
