import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiPorts631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairElection633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

/-- The lexical recursive operand and its binder, without a receipt. -/
def WrittenUseAt633 (f : Source2) (i : Nat) : Prop :=
  ∃ c n, RecArgumentWritten f c n ∧ (f.consumer.argument i = .direct c n ∨
    f.consumer.argument i = .listed c n ∨ ∃ l,f.consumer.argument i = .record l c n)

theorem actual_use_source_exact633 (f : Source2) (i : Nat) :
    (∃ atSite,writtenUse f i = some atSite) ↔ WrittenUseAt633 f i := by
  unfold WrittenUseAt633
  cases eq : f.consumer.argument i <;>
    simp [writtenUse,eq,RecArgumentWritten,and_assoc,or_assoc]

private theorem shape_operand_split633 {f : Source2} {i : Nat} {s : Shape}
    (h : WrittenShape f (f.consumer.argument i) s) :
    (∃ n t,f.consumer.argument i = .atom n t) ∨ WrittenUseAt633 f i := by
  cases eq : f.consumer.argument i <;> rw [eq] at h
  · exact Or.inl ⟨_,_,rfl⟩
  · exact Or.inr (by cases h; exact ⟨_,_,by assumption,Or.inl eq⟩)
  · exact Or.inr (by cases h; exact ⟨_,_,by assumption,Or.inr (Or.inl eq)⟩)
  · exact Or.inr (by cases h; exact ⟨_,_,by assumption,Or.inr (Or.inr ⟨_,eq⟩)⟩)

private theorem use_exclusive633 {f : Source2} {i : Nat} {n t : String}
    (eq : f.consumer.argument i = .atom n t) : ¬ WrittenUseAt633 f i := by
  simp [WrittenUseAt633,eq]

/-- The one actual recursive use is exactly the one written recursive
operand alongside a nominal operand. The reverse needs the two source
shapes, because a failed use alone does not certify a nominal operand. -/
theorem single_written_use_exact633 {f : Source2} {left right : Shape}
    (a : WrittenShape f f.consumer.first left) (b : WrittenShape f f.consumer.second right) :
    (∃ loc,unique ([0,1].filterMap (writtenUse f)) = some loc) ↔
      ArgsActuallyWritten f := by
  have a' : WrittenShape f (f.consumer.argument 0) left := a
  have b' : WrittenShape f (f.consumer.argument 1) right := b
  cases xh : writtenUse f 0 with
  | none =>
    have nx : ¬ WrittenUseAt633 f 0 := fun h => by
      obtain ⟨loc,h⟩ := (actual_use_source_exact633 _ _).mpr h
      rw [xh] at h
      contradiction
    have xatom := (shape_operand_split633 a').resolve_right nx
    cases yh : writtenUse f 1 with
    | none =>
      have ny : ¬ WrittenUseAt633 f 1 := fun h => by
        obtain ⟨loc,h⟩ := (actual_use_source_exact633 _ _).mpr h
        rw [yh] at h
        contradiction
      constructor
      · intro h
        simp [xh,yh,unique] at h
      · rintro (⟨hx,_⟩ | ⟨_,hy⟩)
        · exact False.elim (nx hx)
        · exact False.elim (ny hy)
    | some y =>
      have wy := (actual_use_source_exact633 _ _).mp ⟨y,yh⟩
      exact ⟨fun _ => Or.inr ⟨xatom,wy⟩,fun _ => ⟨y,by simp [xh,yh,unique]⟩⟩
  | some x =>
    have wx := (actual_use_source_exact633 _ _).mp ⟨x,xh⟩
    cases yh : writtenUse f 1 with
    | none =>
      have ny : ¬ WrittenUseAt633 f 1 := fun h => by
        obtain ⟨loc,h⟩ := (actual_use_source_exact633 _ _).mpr h
        rw [yh] at h
        contradiction
      have yatom := (shape_operand_split633 b').resolve_right ny
      exact ⟨fun _ => Or.inl ⟨wx,yatom⟩,fun _ => ⟨x,by simp [xh,yh,unique]⟩⟩
    | some y =>
      have wy := (actual_use_source_exact633 _ _).mp ⟨y,yh⟩
      constructor
      · intro h
        simp [xh,yh,unique] at h
      · rintro (⟨_,⟨n,t,h⟩⟩ | ⟨⟨n,t,h⟩,_⟩)
        · exact False.elim ((use_exclusive633 (i := 1) h) wy)
        · exact False.elim ((use_exclusive633 (i := 0) h) wx)

/-- When the accepted wire uses precisely the real two-port scan, all
physical visit positions, byte sites, endpoints and signed inequalities
satisfy the frozen independent conclusion. -/
theorem exact_written_wire_ports633 {f : Source2} {left right : Shape} {w : MultiWire}
    (inputs : w.inputs = [port f 0 left,port f 1 right])
    (tape : w.visits = actualPairTape632 f (port f 0 left) (port f 1 right))
    (eqs : w.positional = inequalities (positionEqualities f)) :
    MultiPositionsWritten f left right w := by
  let x := port f 0 left
  let y := port f 1 right
  refine ⟨⟨x,y,inputs,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,eqs⟩
  intro s hs v seen
  have ss : s ∈ actualPairTape632 f x y := tape ▸ hs
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := computed_seat_has_written_head (seat_tape_row633 ss)
  have there : (v.position,v.argSite,v.endpoint) ∈
      s.visits.map (fun x => (x.position,x.argSite,x.endpoint)) := List.mem_map.mpr ⟨v,seen,rfl⟩
  rw [h.2] at there
  simpa only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq,x,y,port] using there

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
