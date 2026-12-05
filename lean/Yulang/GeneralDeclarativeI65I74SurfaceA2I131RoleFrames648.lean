import Yulang.GeneralDeclarativeI65I74SurfaceA2I131ArgFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

def RolePartition648 (p : PackedEntry) (f : Source2) : Prop :=
  p.blocks.map PackedBlock.text = f.rows.map Row2.emit ++
    [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit]

/-- Resolve an internal declaration index through the exactly identified
visible source partition. The original file and row need not be its
internal row number. -/
theorem role_frame_at_row648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {i : Nat} {r : Row2} (atRow : f.rows[i]? = some r) :
    ∃ (before after : List PackedBlock) (b : PackedBlock),
      p.blocks = before ++ b :: after ∧ b.text = r.emit ∧ packBytePrefix648 before = f.rowAt i := by
  have hf := (List.getElem?_eq_some_iff.mp atRow).1
  have plen : p.blocks.length = f.rows.length + 2 := by
    simpa [RolePartition648] using congrArg List.length frame
  have hp : i < p.blocks.length := by omega
  let block := p.blocks[i]
  have cut : p.blocks = p.blocks.take i ++ block :: p.blocks.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hp,List.take_append_drop]
  have eq : block.text = r.emit := by
    have h := congrArg (fun (ls : List String) => ls[i]?) frame
    have h' : i < (f.rows.map Row2.emit).length := by simpa using hf
    simpa [List.getElem?_append_left h',List.getElem?_map,atRow,List.getElem?_eq_getElem hp,block] using h
  have pref :
      (p.blocks.take i).map PackedBlock.text = (f.rows.take i).map Row2.emit := by
    rw [List.map_take,frame]
    rw [List.take_append_of_le_length (by simpa using Nat.le_of_lt hf),List.map_take]
  exact ⟨p.blocks.take i,p.blocks.drop (i+1),block,cut,eq,
    prefix_sum_of_matching_text648 (p.blocks.take i) (f.rows.take i) pref⟩

/-- Literal role-token laying out is transportable from the old exact
row and line relation to the file-qualified block and original bytes. -/
theorem role_token_inside_partition648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {i : Nat} {row : Row2} (atRow : f.rows[i]? = some row)
    (ls : List String) (front token rest : String) (tail : List String)
    (layout : row.emit = String.intercalate "\n" (ls ++ (front ++ token ++ rest)::tail))
    (pos : 0 < token.utf8ByteSize) (flag : Bool) :
    AtProjectedBlock p (roleToken646 f i ls front token flag).site := by
  obtain ⟨before,after,b,parts,spell,base⟩ := role_frame_at_row648 frame atRow
  have atLine : (ls ++ (front ++ token ++ rest)::tail)[ls.length]? =
      some (front ++ token ++ rest) := by simp
  obtain ⟨lb,la,inner,isize⟩ := intercalate_row_splice645 "\n" _ _ _ atLine
  have linen : lb.utf8ByteSize = I122.linesBytes ls := by
    rw [isize,List.take_append_of_le_length (Nat.le_refl ls.length)]
    simp [I122.linesBytes,show "\n".utf8ByteSize = 1 by decide]
  have shape : b.text = (lb ++ front) ++ token ++ (rest ++ la) := by
    rw [spell,layout,inner]
    simp only [String.append_assoc]
  have main := token_inside_projected_block648 p before after b (lb++front) token (rest++la) parts shape pos
  simpa [roleToken646,partSite,I122.slice,String.utf8ByteSize_append,base,linen,Nat.add_assoc] using main

theorem role_type_window_inside648 {p : PackedEntry} {f : Source2} {bytes : ByteArray}
    (frame : RolePartition648 p f) {v : I123.LeafOrigin} {o : WrittenToken645}
    (h : RoleLeafTypeWritten646 bytes f v o) : AtProjectedBlock p o.site := by
  obtain ⟨original,same⟩ := h
  rcases same with ⟨written,hi,rfl⟩ | ⟨omitted,hr,k,mem,rfl⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit
    let prefText := I122.assocPrefix v.slot
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ ((prefText ++ v.ty.nominal ++ "") ::
          v.impl.body.toList.map bodyLine)) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,outLine,Rhs629.emit,Rhs.emit]
    have pos : 0 < v.ty.nominal.utf8ByteSize := by
      have h := original.1
      simp only [roleToken646,partSite,I122.slice] at h
      omega
    exact role_token_inside_partition648 frame hi ls prefText v.ty.nominal "" _ layout pos false
  · let ls := [v.role.header] ++ (v.role.types.take k).map typeLine
    let prefText := I122.assocPrefix v.slot
    have decomp : v.role.types =
        v.role.types.take k ++ (v.slot,some v.ty.nominal)::v.role.types.drop (k+1) := by
      have split := List.take_append_drop (k+1) v.role.types
      rw [List.take_add_one,mem] at split
      simpa [List.append_assoc] using split.symm
    have mapt : v.role.types.map typeLine =
        (v.role.types.take k).map typeLine ++ typeLine (v.slot,some v.ty.nominal)::
          (v.role.types.drop (k+1)).map typeLine := by
      simpa only [List.map_append,List.map_cons] using congrArg (List.map typeLine) decomp
    have layout : (Row2.legacy (.role v.role)).emit =
        String.intercalate "\n" (ls ++ ((prefText ++ v.ty.nominal ++ "") ::
          ((v.role.types.drop (k+1)).map typeLine ++ [v.role.signature] ++
            v.role.defaultBody.toList.map bodyLine))) := by
      simp only [Row2.emit,Decl629.emit,Role629.lines]
      rw [mapt]
      simp only [ls,prefText,typeLine,I122.assocPrefix,Option.elim_some,
        List.append_assoc,List.cons_append,String.append_assoc,String.append_empty]
    have pos : 0 < v.ty.nominal.utf8ByteSize := by
      have h := original.1
      simp only [roleToken646,partSite,I122.slice] at h
      omega
    exact role_token_inside_partition648 frame hr ls prefText v.ty.nominal "" _ layout pos true

theorem role_body_window_inside648 {p : PackedEntry} {f : Source2} {bytes : ByteArray}
    (frame : RolePartition648 p f) {v : I123.LeafOrigin} {o : WrittenToken645}
    (h : RoleLeafBodyWritten646 bytes f v o) : AtProjectedBlock p o.site := by
  let token := (Body.string v.body.text).emit
  have pos : 0 < token.utf8ByteSize := by
    have q : "\"".utf8ByteSize = 1 := rfl
    simp [token,Body.emit,String.utf8ByteSize_append,q]
  rcases h.2 with ⟨written,hi,rfl⟩ | ⟨omitted,hr,deflt,rfl⟩
  · let ls := [v.impl.header] ++ v.impl.scopes.map Scope.emit ++ v.impl.outputs.map outLine
    let prefText := bodyPrefix v.role.method
    have layout : (Row2.legacy (.impl v.impl)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Impl629.lines,ls,prefText,written,bodyLine,token]
    exact role_token_inside_partition648 frame hi ls prefText token "" [] layout pos false
  · let ls := [v.role.header] ++ v.role.types.map typeLine ++ [v.role.signature]
    let prefText := bodyPrefix v.role.method
    have layout : (Row2.legacy (.role v.role)).emit =
        String.intercalate "\n" (ls ++ [prefText ++ token ++ ""]) := by
      simp [Row2.emit,Decl629.emit,Role629.lines,ls,prefText,deflt,bodyLine,token]
    exact role_token_inside_partition648 frame hr ls prefText token "" [] layout pos true

/-- Both the explicit and default type/body tokens of the retained
role leaf fit the actual authored declaration blocks. -/
theorem role_leaf_aligned_after_partition648 {p : PackedEntry} {f : Source2}
    {bytes : ByteArray} {seed : String} {scope : Scope}
    {v : I123.LeafOrigin} {g : GroundChild} {o : WrittenLeaf645}
    (frame : RolePartition648 p f) (part : MultiHeaderPartition f)
    (src : LeafWritten f.shadow seed scope v)
    (payload : ExactChild f.shadow seed scope v g)
    (ty : RoleLeafTypeWritten646 bytes f v o.ty)
    (body : RoleLeafBodyWritten646 bytes f v o.body) :
    AlignedLeaf648 p g o := by
  obtain ⟨seat,holder,_,_,_,_⟩ := payload
  refine ⟨?_,?_,role_type_window_inside648 frame ty,role_body_window_inside648 frame body⟩
  · rw [seat]
    exact role_row_exists_after_partition648 p f frame (role_child_impl_written646 src)
  · rw [holder]
    exact role_row_exists_after_partition648 p f frame (role_child_holder_written646 part src)

/-- An inherited selected call has an actual projected declaration
row; no attempt is made to select a row on miss, ambiguity or K2. -/
theorem role_selection_aligned_after_partition648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {l r : Shape} {c : Report635}
    (h : ElectionWritten635 f l r c.election) : AlignedSelection648 p c := by
  unfold AlignedSelection648
  split
  next i eq =>
    rw [eq] at h
    obtain ⟨d,j,rr,a,b,u,v,head,_⟩ := h.2.1
    exact role_row_exists_after_partition648 p f frame head.1
  · trivial

/-- The producer root itself is anchored by its exact written impl,
even if a separately loaded producer where child provided its release. -/
theorem producer_root_aligned_after_partition648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {at_ : ProjectionAt} {x : ProducerOrigin} {b : GroundRelease}
    (written : ProducerWritten f.shadow at_ x) (released : ExactRelease f.shadow x b) :
    HasProjectedRow p b.base.root := by
  have source := written.2.2.2.1
  rw [released.1]
  cases h : f.rows[x.root]? with
  | none => simp [Source2.shadow,List.getElem?_map,h] at source
  | some row => exact role_row_exists_after_partition648 p f frame h

/-- In the role route the inherited answer already discharges the
selected declaration, producer root, retained release leaves, and ordinary
ports once the adapter's canonical partition is identified. Remaining
consumer seat/body/where windows and argument-read window are separate. -/
theorem inherited_role_identified_parts648 {p : PackedEntry} {f : Source2} {bytes : ByteArray}
    {q : Nat} {pr : ProjectionAt} {x : RawProducer} {l r : Shape} {c : Report635}
    {w : Wire635} {ol or_ : WrittenLeaf645}
    (frame : RolePartition648 p f) (part : MultiHeaderPartition f)
    (answer : AnswerWritten646 bytes q (.second f pr x l r) (.role c) (.role w ol or_)) :
    AlignedSelection648 p c ∧ HasProjectedRow p w.release.base.root ∧
      AlignedLeaf648 p w.release.left ol ∧ AlignedLeaf648 p w.release.right or_ ∧
      ∀ a ∈ w.inputs, AtProjectedBlock p a.bytes := by
  obtain ⟨internal,z,old,_,written,release,orig,eq,_⟩ := answer
  have ep : AnswerWritten635 f pr x l r c internal := old.1
  have root := producer_root_aligned_after_partition648 frame written release
  have copy := written
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,wl,wr,_,_,_⟩ := copy
  have le := release.2.2.2.2.2.1
  have ri := release.2.2.2.2.2.2.1
  have L := role_leaf_aligned_after_partition648 frame part wl le orig.1 orig.2.1
  have R := role_leaf_aligned_after_partition648 frame part wr ri orig.2.2.1 orig.2.2.2
  refine ⟨role_selection_aligned_after_partition648 frame ep.2.2.2.1,?_,?_,?_,?_⟩
  · simpa [eq,publicRole646,publicChild645] using root
  · simpa [eq,publicRole646,publicChild645,AlignedLeaf648] using L
  · simpa [eq,publicRole646,publicChild645,AlignedLeaf648] using R
  · simpa [eq,publicRole646] using physical_ports_after_partition648 p f frame l r internal ep.2.2.2.2.1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
