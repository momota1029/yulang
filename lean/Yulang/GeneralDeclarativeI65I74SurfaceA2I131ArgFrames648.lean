import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Frames648
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Alignment648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

/-- The actual argument token is in the corresponding written consumer
call, with the first/second punctuation accounted for exactly. -/
theorem call_contains_ordinary_argument648 (c : Call2) (i : Nat) (two : i = 0 ∨ i = 1) :
    ∃ after, c.emit = c.prefix i ++ (c.argument i).emit ++ after := by
  rcases two with rfl|rfl
  · refine ⟨")." ++ c.method ++ " (" ++ c.second.emit ++ ")",?_⟩
    simp [Call2.emit,Call2.prefix,Call2.argument,String.append_assoc]
  · refine ⟨")",?_⟩
    simp [Call2.emit,Call2.prefix,Call2.argument,String.append_assoc]

private theorem written_arg_size648 (a : WrittenArg) : 0 < a.emit.utf8ByteSize := by
  have colon : "::".utf8ByteSize = 2 := rfl
  have space : " ".utf8ByteSize = 1 := rfl
  have lb : "[".utf8ByteSize = 1 := rfl
  have rb : "]".utf8ByteSize = 1 := rfl
  have lc : "{".utf8ByteSize = 1 := rfl
  have rc : "}".utf8ByteSize = 1 := rfl
  have separator : ": ".utf8ByteSize = 2 := rfl
  cases a <;> simp [WrittenArg.emit,colon,space,lb,rb,lc,rc,separator] <;> omega

/-- The inherited physical ordinary argument sites align with their
actual packed call block once that block and its preceding byte sum
have been identified from original framing. -/
theorem port_inside_call_block648 (p : PackedEntry) (f : Source2) (i : Nat)
    (two : i = 0 ∨ i = 1) (before : List PackedBlock) (b : PackedBlock)
    (parts : p.blocks = before ++ [b])
    (block : b.text = f.producer.emit ++ "\n" ++ f.consumer.emit)
    (base : packBytePrefix648 before = f.rowAt f.recRow + f.recursion.emit.utf8ByteSize + 2) :
    AtProjectedBlock p (f.argSite i) := by
  obtain ⟨post,spelling⟩ := call_contains_ordinary_argument648 f.consumer i two
  let lo := f.producer.emit.utf8ByteSize+1+(f.consumer.prefix i).utf8ByteSize
  let hi := lo+(f.consumer.argument i).emit.utf8ByteSize
  have newline : "\n".utf8ByteSize = 1 := rfl
  refine ⟨before,[],b,lo,hi,parts,?_,?_,?_⟩
  · exact Nat.lt_add_of_pos_right (written_arg_size648 _)
  · rw [block,spelling]
    simp only [String.utf8ByteSize_append,newline]
    dsimp only [lo,hi]
    omega
  · simp [Source2.argSite,partSite,I122.slice,I122.linesBytes,lo,hi,base,Nat.add_assoc]

private theorem pack_size_from_text648 (blocks : List PackedBlock) :
    packBytePrefix648 blocks = ((blocks.map PackedBlock.text).map (·.utf8ByteSize+2)).sum := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp [packBytePrefix648,ih]

/-- For the role route the matching source partition settles both actual
ordinary ports, including when some declaration blocks came from other
files or an invisible row was dropped. It is the frame identification,
not the old one-file numeric ordinals, that permits the transfer. -/
theorem role_ports_after_partition648 (p : PackedEntry) (f : Source2)
    (frame : p.blocks.map PackedBlock.text = f.rows.map Row2.emit ++
      [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit])
    (i : Nat) (two : i = 0 ∨ i = 1) : AtProjectedBlock p (f.argSite i) := by
  have splitLast : p.blocks.map PackedBlock.text = (f.rows.map Row2.emit ++ [f.recursion.emit]) ++
      [f.producer.emit ++ "\n" ++ f.consumer.emit] := by simpa [List.append_assoc] using frame
  obtain ⟨before,tail,parts,mapBefore,mapTail⟩ := List.map_eq_append_iff.mp splitLast
  cases tail with
  | nil => simp at mapTail
  | cons b bs =>
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at mapTail
    obtain ⟨endText,rfl⟩ := mapTail
    have base : packBytePrefix648 before = f.rowAt f.recRow + f.recursion.emit.utf8ByteSize + 2 := by
      rw [pack_size_from_text648,mapBefore]
      simp [Source2.rowAt,Source2.recRow,List.map_map,Function.comp_def,Nat.add_assoc]
    exact port_inside_call_block648 p f i two before b parts endText base

/-- PortsWritten635 supplies the literal argument sites, independently
of any later matcher or projection phase. -/
theorem physical_ports_after_partition648 (p : PackedEntry) (f : Source2)
    (frame : p.blocks.map PackedBlock.text = f.rows.map Row2.emit ++
      [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit])
    (l r : Shape) (w : Wire635) (ports : PortsWritten635 f l r w) :
    ∀ x ∈ w.inputs, AtProjectedBlock p x.bytes := by
  obtain ⟨a,b,ins,_,_,pa,pb,_⟩ := ports
  intro x mem
  rw [ins] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · rw [pa]
    exact role_ports_after_partition648 p f frame 0 (Or.inl rfl)
  · rw [pb]
    exact role_ports_after_partition648 p f frame 1 (Or.inr rfl)

/-- Any declaration row in the same identified role partition is backed
by a projected block; no file-local interpretation of its ordinal is used. -/
theorem role_row_exists_after_partition648 (p : PackedEntry) (f : Source2)
    (frame : p.blocks.map PackedBlock.text = f.rows.map Row2.emit ++
      [f.recursion.emit,f.producer.emit ++ "\n" ++ f.consumer.emit])
    {i : Nat} {r : Row2} (row : f.rows[i]? = some r) : HasProjectedRow p i := by
  have len : p.blocks.length = f.rows.length + 2 := by
    simpa using congrArg List.length frame
  have h := (List.getElem?_eq_some_iff.mp row).1
  unfold HasProjectedRow
  apply Option.isSome_iff_exists.mpr
  have inside : i < p.blocks.length := by omega
  exact ⟨p.blocks[i], List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩⟩

/-- Generic source-spelling reduction for origin windows in a packed
declaration. Special cases need only prove literal block decomposition. -/
theorem token_inside_projected_block648 (p : PackedEntry) (before after : List PackedBlock)
    (b : PackedBlock) (pre token post : String)
    (parts : p.blocks = before ++ b :: after)
    (block : b.text = pre ++ token ++ post)
    (nonempty : 0 < token.utf8ByteSize) :
    AtProjectedBlock p (I122.slice (packBytePrefix648 before + pre.utf8ByteSize) token) := by
  refine ⟨before,after,b,pre.utf8ByteSize,pre.utf8ByteSize+token.utf8ByteSize,parts,?_,?_,?_⟩
  · omega
  · rw [block]
    simp only [String.utf8ByteSize_append]
    omega
  · simp [I122.slice,Nat.add_assoc]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
