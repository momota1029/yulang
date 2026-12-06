import Join661

namespace I137Prefix661

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def joinLines : List String → String
  | [] => ""
  | x::xs => x ++ joinLines xs

private theorem combine : ∀ xs, (∀ x ∈ xs, RootWritten x.toList) →
    xs = [] ∨ RootWritten (joinLines xs).toList := by
  intro xs
  induction xs with
  | nil => exact fun _ => Or.inl rfl
  | cons x xs ih =>
    intro all
    have one := all x (by simp)
    have rest := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    right
    rcases rest with rfl | rs
    · simpa [joinLines] using one
    · unfold joinLines
      rw [String.toList_append]
      exact ⟨by rw [List.getLast?_append,rs.1]; rfl,
        reads_append_line one.2 (Or.inr one.1) rs.2⟩

def originalBefore661 : String := "mod winner;\n\nmod spare;\n\nenum grain = sprout\n\nenum pebble = chip\n\nenum cobalt = blue\n\nenum ochre = gold\n\nrole Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"\n\nrole Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"\n\nrole Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out\n\nimpl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"\n\nimpl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"\n\nimpl Settle grain\n\nimpl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue\n\nrole Render 'x 'y:\n    our x.render: 'y -> str\n\nrole AuditOne 'x:\n    our x.audit: () -> str\n\nrole AuditPair 'x 'y:\n    our x.render: 'y -> str\n\nrole DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"\n\nrole DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"\n\nrole Unrelated 'x 'y:\n    our x.alternate: 'y -> str\n\nmy wind(v: cobalt) = {again: wind v}\n\nmy released = [grain::sprout].pack ()\n"

private def s0 : String := "mod winner;\n"
private def s1 : String := "\n"
private def s2 : String := "mod spare;\n"
private def s3 : String := "\n"
private def s4 : String := "enum grain = sprout\n"
private def s5 : String := "\n"
private def s6 : String := "enum pebble = chip\n"
private def s7 : String := "\n"
private def s8 : String := "enum cobalt = blue\n"
private def s9 : String := "\n"
private def s10 : String := "enum ochre = gold\n"
private def s11 : String := "\n"
private def s12 : String := "role Rise 'x:\n"
private def s13 : String := "    type out = cobalt\n"
private def s14 : String := "    our x.rise: () -> str\n"
private def s15 : String := "    our x.rise u = \"左の既定\"\n"
private def s16 : String := "\n"
private def s17 : String := "role Settle 'x:\n"
private def s18 : String := "    type note = ochre\n"
private def s19 : String := "    our x.settle: () -> str\n"
private def s20 : String := "    our x.settle u = \"右の既定 🌙\"\n"
private def s21 : String := "\n"
private def s22 : String := "role Pack 'x:\n"
private def s23 : String := "    type out\n"
private def s24 : String := "    type witness\n"
private def s25 : String := "    our x.pack: () -> out\n"
private def s26 : String := "\n"
private def s27 : String := "impl Rise pebble:\n"
private def s28 : String := "    type out = ochre\n"
private def s29 : String := "    our x.rise u = \"石\"\n"
private def s30 : String := "\n"
private def s31 : String := "impl Rise grain:\n"
private def s32 : String := "    type out = cobalt\n"
private def s33 : String := "    our x.rise u = \"芽\"\n"
private def s34 : String := "\n"
private def s35 : String := "impl Settle grain\n"
private def s36 : String := "\n"
private def s37 : String := "impl Pack (list 'a):\n"
private def s38 : String := "    where 'a: Rise(out = 'p)\n"
private def s39 : String := "    where 'a: Settle(note = ochre)\n"
private def s40 : String := "    type out = 'p\n"
private def s41 : String := "    type witness = list 'a::out\n"
private def s42 : String := "    our x.pack u = cobalt::blue\n"
private def s43 : String := "\n"
private def s44 : String := "role Render 'x 'y:\n"
private def s45 : String := "    our x.render: 'y -> str\n"
private def s46 : String := "\n"
private def s47 : String := "role AuditOne 'x:\n"
private def s48 : String := "    our x.audit: () -> str\n"
private def s49 : String := "\n"
private def s50 : String := "role AuditPair 'x 'y:\n"
private def s51 : String := "    our x.render: 'y -> str\n"
private def s52 : String := "\n"
private def s53 : String := "role DefaultAudit 'x:\n"
private def s54 : String := "    our x.audit: () -> str\n"
private def s55 : String := "    our x.audit u = \"既定 🦊\"\n"
private def s56 : String := "\n"
private def s57 : String := "role DefaultPair 'x 'y:\n"
private def s58 : String := "    our x.render: 'y -> str\n"
private def s59 : String := "    our x.render y = \"二項 🦊\"\n"
private def s60 : String := "\n"
private def s61 : String := "role Unrelated 'x 'y:\n"
private def s62 : String := "    our x.alternate: 'y -> str\n"
private def s63 : String := "\n"
private def s64 : String := "my wind(v: cobalt) = {again: wind v}\n"
private def s65 : String := "\n"
private def s66 : String := "my released = [grain::sprout].pack ()\n"

private def parts : List String := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66]

private theorem line0 : RootWritten s0.toList := (root_exact _).mp (by decide +kernel)
private theorem line1 : RootWritten s1.toList := (root_exact _).mp (by decide +kernel)
private theorem line2 : RootWritten s2.toList := (root_exact _).mp (by decide +kernel)
private theorem line3 : RootWritten s3.toList := (root_exact _).mp (by decide +kernel)
private theorem line4 : RootWritten s4.toList := (root_exact _).mp (by decide +kernel)
private theorem line5 : RootWritten s5.toList := (root_exact _).mp (by decide +kernel)
private theorem line6 : RootWritten s6.toList := (root_exact _).mp (by decide +kernel)
private theorem line7 : RootWritten s7.toList := (root_exact _).mp (by decide +kernel)
private theorem line8 : RootWritten s8.toList := (root_exact _).mp (by decide +kernel)
private theorem line9 : RootWritten s9.toList := (root_exact _).mp (by decide +kernel)
private theorem line10 : RootWritten s10.toList := (root_exact _).mp (by decide +kernel)
private theorem line11 : RootWritten s11.toList := (root_exact _).mp (by decide +kernel)
private theorem line12 : RootWritten s12.toList := (root_exact _).mp (by decide +kernel)
private theorem line13 : RootWritten s13.toList := (root_exact _).mp (by decide +kernel)
private theorem line14 : RootWritten s14.toList := (root_exact _).mp (by decide +kernel)
private theorem line15 : RootWritten s15.toList := (root_exact _).mp (by decide +kernel)
private theorem line16 : RootWritten s16.toList := (root_exact _).mp (by decide +kernel)
private theorem line17 : RootWritten s17.toList := (root_exact _).mp (by decide +kernel)
private theorem line18 : RootWritten s18.toList := (root_exact _).mp (by decide +kernel)
private theorem line19 : RootWritten s19.toList := (root_exact _).mp (by decide +kernel)
private theorem line20 : RootWritten s20.toList := (root_exact _).mp (by decide +kernel)
private theorem line21 : RootWritten s21.toList := (root_exact _).mp (by decide +kernel)
private theorem line22 : RootWritten s22.toList := (root_exact _).mp (by decide +kernel)
private theorem line23 : RootWritten s23.toList := (root_exact _).mp (by decide +kernel)
private theorem line24 : RootWritten s24.toList := (root_exact _).mp (by decide +kernel)
private theorem line25 : RootWritten s25.toList := (root_exact _).mp (by decide +kernel)
private theorem line26 : RootWritten s26.toList := (root_exact _).mp (by decide +kernel)
private theorem line27 : RootWritten s27.toList := (root_exact _).mp (by decide +kernel)
private theorem line28 : RootWritten s28.toList := (root_exact _).mp (by decide +kernel)
private theorem line29 : RootWritten s29.toList := (root_exact _).mp (by decide +kernel)
private theorem line30 : RootWritten s30.toList := (root_exact _).mp (by decide +kernel)
private theorem line31 : RootWritten s31.toList := (root_exact _).mp (by decide +kernel)
private theorem line32 : RootWritten s32.toList := (root_exact _).mp (by decide +kernel)
private theorem line33 : RootWritten s33.toList := (root_exact _).mp (by decide +kernel)
private theorem line34 : RootWritten s34.toList := (root_exact _).mp (by decide +kernel)
private theorem line35 : RootWritten s35.toList := (root_exact _).mp (by decide +kernel)
private theorem line36 : RootWritten s36.toList := (root_exact _).mp (by decide +kernel)
private theorem line37 : RootWritten s37.toList := (root_exact _).mp (by decide +kernel)
private theorem line38 : RootWritten s38.toList := (root_exact _).mp (by decide +kernel)
private theorem line39 : RootWritten s39.toList := (root_exact _).mp (by decide +kernel)
private theorem line40 : RootWritten s40.toList := (root_exact _).mp (by decide +kernel)
private theorem line41 : RootWritten s41.toList := (root_exact _).mp (by decide +kernel)
private theorem line42 : RootWritten s42.toList := (root_exact _).mp (by decide +kernel)
private theorem line43 : RootWritten s43.toList := (root_exact _).mp (by decide +kernel)
private theorem line44 : RootWritten s44.toList := (root_exact _).mp (by decide +kernel)
private theorem line45 : RootWritten s45.toList := (root_exact _).mp (by decide +kernel)
private theorem line46 : RootWritten s46.toList := (root_exact _).mp (by decide +kernel)
private theorem line47 : RootWritten s47.toList := (root_exact _).mp (by decide +kernel)
private theorem line48 : RootWritten s48.toList := (root_exact _).mp (by decide +kernel)
private theorem line49 : RootWritten s49.toList := (root_exact _).mp (by decide +kernel)
private theorem line50 : RootWritten s50.toList := (root_exact _).mp (by decide +kernel)
private theorem line51 : RootWritten s51.toList := (root_exact _).mp (by decide +kernel)
private theorem line52 : RootWritten s52.toList := (root_exact _).mp (by decide +kernel)
private theorem line53 : RootWritten s53.toList := (root_exact _).mp (by decide +kernel)
private theorem line54 : RootWritten s54.toList := (root_exact _).mp (by decide +kernel)
private theorem line55 : RootWritten s55.toList := (root_exact _).mp (by decide +kernel)
private theorem line56 : RootWritten s56.toList := (root_exact _).mp (by decide +kernel)
private theorem line57 : RootWritten s57.toList := (root_exact _).mp (by decide +kernel)
private theorem line58 : RootWritten s58.toList := (root_exact _).mp (by decide +kernel)
private theorem line59 : RootWritten s59.toList := (root_exact _).mp (by decide +kernel)
private theorem line60 : RootWritten s60.toList := (root_exact _).mp (by decide +kernel)
private theorem line61 : RootWritten s61.toList := (root_exact _).mp (by decide +kernel)
private theorem line62 : RootWritten s62.toList := (root_exact _).mp (by decide +kernel)
private theorem line63 : RootWritten s63.toList := (root_exact _).mp (by decide +kernel)
private theorem line64 : RootWritten s64.toList := (root_exact _).mp (by decide +kernel)
private theorem line65 : RootWritten s65.toList := (root_exact _).mp (by decide +kernel)
private theorem line66 : RootWritten s66.toList := (root_exact _).mp (by decide +kernel)

private theorem exactParts : joinLines parts = originalBefore661 := by decide +kernel
private theorem partsOK : ∀ x ∈ parts, RootWritten x.toList := by
  intro x hx
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27
  · exact line28
  · exact line29
  · exact line30
  · exact line31
  · exact line32
  · exact line33
  · exact line34
  · exact line35
  · exact line36
  · exact line37
  · exact line38
  · exact line39
  · exact line40
  · exact line41
  · exact line42
  · exact line43
  · exact line44
  · exact line45
  · exact line46
  · exact line47
  · exact line48
  · exact line49
  · exact line50
  · exact line51
  · exact line52
  · exact line53
  · exact line54
  · exact line55
  · exact line56
  · exact line57
  · exact line58
  · exact line59
  · exact line60
  · exact line61
  · exact line62
  · exact line63
  · exact line64
  · exact line65
  · exact line66


/-- Exact prefix of the independent supervisor's original entry, up to
and including the LF before the terminal line. Verified in small physical
line units and composed by the proved LF seam rule. -/
theorem actual_prefix661 : RootWritten originalBefore661.toList := by
  rw [← exactParts]
  rcases combine parts partsOK with impossible | h
  · contradiction
  · exact h

private theorem size_joined (xs : List String) :
    (joinLines xs).utf8ByteSize = (xs.map String.utf8ByteSize).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [joinLines,String.utf8ByteSize_append,ih]

theorem actual_prefix_size661 : originalBefore661.utf8ByteSize = 1145 := by
  rw [← exactParts,size_joined]
  decide +kernel

private theorem join_append (xs ys : List String) :
    joinLines (xs ++ ys) = joinLines xs ++ joinLines ys := by
  induction xs with
  | nil => simp [joinLines]
  | cons x xs ih => simp [joinLines,ih,String.append_assoc]

private def g0 : List String := [s0,s1]
private def g1 : List String := [s2,s3]
private def g2 : List String := [s4,s5]
private def g3 : List String := [s6,s7]
private def g4 : List String := [s8,s9]
private def g5 : List String := [s10,s11]
private def g6 : List String := [s12,s13,s14,s15,s16]
private def g7 : List String := [s17,s18,s19,s20,s21]
private def g8 : List String := [s22,s23,s24,s25,s26]
private def g9 : List String := [s27,s28,s29,s30]
private def g10 : List String := [s31,s32,s33,s34]
private def g11 : List String := [s35,s36]
private def g12 : List String := [s37,s38,s39,s40,s41,s42,s43]
private def g13 : List String := [s44,s45,s46]
private def g14 : List String := [s47,s48,s49]
private def g15 : List String := [s50,s51,s52]
private def g16 : List String := [s53,s54,s55,s56]
private def g17 : List String := [s57,s58,s59,s60]
private def g18 : List String := [s61,s62,s63]
private def g19 : List String := [s64,s65]
private def g20 : List String := [s66]
private def b0 : String := "mod winner;"
private def b1 : String := "mod spare;"
private def b2 : String := "enum grain = sprout"
private def b3 : String := "enum pebble = chip"
private def b4 : String := "enum cobalt = blue"
private def b5 : String := "enum ochre = gold"
private def b6 : String := "role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\""
private def b7 : String := "role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\""
private def b8 : String := "role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out"
private def b9 : String := "impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\""
private def b10 : String := "impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\""
private def b11 : String := "impl Settle grain"
private def b12 : String := "impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue"
private def b13 : String := "role Render 'x 'y:\n    our x.render: 'y -> str"
private def b14 : String := "role AuditOne 'x:\n    our x.audit: () -> str"
private def b15 : String := "role AuditPair 'x 'y:\n    our x.render: 'y -> str"
private def b16 : String := "role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\""
private def b17 : String := "role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\""
private def b18 : String := "role Unrelated 'x 'y:\n    our x.alternate: 'y -> str"
private def b19 : String := "my wind(v: cobalt) = {again: wind v}"
def oldBodyBlocks661 : List String := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19]
private theorem groups0 : joinLines g0 = b0 ++ "\n\n" := by decide +kernel
private theorem groups1 : joinLines g1 = b1 ++ "\n\n" := by decide +kernel
private theorem groups2 : joinLines g2 = b2 ++ "\n\n" := by decide +kernel
private theorem groups3 : joinLines g3 = b3 ++ "\n\n" := by decide +kernel
private theorem groups4 : joinLines g4 = b4 ++ "\n\n" := by decide +kernel
private theorem groups5 : joinLines g5 = b5 ++ "\n\n" := by decide +kernel
private theorem groups6 : joinLines g6 = b6 ++ "\n\n" := by decide +kernel
private theorem groups7 : joinLines g7 = b7 ++ "\n\n" := by decide +kernel
private theorem groups8 : joinLines g8 = b8 ++ "\n\n" := by decide +kernel
private theorem groups9 : joinLines g9 = b9 ++ "\n\n" := by decide +kernel
private theorem groups10 : joinLines g10 = b10 ++ "\n\n" := by decide +kernel
private theorem groups11 : joinLines g11 = b11 ++ "\n\n" := by decide +kernel
private theorem groups12 : joinLines g12 = b12 ++ "\n\n" := by decide +kernel
private theorem groups13 : joinLines g13 = b13 ++ "\n\n" := by decide +kernel
private theorem groups14 : joinLines g14 = b14 ++ "\n\n" := by decide +kernel
private theorem groups15 : joinLines g15 = b15 ++ "\n\n" := by decide +kernel
private theorem groups16 : joinLines g16 = b16 ++ "\n\n" := by decide +kernel
private theorem groups17 : joinLines g17 = b17 ++ "\n\n" := by decide +kernel
private theorem groups18 : joinLines g18 = b18 ++ "\n\n" := by decide +kernel
private theorem groups19 : joinLines g19 = b19 ++ "\n\n" := by decide +kernel
private theorem groups20 : joinLines g20 = "my released = [grain::sprout].pack ()" ++ "\n" := by
  decide +kernel

theorem prefix_as_blocks661 : originalBefore661 =
    String.intercalate "\n\n" oldBodyBlocks661 ++ "\n\n" ++
      "my released = [grain::sprout].pack ()" ++ "\n" := by
  have grouping : parts = g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 := rfl
  rw [← exactParts,grouping]
  simp only [join_append, oldBodyBlocks661, String.intercalate_cons_cons,
    String.intercalate_singleton, String.append_assoc,
    groups0, groups1, groups2, groups3, groups4, groups5, groups6, groups7, groups8, groups9, groups10, groups11, groups12, groups13, groups14, groups15, groups16, groups17, groups18, groups19, groups20]

def actualCommon661 : String :=
  String.intercalate "\n\n" oldBodyBlocks661 ++ "\n\n"

private def commonGroups : List String := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19

theorem actual_common_root661 : RootWritten actualCommon661.toList := by
  have split : parts = commonGroups ++ g20 := rfl
  have roots : ∀ x ∈ commonGroups, RootWritten x.toList := by
    intro x hx
    apply partsOK
    rw [split]
    exact List.mem_append_left _ hx
  have common : actualCommon661 = joinLines commonGroups := by
    simp only [actualCommon661, commonGroups, join_append, oldBodyBlocks661,
      String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc,
      groups0, groups1, groups2, groups3, groups4, groups5, groups6, groups7, groups8, groups9, groups10, groups11, groups12, groups13, groups14, groups15, groups16, groups17, groups18, groups19]
  rw [common]
  rcases combine _ roots with no | yes
  · contradiction
  · exact yes

#print axioms actual_common_root661

#print axioms prefix_as_blocks661

#print axioms actual_prefix661
#print axioms actual_prefix_size661
end I137Prefix661
