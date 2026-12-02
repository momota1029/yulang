import Yulang.GeneralDeclarativeI65I74SurfaceS1TapeProbe573

set_option maxRecDepth 15000
set_option maxHeartbeats 7500000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
open SurfaceA1Goal570.Positive
open Probe573

private def receipt (owner lo hi : Nat) (piece : Piece) : Child :=
  ⟨owner,⟨⟨lo,hi⟩,sourceSlice seedFile ⟨lo,hi⟩⟩,piece⟩

private def children : List Child :=
  [receipt 2 59 85 .roleSignature,
    receipt 3 130 136 (.memberQuoted "seed"),
    receipt 4 182 189 (.memberQuoted "stone"),
    receipt 5 213 239 .roleSignature,
    receipt 6 269 287 (.clause ⟨"a","ShowAtom"⟩),
    receipt 6 313 319 (.memberQuoted "pack"),
    receipt 7 339 360 .roleSignature,
    receipt 8 402 408 (.memberQuoted "kept"),
    receipt 9 428 442 .recursiveExpr,
    receipt 10 456 480 .callExpr,
    receipt 10 457 466 (.listItem (.variant "seed" "one"))]

private theorem every_listed_seed_child_has_an_original_owner (e : Child) (h : e ∈ children) :
    OriginalPieceAt seedFile e.owner e.piece e.raw.span ∧ e.raw.bytes = sourceSlice seedFile e.raw.span := by
  simp only [children,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨⟨_,rfl,rfl,rfl⟩,rfl⟩

private theorem concrete_seed_key (i : Nat) (row : Located Statement)
    (h : seedFile.statements[i]? = some row) : i < 11 := by
  exact ((List.getElem?_eq_some_iff.mp h).choose : i < seedFile.statements.length)

theorem seed_probe_children_exact (e : Child) : e ∈ seedTapeProbe.children ↔
    OriginalPieceAt seedFile e.owner e.piece e.raw.span ∧ e.raw.bytes = sourceSlice seedFile e.raw.span := by
  change e ∈ children ↔ _
  constructor
  · exact every_listed_seed_child_has_an_original_owner e
  · rintro ⟨⟨row,atRow,inside,shape⟩,bytes⟩
    rcases e with ⟨i,⟨span,bs⟩,part⟩
    change seedFile.statements[i]? = some row at atRow
    change bs = sourceSlice seedFile span at bytes
    subst bs
    have hi := concrete_seed_key i row atRow
    have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have r : row = ⟨⟨0,15⟩,.enum "seed" "one"⟩ := (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> cases shape
    · have r : row = ⟨⟨16,35⟩,.enum "stone" "pebble"⟩ := (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> cases shape
    · have r : row = ⟨⟨37,85⟩,.role "ShowAtom" "a" "x" "show_atom" ⟨59,85⟩⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case roleSignature => cases shape; exact List.mem_cons_self
    · have r : row = ⟨⟨86,136⟩,.implementation seedImpl0⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case memberQuoted x =>
        have p := Located.mk.inj (show (⟨⟨130,136⟩,"seed"⟩ : Located String) = ⟨span,x⟩ from shape)
        obtain ⟨a,b⟩ := p
        subst span; subst x
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · have r : row = ⟨⟨137,189⟩,.implementation seedImpl1⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case memberQuoted x =>
        have p := Located.mk.inj (show (⟨⟨182,189⟩,"stone"⟩ : Located String) = ⟨span,x⟩ from shape)
        obtain ⟨a,b⟩ := p
        subst span; subst x
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have r : row = ⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case roleSignature => cases shape; decide +kernel
    · have r : row = ⟨⟨240,319⟩,.implementation seedImpl2⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case clause x =>
        have p := Located.mk.inj (Option.some.inj
          (show some (⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ : Located Clause) = some ⟨span,x⟩ from shape))
        obtain ⟨a,b⟩ := p
        subst span; subst x
        decide +kernel
      case memberQuoted x =>
        have p := Located.mk.inj (show (⟨⟨313,319⟩,"pack"⟩ : Located String) = ⟨span,x⟩ from shape)
        obtain ⟨a,b⟩ := p
        subst span; subst x
        decide +kernel
    · have r : row = ⟨⟨321,360⟩,.role "Keep" "a" "x" "keep" ⟨339,360⟩⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case roleSignature => cases shape; decide +kernel
    · have r : row = ⟨⟨361,408⟩,.implementation seedImpl3⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case memberQuoted x =>
        have p := Located.mk.inj (show (⟨⟨402,408⟩,"kept"⟩ : Located String) = ⟨span,x⟩ from shape)
        obtain ⟨a,b⟩ := p
        subst span; subst x
        decide +kernel
    · have r : row = ⟨⟨410,442⟩,.recursive ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case recursiveExpr => cases shape; decide +kernel
    · have r : row = ⟨⟨444,480⟩,.invocation seedCall⟩ :=
        (Option.some.inj (show some _ = some row from atRow)).symm
      subst row
      cases part <;> try contradiction
      case callExpr => cases shape; decide +kernel
      case listItem x =>
        have p := Located.mk.inj (show (⟨⟨457,466⟩,.variant "seed" "one"⟩ : Located Operand) = ⟨span,x⟩ from shape)
        obtain ⟨a,b⟩ := p
        subst span; subst x
        decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
