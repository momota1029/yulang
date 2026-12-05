import OriginalSlice
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ChunkLayout656

open C656Fixture C656Slices
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

set_option maxRecDepth 18000
set_option cbv.maxSteps 15000000
set_option maxHeartbeats 90000000

namespace C656RawBlocks

theorem original0 : IsOriginalBlock fixture ⟨"enum e = t",⟨"a.yu",0,0,10⟩⟩ :=
  raw_slice 0 0 10 "enum e = t" (by decide) (by decide) (by cbv)

theorem original1 : IsOriginalBlock fixture ⟨"role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"",⟨"a.yu",1,12,79⟩⟩ :=
  raw_slice 1 12 79 "role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"" (by decide) (by decide) (by cbv)

theorem original2 : IsOriginalBlock fixture ⟨"role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"",⟨"a.yu",2,81,148⟩⟩ :=
  raw_slice 2 81 148 "role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"" (by decide) (by decide) (by cbv)

theorem original3 : IsOriginalBlock fixture ⟨"role P 'x:\n    type n\n    type w\n    our x.p: () -> n",⟨"a.yu",3,150,203⟩⟩ :=
  raw_slice 3 150 203 "role P 'x:\n    type n\n    type w\n    our x.p: () -> n" (by decide) (by decide) (by cbv)

theorem original4 : IsOriginalBlock fixture ⟨"impl L e",⟨"a.yu",4,205,213⟩⟩ :=
  raw_slice 4 205 213 "impl L e" (by decide) (by decide) (by cbv)

theorem original5 : IsOriginalBlock fixture ⟨"impl R e",⟨"a.yu",5,215,223⟩⟩ :=
  raw_slice 5 215 223 "impl R e" (by decide) (by decide) (by cbv)

theorem original6 : IsOriginalBlock fixture ⟨"impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t",⟨"a.yu",6,225,350⟩⟩ :=
  raw_slice 6 225 350 "impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t" (by decide) (by decide) (by cbv)

theorem original7 : IsOriginalBlock fixture ⟨"struct A 'r { f: () -> ['r] bool }",⟨"a.yu",7,352,386⟩⟩ :=
  raw_slice 7 352 386 "struct A 'r { f: () -> ['r] bool }" (by decide) (by decide) (by cbv)

theorem original8 : IsOriginalBlock fixture ⟨"act E:\n    our o: () -> bool",⟨"a.yu",8,388,416⟩⟩ :=
  raw_slice 8 388 416 "act E:\n    our o: () -> bool" (by decide) (by decide) (by cbv)

theorem original9 : IsOriginalBlock fixture ⟨"my f () = E::o()",⟨"a.yu",9,418,434⟩⟩ :=
  raw_slice 9 418 434 "my f () = E::o()" (by decide) (by decide) (by cbv)

theorem original10 : IsOriginalBlock fixture ⟨"my x = A { f: f }",⟨"a.yu",10,436,453⟩⟩ :=
  raw_slice 10 436 453 "my x = A { f: f }" (by decide) (by decide) (by cbv)

theorem original11 : IsOriginalBlock fixture ⟨"my j(k: e) = {n: j k}",⟨"a.yu",11,455,476⟩⟩ :=
  raw_slice 11 455 476 "my j(k: e) = {n: j k}" (by decide) (by decide) (by cbv)

theorem original12 : IsOriginalBlock fixture ⟨"my a = [e::t].p ()\nmy b = ({v: \\z -> \"k\"}).v (x)",⟨"a.yu",12,478,526⟩⟩ :=
  raw_slice 12 478 526 "my a = [e::t].p ()\nmy b = ({v: \\z -> \"k\"}).v (x)" (by decide) (by decide) (by cbv)

theorem fixture_windows : ∀ b ∈ blocks, IsOriginalBlock fixture b := by
  intro b mem
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact original0
  · exact original1
  · exact original2
  · exact original3
  · exact original4
  · exact original5
  · exact original6
  · exact original7
  · exact original8
  · exact original9
  · exact original10
  · exact original11
  · exact original12

theorem positive_blocks : ∀ t ∈ blocks.map (·.text), 0 < t.utf8ByteSize := by
  intro t h
  obtain ⟨b,seen,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,nonempty,bound,cut⟩ := fixture_windows b seen
  have length := congrArg ByteArray.size cut
  rw [ByteArray.size_extract,Nat.min_eq_left bound] at length
  change b.origin.hi - b.origin.lo = b.text.utf8ByteSize at length
  omega

#print axioms fixture_windows
#print axioms positive_blocks
end C656RawBlocks
