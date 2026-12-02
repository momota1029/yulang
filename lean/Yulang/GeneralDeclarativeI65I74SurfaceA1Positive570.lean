import Yulang.GeneralDeclarativeI65I74SurfaceA1Goal570

/-!
I-112: real source examples satisfying *all* caller premises of the
fixed C570 Prop, and typed applications of that exact Prop.
The fixed target is not proved here. This file neither implements
lowering nor derives a parser result or a K2 diagnostic.
-/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.Positive
open CommonRoleOutermostResolver (Dictionary)

def seedImpl0 : Impl := ⟨"ShowAtom",.named "seed",none,"show_atom","x","u",⟨⟨130,136⟩,"seed"⟩⟩

def seedImpl1 : Impl := ⟨"ShowAtom",.named "stone",none,"show_atom","x","u",⟨⟨182,189⟩,"stone"⟩⟩

def seedImpl2 : Impl := ⟨"ShowPack",.list "a",some ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,"show_pack","xs","u",⟨⟨313,319⟩,"pack"⟩⟩

def seedImpl3 : Impl := ⟨"Keep",.list "a",none,"keep","xs","u",⟨⟨402,408⟩,"kept"⟩⟩

def seedCall : Call := ⟨"result","show_pack",⟨456,480⟩,⟨⟨457,466⟩,.variant "seed" "one"⟩⟩

def seedFile : File := ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n", [
  ⟨⟨0,15⟩,.enum "seed" "one"⟩,
  ⟨⟨16,35⟩,.enum "stone" "pebble"⟩,
  ⟨⟨37,85⟩,.role "ShowAtom" "a" "x" "show_atom" ⟨59,85⟩⟩,
  ⟨⟨86,136⟩,.implementation seedImpl0⟩,
  ⟨⟨137,189⟩,.implementation seedImpl1⟩,
  ⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩,
  ⟨⟨240,319⟩,.implementation seedImpl2⟩,
  ⟨⟨321,360⟩,.role "Keep" "a" "x" "keep" ⟨339,360⟩⟩,
  ⟨⟨361,408⟩,.implementation seedImpl3⟩,
  ⟨⟨410,442⟩,.recursive ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩⟩,
  ⟨⟨444,480⟩,.invocation seedCall⟩]⟩

def seedElection : Election := ⟨2,some 0⟩
def seedDictionary : Dictionary := .node (key 6) [.node (key 3) []]

theorem seed_scope : SyntaxScope seedFile := by decide +kernel
theorem seed_call : CallAt seedFile 10 seedCall := rfl
theorem seed_independent_selection : Selects seedFile seedCall seedElection := by decide +kernel

theorem seed_same_dictionary : SelectsDictionary seedFile seedCall seedDictionary := by
  refine ⟨seedElection, seed_independent_selection, 6, seedImpl2, rfl, ?_⟩
  exact ⟨3, seedImpl0, rfl, rfl⟩

/-- I-112 nonvacuity application. Only the unproved target is hypothetical:
scope, actual call, and the exact nonempty source election are proved above. -/
theorem seed_uses_exact_fixed_target (target : SurfaceNoFalseRejectionA570) :
    ∃ (runner : Runner) (out : Packet) (sel : Election) (report : SelectedReport) (wire : SurfaceWire),
      runner.lower seedFile 10 = some out ∧
      SamePacket seedFile 10 seedCall out ∧
      ExactSelectedReport seedFile seedCall sel seedDictionary report ∧
      ReadsProblem out.problem 10 report wire ∧
      ReadsMarks seedFile seedCall sel wire ∧
      check runner out (.source report) (.source wire) = true := by
  obtain ⟨runner, _, accepts⟩ := target
  exact ⟨runner, accepts seedFile 10 seedCall seedDictionary
    seed_scope seed_call seed_same_dictionary⟩

def captureImpl0 : Impl := ⟨"ShowAtom",.named "seed",none,"show_atom","x","u",⟨⟨130,136⟩,"seed"⟩⟩

def captureImpl1 : Impl := ⟨"ShowAtom",.named "stone",none,"show_atom","x","u",⟨⟨182,189⟩,"stone"⟩⟩

def captureImpl2 : Impl := ⟨"ShowPack",.list "a",some ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,"show_pack","xs","u",⟨⟨313,319⟩,"pack"⟩⟩

def captureImpl3 : Impl := ⟨"Keep",.list "a",none,"keep","xs","u",⟨⟨402,408⟩,"kept"⟩⟩

def captureCall : Call := ⟨"result","keep",⟨456,472⟩,⟨⟨457,463⟩,.recCall "loop" 0⟩⟩

def captureFile : File := ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].keep ()\n", [
  ⟨⟨0,15⟩,.enum "seed" "one"⟩,
  ⟨⟨16,35⟩,.enum "stone" "pebble"⟩,
  ⟨⟨37,85⟩,.role "ShowAtom" "a" "x" "show_atom" ⟨59,85⟩⟩,
  ⟨⟨86,136⟩,.implementation captureImpl0⟩,
  ⟨⟨137,189⟩,.implementation captureImpl1⟩,
  ⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩,
  ⟨⟨240,319⟩,.implementation captureImpl2⟩,
  ⟨⟨321,360⟩,.role "Keep" "a" "x" "keep" ⟨339,360⟩⟩,
  ⟨⟨361,408⟩,.implementation captureImpl3⟩,
  ⟨⟨410,442⟩,.recursive ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩⟩,
  ⟨⟨444,472⟩,.invocation captureCall⟩]⟩

def captureElection : Election := ⟨3,none⟩
def captureDictionary : Dictionary := .node (key 8) []

theorem capture_scope : SyntaxScope captureFile := by decide +kernel
theorem capture_call : CallAt captureFile 10 captureCall := rfl
theorem capture_independent_selection : Selects captureFile captureCall captureElection := by decide +kernel

theorem capture_same_dictionary : SelectsDictionary captureFile captureCall captureDictionary := by
  refine ⟨captureElection, capture_independent_selection, 8, captureImpl3, rfl, ?_⟩
  rfl

/-- I-112 nonvacuity application. Only the unproved target is hypothetical:
scope, actual call, and the exact nonempty source election are proved above. -/
theorem capture_uses_exact_fixed_target (target : SurfaceNoFalseRejectionA570) :
    ∃ (runner : Runner) (out : Packet) (sel : Election) (report : SelectedReport) (wire : SurfaceWire),
      runner.lower captureFile 10 = some out ∧
      SamePacket captureFile 10 captureCall out ∧
      ExactSelectedReport captureFile captureCall sel captureDictionary report ∧
      ReadsProblem out.problem 10 report wire ∧
      ReadsMarks captureFile captureCall sel wire ∧
      check runner out (.source report) (.source wire) = true := by
  obtain ⟨runner, _, accepts⟩ := target
  exact ⟨runner, accepts captureFile 10 captureCall captureDictionary
    capture_scope capture_call capture_same_dictionary⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.Positive
