import Yulang.GeneralDeclarativeI65I74SurfaceS1Goal573
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Positive573
open SurfaceA1Goal570.Positive

def dupCall : Call :=
  { seedCall with site := ⟨510,534⟩, item := ⟨⟨511,520⟩,seedCall.item.value⟩ }

def dupFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nimpl ShowAtom seed:\n    our x.show_atom u = \"second\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",
    seedFile.statements.take 5 ++ [
    ⟨⟨191,243⟩,.implementation {seedImpl0 with rhs := ⟨⟨235,243⟩,"second"⟩}⟩,
    ⟨⟨245,293⟩,.role "ShowPack" "a" "x" "show_pack" ⟨267,293⟩⟩,
    ⟨⟨294,373⟩,.implementation ⟨"ShowPack",.list "a",some ⟨⟨323,341⟩,⟨"a","ShowAtom"⟩⟩,
      "show_pack","xs","u",⟨⟨367,373⟩,"pack"⟩⟩⟩,
    ⟨⟨375,414⟩,.role "Keep" "a" "x" "keep" ⟨393,414⟩⟩,
    ⟨⟨415,462⟩,.implementation {seedImpl3 with rhs := ⟨⟨456,462⟩,"kept"⟩}⟩,
    ⟨⟨464,496⟩,.recursive ⟨"loop","n",⟨482,496⟩,"next","loop","n"⟩⟩,
    ⟨⟨498,534⟩,.invocation dupCall⟩]⟩

def utfCall : Call :=
  { seedCall with site := ⟨464,488⟩, item := ⟨⟨465,474⟩,seedCall.item.value⟩ }

def utfFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"束ねる⛄\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n", seedFile.statements.take 6 ++ [
    ⟨⟨240,327⟩,.implementation {seedImpl2 with rhs := ⟨⟨313,327⟩,"束ねる⛄"⟩}⟩,
    ⟨⟨329,368⟩,.role "Keep" "a" "x" "keep" ⟨347,368⟩⟩,
    ⟨⟨369,416⟩,.implementation {seedImpl3 with rhs := ⟨⟨410,416⟩,"kept"⟩}⟩,
    ⟨⟨418,450⟩,.recursive ⟨"loop","n",⟨436,450⟩,"next","loop","n"⟩⟩,
    ⟨⟨452,488⟩,.invocation utfCall⟩]⟩

def interpolatedImpl : Impl := { seedImpl2 with rhs := ⟨⟨313,319⟩,"%{u}"⟩ }
def interpolatedFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"%{u}\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n", seedFile.statements.take 6 ++
    [⟨⟨240,319⟩,.implementation interpolatedImpl⟩] ++ seedFile.statements.drop 7⟩

theorem actual_seed_input_has_where_rhs_and_call :
    SyntaxScope seedFile ∧ CallAt seedFile 10 seedCall ∧
      (registryOrigins seedFile).map Prod.snd = [3,4,6,8] ∧
      seedImpl2.prereq = some ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ ∧
      seedImpl2.rhs.span = ⟨313,319⟩ :=
  ⟨seed_scope,seed_call,rfl,rfl,rfl⟩

theorem duplicate_input_keeps_both_original_seats :
    SyntaxScope dupFile ∧ CallAt dupFile 11 dupCall ∧
      (registryOrigins dupFile).map Prod.snd = [3,4,5,7,9] ∧
      rigidRoster dupFile "ShowAtom" 0 = [0,2] :=
  ⟨by decide +kernel,rfl,rfl,rfl⟩

theorem utf8_input_has_real_call_and_multibyte_rhs :
    SyntaxScope utfFile ∧ CallAt utfFile 10 utfCall ∧
      utfFile.text.utf8ByteSize = 489 ∧ (sourceSlice utfFile ⟨313,327⟩).length = 14 :=
  ⟨by decide +kernel,rfl,by decide +kernel,by decide +kernel⟩

theorem interpolation_bytes_are_in_the_same_fixed_domain :
    SyntaxScope interpolatedFile ∧ CallAt interpolatedFile 10 seedCall ∧
      (sourceSlice interpolatedFile ⟨313,319⟩) = (quoted "%{u}").toUTF8.data.toList := by
  exact ⟨by decide +kernel,rfl,rfl⟩

/-- All caller facts for the exact frozen S1 proposition are discharged
for off-whitelist raw inputs as well as the original positive sources.
Only the target itself is explicit and still unproved. -/
theorem apply_the_exact_S1_goal_to_five_real_inputs (fixedGoal : SurfaceS1Goal573) :
    ∃ (emit : File → Nat → Option Tape) (seed keep dup utf interp : Tape),
      (emit seedFile 10 = some seed ∧ ExactTape seedFile 10 seedCall seed) ∧
      (emit captureFile 10 = some keep ∧ ExactTape captureFile 10 captureCall keep) ∧
      (emit dupFile 11 = some dup ∧ ExactTape dupFile 11 dupCall dup) ∧
      (emit utfFile 10 = some utf ∧ ExactTape utfFile 10 utfCall utf) ∧
      (emit interpolatedFile 10 = some interp ∧ ExactTape interpolatedFile 10 seedCall interp) := by
  obtain ⟨emit,ok⟩ := fixedGoal
  obtain ⟨seed,a⟩ := ok _ _ _ actual_seed_input_has_where_rhs_and_call.1
    actual_seed_input_has_where_rhs_and_call.2.1
  obtain ⟨keep,b⟩ := ok _ _ _ capture_scope capture_call
  obtain ⟨dup,c⟩ := ok _ _ _ duplicate_input_keeps_both_original_seats.1
    duplicate_input_keeps_both_original_seats.2.1
  obtain ⟨utf,d⟩ := ok _ _ _ utf8_input_has_real_call_and_multibyte_rhs.1
    utf8_input_has_real_call_and_multibyte_rhs.2.1
  obtain ⟨interp,e⟩ := ok _ _ _ interpolation_bytes_are_in_the_same_fixed_domain.1
    interpolation_bytes_are_in_the_same_fixed_domain.2.1
  exact ⟨emit,seed,keep,dup,utf,interp,a,b,c,d,e⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Positive573
