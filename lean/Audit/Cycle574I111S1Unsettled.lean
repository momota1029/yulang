import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
open SurfaceA1Goal570.Positive

/-- The original I-111 third source: the recursive receiver uses the
literal-where role. Preserve that input before any typing decision. -/
def thirdCall : Call := {captureCall with method := "show_pack", site := ⟨456,477⟩}

def thirdFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    captureFile.statements.take 10 ++ [⟨⟨444,477⟩,.invocation thirdCall⟩]⟩

theorem third_has_actual_syntax_and_call :
    SyntaxScope thirdFile ∧ CallAt thirdFile 10 thirdCall :=
  ⟨by decide +kernel,rfl⟩

theorem third_reference_offer_stays_unsettled :
    rootOffers thirdFile "ShowPack" (.inr 9) = [(2,.unsettled)] := rfl

theorem third_reference_selection_is_not_positive (e : Election) :
    ¬ Selects thirdFile thirdCall e := by
  intro h
  have stop : false = true := h.1
  contradiction

theorem third_exact_tape_keeps_its_original_recursive_receiver :
    let t := emittedTape thirdFile 10
    ExactTape thirdFile 10 thirdCall t ∧ (⟨10,.receiverSource,9⟩ : Link) ∈ t.links := by
  let t := emittedTape thirdFile 10
  have proof : ExactTape thirdFile 10 thirdCall t :=
    executable_tape_has_every_original_field third_has_actual_syntax_and_call.1
      third_has_actual_syntax_and_call.2
  refine ⟨proof,(proof.allLinks _).2 ?_⟩
  refine ⟨thirdCall,rfl,Or.inr ⟨?_,by decide⟩⟩
  change (Sum.inr 9 : Nat ⊕ Nat) ∈ [Sum.inr 9]
  exact List.mem_cons_self

#print axioms third_has_actual_syntax_and_call
#print axioms third_reference_offer_stays_unsettled
#print axioms third_reference_selection_is_not_positive
#print axioms third_exact_tape_keeps_its_original_recursive_receiver

#eval let t := emittedTape thirdFile 10
  let owner := t.callOwner
  let bound := (t.links.filter fun a => a.owner == owner).map (fun a => (a.site,a.target))
  (t.byteLength,t.registry,bound)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
