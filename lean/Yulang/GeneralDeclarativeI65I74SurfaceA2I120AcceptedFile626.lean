import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Lex626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Ingress622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119PostRead623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120
open SurfaceA1Goal570 (receiverType itemType)

private theorem not_true_is_false626 {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem completed_file_shape626 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    0 < q ∧ q + 1 = f.length ∧
    (f.take (q-1)).all sourceDecl = true ∧
    ∃ pCall qCall, f[q-1]? = some (.call pCall) ∧ f[q]? = some (.call qCall) := by
  unfold realize at h
  split at h
  · contradiction
  · rename_i gate
    have ⟨size, nonzero⟩ : q+1 = f.length ∧ q ≠ 0 := by
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using not_true_is_false626 gate
    dsimp only at h
    split at h
    · contradiction
    · rename_i decls
      have pre : (f.take (q-1)).all sourceDecl = true := by
        have pre := not_true_is_false626 decls
        simp only [Bool.not_eq_false',List.all_eq_true] at pre
        rw [List.all_eq_true]
        intro row mem
        have hh := pre row mem
        cases row <;> exact hh
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨row,hp,hr⟩ := h
      cases row <;> simp only [Option.bind_eq_some_iff] at hr <;> try contradiction
      case call a =>
        obtain ⟨row,hq,hh⟩ := hr
        cases row <;> try contradiction
        case call b =>
          exact ⟨Nat.pos_of_ne_zero nonzero,size,pre,a,b,hp,hq⟩

theorem decoded_and_realized_are_canonical626 {bytes : ByteArray} {f : File}
    {q : Nat} {c : Claim} {w : Wire}
    (decoder : decode bytes = some f) (result : realize f q = some (c,w)) :
    CanonicalSource bytes f q := by
  obtain ⟨nonzero,len,decls,calls⟩ := completed_file_shape626 result
  exact ⟨decoded_bytes_are_exact bytes f decoder,nonzero,len,
    decoder_produces_lexical_file626 decoder,decls,calls⟩

theorem stem_cannot_already_know_consumer626 (q item : Nat) (hq : 0 < q) :
    known [(receiverType (q-1),.singletonList item),(itemType (q-1),.nominal item)]
      (receiverType q) = none := by
  have ⟨one,two⟩ := read_slot_distinct623 (by omega : q - 1 < q)
  simp [known,List.find?,beq_false_of_ne (Ne.symm one),beq_false_of_ne (Ne.symm two)]

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
