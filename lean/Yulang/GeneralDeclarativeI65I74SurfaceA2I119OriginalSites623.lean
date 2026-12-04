import Yulang.GeneralDeclarativeI65I74SurfaceA2I119OriginalOffsets623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

private theorem slice_relative_impl623 {bytes : ByteArray} {f : File} {q : Nat}
    {i : Nat} {d : Imp} (hc : CanonicalSource bytes f q) (hs : ImpAt f i d)
    (lead token rest : String) (split : d.emit = lead ++ token ++ rest) :
    bytes.extract (rowOffset f i + lead.utf8ByteSize)
      (rowOffset f i + lead.utf8ByteSize + token.utf8ByteSize) = token.toUTF8 := by
  obtain ⟨pre,after,form,st⟩ := factor_written_impl_source623 hc hs
  have eq : sourceText f = (pre ++ lead ++ token) ++ (rest ++ after) := by
    rw [form,split]
    simp [String.append_assoc]
  rw [hc.1,eq,← st,← String.utf8ByteSize_append]
  exact S1.extract_token (pre ++ lead) token (rest ++ after)

theorem original_release_write_sites623 {bytes : ByteArray} {f : File} {q i : Nat}
    {d : Imp} {l r : Clause} {out : String} {rhs : Rhs}
    (hc : CanonicalSource bytes f q) (hs : ImpAt f i d)
    (children : d.children = [l,r]) (outEq : d.output = some (out,rhs)) :
    let L := whereSite f i d false l
    let R := whereSite f i d true r
    let A := outputSite f i d out rhs
    L.hi < R.lo ∧ R.hi < A.lo ∧
    bytes.extract L.lo L.hi = l.emit.toUTF8 ∧
    bytes.extract R.lo R.hi = r.emit.toUTF8 ∧
    bytes.extract A.lo A.hi = rhs.emit.toUTF8 := by
  let head := "impl " ++ d.role ++ " " ++ d.head.emit ++ ":\n"
  let outLead := "    type " ++ out ++ " = "
  let body := "    our x." ++ d.method ++ " u = " ++ d.body.emit
  have whole : d.emit = head ++ l.emit ++ "\n" ++ r.emit ++ "\n" ++ outLead ++ rhs.emit ++ "\n" ++ body := by
    simp [Imp.emit,children,outEq,head,outLead,body,String.append_assoc] <;>
      simp only [← String.append_assoc] <;> rfl
  have r1 := slice_relative_impl623 hc hs head l.emit ("\n" ++ r.emit ++ "\n" ++ outLead ++ rhs.emit ++ "\n" ++ body)
    (by rw [whole]; simp [String.append_assoc])
  have r2 := slice_relative_impl623 hc hs (head ++ l.emit ++ "\n") r.emit ("\n" ++ outLead ++ rhs.emit ++ "\n" ++ body)
    (by rw [whole]; simp [String.append_assoc])
  have r3 := slice_relative_impl623 hc hs (head ++ l.emit ++ "\n" ++ r.emit ++ "\n" ++ outLead) rhs.emit ("\n" ++ body)
    (by rw [whole]; simp [String.append_assoc])
  have nl : "\n".utf8ByteSize = 1 := rfl
  have typ : "    type ".utf8ByteSize = 9 := rfl
  simp only [whereSite,outputSite,children,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · omega
  · simp only [String.utf8ByteSize_append,typ]
    omega
  · exact r1
  · simpa only [head,String.utf8ByteSize_append,nl,Nat.add_assoc] using r2
  · simpa only [head,outLead,String.utf8ByteSize_append,nl,Nat.add_assoc] using r3

theorem original_release_grant_use_site623 {bytes : ByteArray} {f : File} {q : Nat}
    {b : Call} {binding : String}
    (hc : CanonicalSource bytes f q) (hcall : f[q]? = some (.call b))
    (receiver : b.receiver = .bound binding) :
    let site := useSite f q b binding
    bytes.extract site.lo site.hi = binding.toUTF8 := by
  obtain ⟨p,form,offset⟩ := factor_canonical_consumer_source623 hc hcall
  let pre := "my " ++ b.binding ++ " = "
  let rest := "." ++ b.method ++ " ()\n"
  have eq : sourceText f = (p ++ pre ++ binding) ++ rest := by
    rw [form]
    simp [Call.emit,receiver,Receiver.emit,pre,rest,String.append_assoc]
  simp only [useSite]
  change bytes.extract (rowOffset f q+pre.utf8ByteSize)
    (rowOffset f q+pre.utf8ByteSize+binding.utf8ByteSize) = _
  rw [hc.1,eq,←offset,←String.utf8ByteSize_append]
  exact S1.extract_token (p ++ pre) binding rest

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
