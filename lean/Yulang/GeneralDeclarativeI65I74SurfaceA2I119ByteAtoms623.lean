import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteToken623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Reflection622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem identifier_avoids623 {s : String} (hs : identifier s = true) (c : Char)
    (hc : (c.isAlphanum || c == '_') = false) : c ∉ s.toList := by
  unfold identifier at hs
  cases h : s.toList with
  | nil => simp
  | cons a as =>
    rw [h] at hs
    simp only [Bool.and_eq_true] at hs
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [Char.isAlphanum,hs.1.2] at hc
    · have ha := (List.all_eq_true.mp hs.2) c hm
      simp [hc] at ha

theorem string_append_avoids623 (c : Char) {a b : String}
    (ha : c ∉ a.toList) (hb : c ∉ b.toList) : c ∉ (a ++ b).toList := by
  simp [String.toList_append,ha,hb]

theorem unframe_no_first623 (s pre post : String) (c : Char) (p : List Char)
    (head : pre.toList = c::p) (no : c ∉ s.toList) : unframe s pre post = none := by
  unfold unframe
  suffices h : stripListPrefix pre.toList s.toList = none by rw [h]; rfl
  unfold stripListPrefix
  split
  · rename_i yes
    have eq := beq_iff_eq.mp yes
    rw [head] at eq
    have ht : c ∈ s.toList.take pre.toList.length := by rw [head,eq]; simp
    exact (no (List.mem_of_mem_take ht)).elim
  · rfl

private theorem unframe_first_not623 (s pre post : String) (a b : Char) (as bs : List Char)
    (hs : s.toList = a::as) (hp : pre.toList = b::bs) (hab : a ≠ b) : unframe s pre post = none := by
  unfold unframe
  have eq : stripListPrefix pre.toList s.toList = none := by
    simp [stripListPrefix,hs,hp,hab]
  rw [eq]
  rfl

theorem starts_append623 (a b : String) : (a ++ b).startsWith a = true := by
  apply String.startsWith_string_iff.mpr
  rw [String.toList_append]
  exact ⟨_,rfl⟩

private theorem starts_false_of_no_first623 (s pre : String) (c : Char) (tail : List Char)
    (p : pre.toList = c::tail) (h : c ∉ s.toList) : s.startsWith pre = false := by
  cases he : s.startsWith pre with
  | false => rfl
  | true =>
    obtain ⟨t,ht⟩ := String.startsWith_string_iff.mp he
    rw [p] at ht
    exact (h (by rw [← ht]; simp)).elim

theorem head_emit_roundtrip623 (t : Head)
    (h : (match t with | .named s | .listVar s => identifier s) = true) :
    parseHead t.emit = some t := by
  cases t with
  | named v =>
    have hn : '(' ∉ v.toList := identifier_avoids623 h '(' (by decide)
    simp [parseHead,Head.emit,unframe_no_first623 v "(list '" ")" '(' _ rfl hn,ident,h]
  | listVar v =>
    simp [parseHead,Head.emit,unframe_append623,ident,h]

theorem rhs_emit_roundtrip623 (r : Rhs) (hr : r.names = true) :
    parseRhs r.emit = some r := by
  cases r with
  | named v =>
    have hv : identifier v = true := hr
    have hn : '\'' ∉ v.toList := identifier_avoids623 hv '\'' (by decide)
    simp [parseRhs,Rhs.emit,starts_false_of_no_first623 v "'" '\'' [] rfl hn,ident,hv]
  | outVar v =>
    have hv : identifier v = true := hr
    have drop : (("'" ++ v).drop 1).copy = v := by
      change (("'" ++ v).drop 1).toString = v
      rw [one_drop_reflect]
      simp [String.toList_append]
    simp [parseRhs,Rhs.emit,starts_append623,drop,ident,hv]

theorem rhs_emit_avoids623 (c : Char) (r : Rhs) (hr : r.names = true)
    (ha : (c.isAlphanum || c == '_') = false) (hb : c ≠ '\'') :
    c ∉ r.emit.toList := by
  cases r with
  | named v => exact identifier_avoids623 hr c ha
  | outVar v => exact string_append_avoids623 c (by simpa using hb) (identifier_avoids623 hr c ha)

def receiverLex623 : Receiver → Bool
  | .singleton n t => names [n,t]
  | .bound n => identifier n

theorem receiver_emit_roundtrip623 (r : Receiver)
    (hr : receiverLex623 r = true) :
    parseReceiver r.emit = some r := by
  cases r with
  | bound n =>
    have hi : identifier n = true := hr
    have hn := identifier_avoids623 hi '[' (by decide)
    simp [parseReceiver,Receiver.emit,unframe_no_first623 n "[" "]" '[' [] rfl hn,ident,hi]
  | singleton n t =>
    simp [receiverLex623,names] at hr
    obtain ⟨hn,ht⟩ := hr
    have split := split2_clean_tokens623 ':' [':'] n t "::" rfl
      (identifier_avoids623 hn ':' (by decide)) (identifier_avoids623 ht ':' (by decide))
    have shape : (Receiver.singleton n t).emit = "[" ++ (n ++ "::" ++ t) ++ "]" := by
      simp [Receiver.emit,String.append_assoc]
    rw [shape]
    simp [parseReceiver,unframe_append623,split,ident,hn,ht]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
