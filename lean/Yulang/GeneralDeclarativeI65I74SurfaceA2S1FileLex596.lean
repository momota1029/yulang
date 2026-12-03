import Yulang.GeneralDeclarativeI65I74SurfaceA2S1File596
import Std.Data.String.ToNat

/-! Scanner prefix laws; delimiting input is part of each lemma. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Head Operand word quoted)

def stops (p : Char → Bool) (tail : Input) : Prop :=
  (tail.head?.map p).getD false = false

theorem all_word_chars {s : String} (test : word s = true) :
    ∀ c ∈ s.toList, inWord c = true := by
  unfold word at test
  cases h : s.toList with
  | nil => simp [h] at test
  | cons a as =>
    simp only [h,Bool.and_eq_true_iff,Bool.or_eq_true_iff] at test
    intro c hc
    rcases List.mem_cons.mp hc with rfl | z
    · rcases test.1.1 with yes | yes
      · simp [inWord,Char.isAlphanum,yes]
      · simp [inWord,yes]
    · exact List.all_eq_true.mp test.1.2 c z

theorem take_run_append (p : Char → Bool) {chars tail : Input}
    (ok : ∀ c ∈ chars, p c = true) (halt : stops p tail) :
    (chars++tail).takeWhile p = chars := by
  rw [List.takeWhile_append_of_pos ok]
  cases tail with
  | nil => simp
  | cons c cs =>
    change p c = false at halt
    simp [halt]

theorem drop_run_append (p : Char → Bool) {chars tail : Input}
    (ok : ∀ c ∈ chars, p c = true) (halt : stops p tail) :
    (chars++tail).dropWhile p = tail := by
  rw [List.dropWhile_append_of_pos ok]
  cases tail with
  | nil => rfl
  | cons c cs =>
    change p c = false at halt
    simp [halt]

@[simp] theorem eat_append (s : String) (tail : Input) :
    eat s (s.toList ++ tail) = some tail :=
  prefix_append s.toList tail

theorem scan_word_spelling {s : String} {tail : Input}
    (ok : word s = true) (halt : stops inWord tail) :
    scanWord (s.toList ++ tail) = some (s,tail) := by
  unfold scanWord
  rw [take_run_append _ (all_word_chars ok) halt, drop_run_append _ (all_word_chars ok) halt]
  simp [ok]

theorem scan_nat_spelling (n : Nat) {tail : Input}
    (halt : stops Char.isDigit tail) :
    scanNatural ((toString n).toList ++ tail) = some (n,tail) := by
  change scanNatural ((Nat.repr n).toList ++ tail) = _
  have ht : ∀ c ∈ (Nat.repr n).toList, c.isDigit = true := by
    simpa only [Nat.toList_repr] using
      fun c (h : c ∈ Nat.toDigits 10 n) => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  unfold scanNatural
  rw [take_run_append _ ht halt, drop_run_append _ ht halt, String.ofList_toList, Nat.toNat?_repr]
  rfl

theorem scan_quoted_spelling {s : String} (test : s.toList.all inBody = true)
    (tail : Input) : scanQuoted ((quoted s).toList ++ tail) = some (s,tail) := by
  have good := List.all_eq_true.mp test
  have ch : (String.singleton '"').toList = "\"".toList := rfl
  have h : stops inBody ("\"".toList ++ tail) := by
    change inBody '"' = false
    decide
  simp only [scanQuoted,quoted,String.toList_append,List.append_assoc,ch,eat_append]
  change (do
    let t ← eat "\"" ((s.toList ++ ("\"".toList ++ tail)).dropWhile inBody)
    pure (String.ofList ((s.toList ++ ("\"".toList ++ tail)).takeWhile inBody),t)) = _
  rw [take_run_append _ good h, drop_run_append _ good h, eat_append]
  simp

theorem ordinary_word_not_quote {s : String} {tail : Input} (ok : word s = true) :
    (s.toList ++ tail).head? ≠ some '\'' := by
  have all := all_word_chars ok
  cases h : s.toList with
  | nil => simp [word,h] at ok
  | cons c cs =>
    change (c :: cs ++ tail).head? ≠ some '\''
    intro eq
    have hit : c = '\'' := Option.some.inj eq
    have yes := all c (by simp [h])
    rw [hit] at yes
    contradiction

theorem ordinary_word_not_parens {s : String} {tail : Input} (ok : word s = true) :
    ((s.toList ++ tail).head? == some '(') = false := by
  have all := all_word_chars ok
  cases h : s.toList with
  | nil => simp [word,h] at ok
  | cons c cs =>
    have yes := all c (by simp [h])
    change (some c == some '(') = false
    cases test : (some c == some '(') with
    | false => rfl
    | true =>
      have hit : c = '(' := by simpa using test
      rw [hit] at yes
      contradiction

theorem scan_type_spelling {t : TypePiece} {tail : Input}
    (ok : rhsWord t) (halt : stops inWord tail) :
    scanType (t.spell.toList ++ tail) = some (t,tail) := by
  cases t with
  | named n =>
    change word n = true at ok
    unfold TypePiece.spell
    have h := ordinary_word_not_quote (tail := tail) ok
    have run := scan_word_spelling ok halt
    cases form : n.toList ++ tail with
    | nil => simp [form,scanWord,word] at run
    | cons a as =>
      have ne : a ≠ '\'' := by
        intro e
        apply h
        simp [form,e]
      rw [form] at run
      simp [scanType,ne,run]
  | outVar n =>
    change word n = true at ok
    have hn : ("'".toList : List Char) = ['\''] := rfl
    simp only [TypePiece.spell,String.toList_append,hn,List.singleton_append]
    change (do let (b,s) ← scanWord (n.toList++tail); pure (TypePiece.outVar b,s)) = _
    rw [scan_word_spelling ok halt]
    rfl

def LexHead : Head → Prop
  | .named n | .list n => word n = true

theorem scan_head_spelling {d : Head} {tail : Input}
    (ok : LexHead d) (halt : stops inWord tail) :
    scanHead ((SurfaceA1Goal570.spelling d).toList ++ tail) = some (d,tail) := by
  cases d with
  | named n =>
    change word n = true at ok
    unfold scanHead SurfaceA1Goal570.spelling
    rw [ordinary_word_not_parens ok]
    change (do let (b,s) ← scanWord (n.toList++tail); pure (Head.named b,s)) = _
    rw [scan_word_spelling ok halt]
    rfl
  | list b =>
    change word b = true at ok
    have hlt : stops inWord (")".toList ++ tail) := by
      change inWord ')' = false
      decide
    simp only [SurfaceA1Goal570.spelling,String.toList_append,List.append_assoc,scanHead]
    have pref : (("(list '".toList ++ (b.toList ++ (")".toList ++ tail))).head? == some '(') = true := rfl
    rw [pref]
    change (do
      let s ← eat "(list '" ("(list '".toList ++ (b.toList ++ (")".toList ++ tail)))
      let (u,s) ← scanWord s
      let s ← eat ")" s
      pure (Head.list u,s)) = _
    rw [eat_append]
    change (do
      let (u,s) ← scanWord (b.toList ++ (")".toList ++ tail))
      let s ← eat ")" s
      pure (Head.list u,s)) = _
    rw [scan_word_spelling ok hlt]
    change (do let s ← eat ")" (")".toList ++ tail); pure (Head.list b,s)) = _
    rw [eat_append]
    rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
