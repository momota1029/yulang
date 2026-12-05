import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem decode_text651 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = _
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  cases s
  rfl

theorem frame_terminal651 (s : String) : unframe (s ++ "\n") "" "\n" = some s := by
  simp [unframe, stripListPrefix, String.toList_append, List.reverse_append]

private def safePrefix : List Char → Bool
  | [] => true
  | c :: cs => (c != '\n' || cs.headD '\n' != '\n') && safePrefix cs

private theorem split_prefix (xs ys rev : List Char) (n : Nat) (h : safePrefix xs = true) :
    divide (xs.length+1+n) ['\n','\n'] (xs ++ ['\n','\n'] ++ ys) rev =
      (rev.reverse ++ xs) :: divide n ['\n','\n'] ys [] := by
  induction xs generalizing rev with
  | nil => simp [divide, Nat.add_comm]
  | cons x xs ih =>
    have both : ((x != '\n' || xs.headD '\n' != '\n') = true) ∧ safePrefix xs = true := by
      simpa only [safePrefix,Bool.and_eq_true] using h
    have ntake : ((x :: xs ++ ['\n','\n'] ++ ys).take 2 == ['\n','\n']) = false := by
      rcases xs with _ | ⟨y,ys'⟩
      · simpa using both.1
      · simpa using (show x = '\n' → y ≠ '\n' from by
          have hx : x ≠ '\n' ∨ y ≠ '\n' := by simpa using both.1
          intro e; exact hx.resolve_left (by simp [e]))
    have fuel : (x::xs).length+1+n = (xs.length+1+n)+1 := by simp; omega
    rw [fuel]
    simp only [List.cons_append,divide, List.length_cons, List.length_nil, Nat.zero_add] at ntake ⊢
    rw [ntake]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih (x::rev) both.2]
    simp [List.reverse_cons,List.append_assoc]

private def chunks (ss : List (List Char)) (tail : List Char) : List Char :=
  ss.foldr (fun cs acc => cs ++ ['\n','\n'] ++ acc) tail

private theorem split_chunks (ss : List (List Char)) (tail : List Char) (n : Nat)
    (h : ss.all safePrefix = true) :
    divide ((chunks ss tail).length + n) ['\n','\n'] (chunks ss tail) [] =
      ss ++ divide (tail.length + ss.length + n) ['\n','\n'] tail [] := by
  induction ss generalizing n with
  | nil => rfl
  | cons head rest ih =>
    have all : safePrefix head = true ∧ rest.all safePrefix = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using h
    change divide ((head ++ ['\n','\n'] ++ chunks rest tail).length + n) ['\n','\n']
      (head ++ ['\n','\n'] ++ chunks rest tail) [] = _
    have fuel : (head ++ ['\n','\n'] ++ chunks rest tail).length+n =
        head.length+1+((chunks rest tail).length+(n+1)) := by simp; omega
    rw [fuel, split_prefix _ _ _ _ all.1,ih (n+1) all.2]
    simp only [List.reverse_nil,List.nil_append,List.cons_append,List.length_cons]
    have count : tail.length + rest.length + (n + 1) = tail.length + (rest.length + 1) + n := by omega
    rw [count]

set_option maxRecDepth 9000
set_option maxHeartbeats 18000000

private def joinText (xs : List String) (last : String) : String :=
  xs.foldr (fun st acc => st ++ "\n\n" ++ acc) last

private theorem joined_chars (xs : List String) (last : String) :
    (joinText xs last).toList = chunks (xs.map String.toList) last.toList := by
  induction xs with
  | nil => rfl
  | cons str rest ih =>
    change (str ++ "\n\n" ++ joinText rest last).toList = _
    simp [String.toList_append,ih,chunks]

private theorem split_joined (xs : List String) (last : String)
    (h : (xs.map String.toList).all safePrefix = true)
    (final : divide (last.toList.length + xs.length) ['\n','\n'] last.toList [] = [last.toList]) :
    splitAll (joinText xs last) "\n\n" = xs ++ [last] := by
  unfold splitAll
  rw [joined_chars]
  have split := split_chunks (xs.map String.toList) last.toList 0 h
  simp only [Nat.add_zero,List.length_map] at split
  change (divide (chunks (List.map String.toList xs) last.toList).length ['\n','\n']
    (chunks (List.map String.toList xs) last.toList) []).map String.ofList = _
  rw [split,final]
  simp [List.map_map]

def auditEntryText : String := include_str "../../notes/design/i136-c651/fixtures/entry.yu"
def auditEntry : OriginalFile := ⟨"entry.yu",auditEntryText.toUTF8⟩
private theorem literal_fragment651 (pre mid post : String) :
    (pre ++ mid ++ post).toByteArray.extract pre.utf8ByteSize (pre.utf8ByteSize+mid.utf8ByteSize) =
      mid.toByteArray := by
  simp only [String.toByteArray_append,← String.size_toByteArray]
  rw [ByteArray.extract_append]
  simp only [ByteArray.size_append,Nat.sub_self]
  rw [show pre.toByteArray.size - (pre.toByteArray.size + mid.toByteArray.size) = 0 by omega,
    ByteArray.extract_same,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right rfl rfl

private theorem literal_site651 (path pre mid post : String) (r : Nat) (h : 0 < mid.utf8ByteSize) :
    IsOriginalBlock ⟨path,(pre ++ mid ++ post).toUTF8⟩
      ⟨mid,⟨path,r,pre.utf8ByteSize,pre.utf8ByteSize+mid.utf8ByteSize⟩⟩ := by
  refine ⟨rfl,by dsimp; omega,?_,literal_fragment651 pre mid post⟩
  simp only [String.toUTF8_eq_toByteArray, String.size_toByteArray, String.utf8ByteSize_append,
    Nat.le_add_right]

private def literal_blocks651 (path : String) : List String → Nat → Nat → List Block
  | [], _,_ => []
  | s::ss,r,i => ⟨s,⟨path,r,i,i+s.utf8ByteSize⟩⟩ ::
    literal_blocks651 path ss (r+1) (i+s.utf8ByteSize+2)

private theorem literal_sites651 (path : String) (xs : List String) (last pre : String) (r : Nat)
    (h : ∀ s ∈ xs, 0 < s.utf8ByteSize) (hLast : 0 < last.utf8ByteSize) :
    ∀ b ∈ literal_blocks651 path (xs++[last]) r pre.utf8ByteSize,
      IsOriginalBlock ⟨path,(pre ++ joinText xs last ++ "\n").toUTF8⟩ b := by
  induction xs generalizing pre r with
  | nil =>
    intro b hb
    simp only [List.nil_append,literal_blocks651,List.mem_singleton] at hb
    subst b
    exact literal_site651 path pre last "\n" r hLast
  | cons a rest ih =>
    intro b hb
    simp only [List.cons_append,literal_blocks651,List.mem_cons] at hb
    have joinEq : pre ++ joinText (a :: rest) last ++ "\n" =
      pre ++ a ++ ("\n\n" ++ joinText rest last ++ "\n") := by
      change pre ++ (a ++ "\n\n" ++ joinText rest last) ++ "\n" = _
      simp only [String.append_assoc]
    rw [joinEq]
    rcases hb with rfl | restMem
    · exact literal_site651 path pre a _ r (h a (by simp))
    · have off : (pre ++ a ++ "\n\n").utf8ByteSize = pre.utf8ByteSize+a.utf8ByteSize+2 := by
        rw [String.utf8ByteSize_append,String.utf8ByteSize_append]
        rfl
      have tail :=
        ih (pre ++ a ++ "\n\n") (r+1) (fun s ms => h s (List.mem_cons_of_mem a ms)) b (off ▸ restMem)
      have eq : pre ++ a ++ ("\n\n" ++ joinText rest last ++ "\n") =
          pre ++ a ++ "\n\n" ++ joinText rest last ++ "\n" := by
        simp only [String.append_assoc]
      rw [eq]
      exact tail

private def auditEntryPrefix : List String := [
  "mod winner;",
  "mod spare;",
  "enum grain = sprout",
  "enum pebble = chip",
  "enum cobalt = blue",
  "enum ochre = gold",
  "role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",
  "role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",
  "role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",
  "impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",
  "impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",
  "impl Settle grain",
  "impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",
  "role Render 'x 'y:\n    our x.render: 'y -> str",
  "role AuditOne 'x:\n    our x.audit: () -> str",
  "role AuditPair 'x 'y:\n    our x.render: 'y -> str",
  "role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",
  "role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",
  "role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",
  "my wind(v: cobalt) = {again: wind v}"]
private def auditEntryTail : String := "my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)"
private def auditEntryBody : String := joinText auditEntryPrefix auditEntryTail
private def auditEntryParts : List String := auditEntryPrefix ++ [auditEntryTail]
def auditEntryBlocks : List Block := [
  ⟨"mod winner;",⟨"entry.yu",0,0,11⟩⟩,
  ⟨"mod spare;",⟨"entry.yu",1,13,23⟩⟩,
  ⟨"enum grain = sprout",⟨"entry.yu",2,25,44⟩⟩,
  ⟨"enum pebble = chip",⟨"entry.yu",3,46,64⟩⟩,
  ⟨"enum cobalt = blue",⟨"entry.yu",4,66,84⟩⟩,
  ⟨"enum ochre = gold",⟨"entry.yu",5,86,103⟩⟩,
  ⟨"role Rise 'x:\n    type out = cobalt\n    our x.rise: () -> str\n    our x.rise u = \"左の既定\"",⟨"entry.yu",6,105,200⟩⟩,
  ⟨"role Settle 'x:\n    type note = ochre\n    our x.settle: () -> str\n    our x.settle u = \"右の既定 🌙\"",⟨"entry.yu",7,202,308⟩⟩,
  ⟨"role Pack 'x:\n    type out\n    type witness\n    our x.pack: () -> out",⟨"entry.yu",8,310,379⟩⟩,
  ⟨"impl Rise pebble:\n    type out = ochre\n    our x.rise u = \"石\"",⟨"entry.yu",9,381,444⟩⟩,
  ⟨"impl Rise grain:\n    type out = cobalt\n    our x.rise u = \"芽\"",⟨"entry.yu",10,446,509⟩⟩,
  ⟨"impl Settle grain",⟨"entry.yu",11,511,528⟩⟩,
  ⟨"impl Pack (list 'a):\n    where 'a: Rise(out = 'p)\n    where 'a: Settle(note = ochre)\n    type out = 'p\n    type witness = list 'a::out\n    our x.pack u = cobalt::blue",⟨"entry.yu",12,530,696⟩⟩,
  ⟨"role Render 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",13,698,744⟩⟩,
  ⟨"role AuditOne 'x:\n    our x.audit: () -> str",⟨"entry.yu",14,746,790⟩⟩,
  ⟨"role AuditPair 'x 'y:\n    our x.render: 'y -> str",⟨"entry.yu",15,792,841⟩⟩,
  ⟨"role DefaultAudit 'x:\n    our x.audit: () -> str\n    our x.audit u = \"既定 🦊\"",⟨"entry.yu",16,843,925⟩⟩,
  ⟨"role DefaultPair 'x 'y:\n    our x.render: 'y -> str\n    our x.render y = \"二項 🦊\"",⟨"entry.yu",17,927,1013⟩⟩,
  ⟨"role Unrelated 'x 'y:\n    our x.alternate: 'y -> str",⟨"entry.yu",18,1015,1067⟩⟩,
  ⟨"my wind(v: cobalt) = {again: wind v}",⟨"entry.yu",19,1069,1105⟩⟩,
  ⟨"my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)",⟨"entry.yu",20,1107,1202⟩⟩]

private theorem auditEntryFrame : unframe auditEntryText "" "
" = some auditEntryBody := by
  have same : auditEntryBody ++ "
" = auditEntryText := by decide +kernel
  rw [← same,frame_terminal651]

private theorem auditEntrySplit : splitAll auditEntryBody "

" = auditEntryParts := by
  apply split_joined
  · decide +kernel
  · decide +kernel

theorem auditEntry_blocks_written : BlocksWritten auditEntry auditEntryBlocks := by
  refine ⟨auditEntryText,auditEntryBody,decode_text651 _,auditEntryFrame,?_⟩
  rw [auditEntrySplit]
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,?_⟩
  intro b hb
  have stored : auditEntryBlocks = literal_blocks651 "entry.yu" (auditEntryPrefix ++ [auditEntryTail]) 0 0 := rfl
  rw [stored] at hb
  have safe : ∀ t ∈ auditEntryPrefix, 0 < t.utf8ByteSize := by
    intro t ht
    simp only [auditEntryPrefix,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have original := literal_sites651 "entry.yu" auditEntryPrefix auditEntryTail "" 0
    safe (by decide +kernel) b hb
  have same : auditEntryBody ++ "\n" = auditEntryText := by decide +kernel
  change IsOriginalBlock ⟨"entry.yu", auditEntryText.toUTF8⟩ b
  rw [← same]
  simpa only [String.empty_append,auditEntryBody] using original

def auditWinnerText : String := include_str "../../notes/design/i136-c651/fixtures/winner.yu"
def auditWinner : OriginalFile := ⟨"winner.yu",auditWinnerText.toUTF8⟩
private def auditWinnerPrefix : List String := [
  ]
private def auditWinnerTail : String := "our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\""
private def auditWinnerBody : String := joinText auditWinnerPrefix auditWinnerTail
private def auditWinnerParts : List String := auditWinnerPrefix ++ [auditWinnerTail]
def auditWinnerBlocks : List Block := [
  ⟨"our impl Render ({slot: 'a}) cobalt:\n    our x.render y = \"選定 🌠\"",⟨"winner.yu",0,0,71⟩⟩]

private theorem auditWinnerFrame : unframe auditWinnerText "" "
" = some auditWinnerBody := by
  have same : auditWinnerBody ++ "
" = auditWinnerText := by decide +kernel
  rw [← same,frame_terminal651]

private theorem auditWinnerSplit : splitAll auditWinnerBody "

" = auditWinnerParts := by
  apply split_joined
  · decide +kernel
  · decide +kernel

theorem auditWinner_blocks_written : BlocksWritten auditWinner auditWinnerBlocks := by
  refine ⟨auditWinnerText,auditWinnerBody,decode_text651 _,auditWinnerFrame,?_⟩
  rw [auditWinnerSplit]
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,?_⟩
  intro b hb
  have stored : auditWinnerBlocks = literal_blocks651 "winner.yu" (auditWinnerPrefix ++ [auditWinnerTail]) 0 0 := rfl
  rw [stored] at hb
  have safe : ∀ t ∈ auditWinnerPrefix, 0 < t.utf8ByteSize := by
    intro t ht
    cases ht
  have original := literal_sites651 "winner.yu" auditWinnerPrefix auditWinnerTail "" 0
    safe (by decide +kernel) b hb
  have same : auditWinnerBody ++ "\n" = auditWinnerText := by decide +kernel
  change IsOriginalBlock ⟨"winner.yu", auditWinnerText.toUTF8⟩ b
  rw [← same]
  simpa only [String.empty_append,auditWinnerBody] using original

def auditBadText : String := include_str "../../notes/design/i136-c651/fixtures/1-my-extra.yu"
def auditBad : OriginalFile := ⟨"spare.yu",auditBadText.toUTF8⟩
private def auditBadPrefix : List String := [
  "my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\""]
private def auditBadTail : String := "my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\""
private def auditBadBody : String := joinText auditBadPrefix auditBadTail
private def auditBadParts : List String := auditBadPrefix ++ [auditBadTail]
def auditBadBlocks : List Block := [
  ⟨"my impl AuditOne grain:\n    our x.audit u = \"先頭 🐚\"",⟨"spare.yu",0,0,57⟩⟩,
  ⟨"my impl AuditOne pebble:\n    our x.audit u = \"正しい 🧭\"\n    our x.wrong u = \"余分 λ\"",⟨"spare.yu",1,59,152⟩⟩]

private theorem auditBadFrame : unframe auditBadText "" "
" = some auditBadBody := by
  have same : auditBadBody ++ "
" = auditBadText := by decide +kernel
  rw [← same,frame_terminal651]

private theorem auditBadSplit : splitAll auditBadBody "

" = auditBadParts := by
  apply split_joined
  · decide +kernel
  · decide +kernel

theorem auditBad_blocks_written : BlocksWritten auditBad auditBadBlocks := by
  refine ⟨auditBadText,auditBadBody,decode_text651 _,auditBadFrame,?_⟩
  rw [auditBadSplit]
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,?_⟩
  intro b hb
  have stored : auditBadBlocks = literal_blocks651 "spare.yu" (auditBadPrefix ++ [auditBadTail]) 0 0 := rfl
  rw [stored] at hb
  have safe : ∀ t ∈ auditBadPrefix, 0 < t.utf8ByteSize := by
    intro t ht
    simp only [auditBadPrefix,List.mem_singleton] at ht
    subst t
    decide +kernel
  have original := literal_sites651 "spare.yu" auditBadPrefix auditBadTail "" 0
    safe (by decide +kernel) b hb
  have same : auditBadBody ++ "\n" = auditBadText := by decide +kernel
  change IsOriginalBlock ⟨"spare.yu", auditBadText.toUTF8⟩ b
  rw [← same]
  simpa only [String.empty_append,auditBadBody] using original

def auditNoCallText : String := include_str "../../notes/design/i136-c651/fixtures/no-call.yu"
def auditNoCall : OriginalFile := ⟨"entry.yu",auditNoCallText.toUTF8⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
