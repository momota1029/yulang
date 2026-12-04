import Yulang.GeneralDeclarativeI65I74SurfaceA2I118LexShape620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (word quoted)
open S1.File596
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000

private def afterWhere (w : Option Where) : String :=
  (w.map (fun w => whereText w ++ "\n    ")).getD ""

private theorem after_where_reads {w : Option Where} {tail : Input}
    (h : ∀ c, w = some c → LexWhere c) (ht : (tail.head? == some 'w') = false) :
    scanWhere ((afterWhere w).toList ++ tail) = some (w,tail) := by
  let d : Impl := ⟨"",.named "",w,none,"","","",""⟩
  have x := scan_where_prefix (d := d) h ht
  cases w <;> simpa [d,implWherePrefix,afterWhere] using x

private theorem scan_present_where {w : Where} (ok : LexWhere w) (tail : Input) :
    scanWhere ((afterWhere (some w)).toList ++ tail) = some (some w,tail) := by
  obtain ⟨hb,hr,hn,ht⟩ := ok
  simp only [afterWhere,Option.map_some,Option.getD_some,whereText,String.toList_append,List.append_assoc,scanWhere]
  have merge : ")".toList ++ ("\n    ".toList ++ tail) = ")\n    ".toList ++ tail := rfl
  rw [merge]
  have pref (t : Input) : (("where '".toList ++ t).head? == some 'w') = true := rfl
  rw [pref]
  simp only [ite_true]
  scan_finish

private theorem prefix_is_after_where (d : Impl) : implWherePrefix d = afterWhere d.whereClause := by
  cases h : d.whereClause <;> simp [implWherePrefix,afterWhere,h]

private def readBodyThen (make : String → String → String → String → Row) : Scan Row := fun t => do
  let t ← eat "our " t
  let (r,t) ← scanWord t
  let t ← eat "." t
  let (m,t) ← scanWord t
  let t ← eat " " t
  let (a,t) ← scanWord t
  let t ← eat " = " t
  let (b,t) ← scanQuoted t
  let t ← eat "\n" t
  return (make r m a b,t)

private theorem body_spelling_reads {r m a b : String}
    (hr : word r = true) (hm : word m = true) (ha : word a = true) (hb : b.toList.all inBody = true)
    (make : String → String → String → String → Row) (tail : Input) :
    readBodyThen make (("our " ++ r ++ "." ++ m ++ " " ++ a ++ " = " ++ quoted b ++ "\n").toList ++ tail)
      = some (make r m a b,tail) := by
  simp only [readBodyThen,String.toList_append,List.append_assoc,Option.bind_eq_bind,eat_append,Option.bind_some]
  rw [scan_word_spelling hr (by rfl)]
  simp only [eat_append,Option.bind_some]
  rw [scan_word_spelling hm (by rfl)]
  simp only [eat_append,Option.bind_some]
  rw [scan_word_spelling ha (by rfl)]
  simp only [eat_append,Option.bind_some]
  rw [scan_quoted_spelling hb]
  simp only [eat_append,Option.bind_some,Option.pure_def]

private theorem scan_impl_two_sites {d : Impl} {w : Option Where} (ok : LexImpl d)
    (ok₂ : ∀ c, w = some c → LexWhere c) (ordering : w = none ∨ d.whereClause.isSome = true) :
    ReadsWrittenRow2 ⟨.impl d,w⟩ := by
  obtain ⟨hn,hh,hw,ho,hr,hm,ha,hb⟩ := ok
  intro tail
  let z := ("our " ++ d.receiver ++ "." ++ d.method ++ " " ++ d.arg ++ " = " ++ quoted d.body ++ "\n").toList ++ tail
  have noW : (((implOutPrefix d).toList ++ z).head? == some 'w') = false := by
    cases h : d.output <;> simp [implOutPrefix,h,outputText,z,String.toList_append,List.append_assoc]
  have noOutHere : (z.head? == some 't') = false := by
    simp [z,String.toList_append,List.append_assoc]
  have readsFirst :
      scanWhere ((implWherePrefix d).toList ++ ((afterWhere w).toList ++ ((implOutPrefix d).toList ++ z))) =
        some (d.whereClause,(afterWhere w).toList ++ ((implOutPrefix d).toList ++ z)) := by
    cases wf : d.whereClause with
    | none =>
      have wn : w = none := ordering.resolve_right (by simp [wf])
      have noFirst : (((afterWhere w).toList ++ ((implOutPrefix d).toList ++ z)).head? == some 'w') = false := by
        simpa [wn,afterWhere] using noW
      simpa [wf] using scan_where_prefix (d := d) hw noFirst
    | some cl =>
      rw [prefix_is_after_where,wf]
      exact scan_present_where (hw cl wf) _
  have readsSecond := after_where_reads ok₂ noW
  have readsOut := scan_out_prefix (d := d) ho noOutHere
  have same : WrittenRow2 ⟨.impl d,w⟩ tail =
      ("impl " ++ d.role ++ " " ++ SurfaceA1Goal570.spelling d.head ++ ":\n    " ++
      implWherePrefix d ++ afterWhere w ++ implOutPrefix d ++
      ("our " ++ d.receiver ++ "." ++ d.method ++ " " ++ d.arg ++ " = " ++ quoted d.body) ++ "\n").toList ++ tail := by
    simp [WrittenRow2,Row.spell,implLead,bodyLead,afterWhere,String.toList_append,List.append_assoc]
  rw [same]
  have start (xs : Input) : scanRow2 ("impl ".toList ++ xs) = scanImpl2 ("impl ".toList ++ xs) := rfl
  simp only [String.toList_append,List.append_assoc,start,scanImpl2,Option.bind_eq_bind,eat_append,Option.bind_some]
  rw [scan_word_spelling hn (by rfl)]
  simp only [eat_append,Option.bind_some]
  rw [scan_head_spelling hh (by rfl)]
  simp only [eat_append,Option.bind_some]
  simp only [z,String.toList_append,List.append_assoc] at readsFirst readsSecond readsOut
  rw [readsFirst]
  simp only [Option.bind_some]
  rw [readsSecond]
  simp only [Option.bind_some]
  rw [readsOut]
  simp only [Option.bind_some]
  have finish := body_spelling_reads hr hm ha hb
    (fun rr mm aa bb => ⟨.impl ⟨d.role,d.head,d.whereClause,d.output,rr,mm,aa,bb⟩,w⟩) tail
  simp only [readBodyThen,String.toList_append,List.append_assoc,Option.bind_eq_bind,Option.pure_def] at finish
  exact finish

theorem lexical_row_is_read {r : Row} (h : LexRow2 r)
    (ordering : ∀ d, r.base = .impl d → r.second = none ∨ d.whereClause.isSome = true) :
    ReadsWrittenRow2 r := by
  obtain ⟨b,w⟩ := r
  cases b with
  | impl d =>
    exact scan_impl_two_sites h.1 h.2 (ordering d rfl)
  | enum n t =>
    obtain ⟨hn,ht,rfl⟩ := h
    intro tail
    have x : WrittenRow2 ⟨.enum n t,none⟩ tail = WrittenRow (.enum n t) tail := by
      simp [WrittenRow2,WrittenRow,Row.spell]
    have ni : ((WrittenRow (.enum n t) tail).head? == some 'i') = false := by
      simp [WrittenRow,Stmt.spell,String.toList_append,List.append_assoc]
    rw [x]
    simp [scanRow2,ni,scan_enum_row hn ht tail]
  | role r =>
    obtain ⟨ok,rfl⟩ := h
    intro tail
    have x : WrittenRow2 ⟨.role r,none⟩ tail = WrittenRow (.role r) tail := by
      simp [WrittenRow2,WrittenRow,Row.spell]
    have ni : ((WrittenRow (.role r) tail).head? == some 'i') = false := by
      simp [WrittenRow,Stmt.spell,String.toList_append,List.append_assoc]
    rw [x]
    simp [scanRow2,ni,scan_role_row ok tail]
  | recursive d =>
    obtain ⟨ok,rfl⟩ := h
    intro tail
    have x : WrittenRow2 ⟨.recursive d,none⟩ tail = WrittenRow (.recursive d) tail := by
      simp [WrittenRow2,WrittenRow,Row.spell]
    have ni : ((WrittenRow (.recursive d) tail).head? == some 'i') = false := by
      simp [WrittenRow,Stmt.spell,String.toList_append,List.append_assoc]
    rw [x]
    simp [scanRow2,ni,scan_rec_row ok tail]
  | call c =>
    obtain ⟨ok,rfl⟩ := h
    intro tail
    have x : WrittenRow2 ⟨.call c,none⟩ tail = WrittenRow (.call c) tail := by
      simp [WrittenRow2,WrittenRow,Row.spell]
    have ni : ((WrittenRow (.call c) tail).head? == some 'i') = false := by
      simp [WrittenRow,Stmt.spell,String.toList_append,List.append_assoc]
    rw [x]
    simp [scanRow2,ni,scan_call_row ok tail]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
