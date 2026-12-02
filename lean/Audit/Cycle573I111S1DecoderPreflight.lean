import Yulang.GeneralDeclarativeI65I74SurfaceS1Goal573

set_option maxHeartbeats 6000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.NextOwnerPreflight

/-- The grammar determines a unique payload and span for an owner and site.
The proof does not assume a decoder, that the tape is canonical, or that the
file belongs to SyntaxScope. Original ownership itself is already rigid. -/
theorem original_piece_unique {f i p q a b}
    (hp : OriginalPieceAt f i p a)
    (hq : OriginalPieceAt f i q b)
    (site : p.site = q.site) : p = q ∧ a = b := by
  obtain ⟨⟨outer,s⟩,hr,_,r⟩ := hp
  obtain ⟨row,hs,_,t⟩ := hq
  have same := Option.some.inj (hr.symm.trans hs)
  subst row
  cases s <;> cases p <;> cases q <;> simp_all [Piece.site]

theorem attached_child_eq {f : File} {x y : Child}
    (hx : OriginalPieceAt f x.owner x.piece x.raw.span ∧
      x.raw.bytes = sourceSlice f x.raw.span)
    (hy : OriginalPieceAt f y.owner y.piece y.raw.span ∧
      y.raw.bytes = sourceSlice f y.raw.span)
    (ow : x.owner = y.owner) (si : x.piece.site = y.piece.site) :
    x = y := by
  obtain ⟨ow1,⟨sp1,b1⟩,p1⟩ := x
  obtain ⟨ow2,⟨sp2,b2⟩,p2⟩ := y
  change ow1 = ow2 at ow
  subst ow2
  obtain ⟨p,sp⟩ := original_piece_unique hx.1 hy.1 si
  cases p; cases sp
  have eq := hx.2.trans hy.2.symm
  cases eq
  rfl

theorem find_child_present {f : File} {t : Tape} {x : Child}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (hx : OriginalPieceAt f x.owner x.piece x.raw.span ∧
      x.raw.bytes = sourceSlice f x.raw.span) :
    t.child x.owner x.piece.site = some x := by
  have m := (coverage x).2 hx
  have known : ∃ e ∈ t.children, (decide (e.owner = x.owner ∧ e.piece.site = x.piece.site)) = true :=
    ⟨x,m,decide_eq_true (by simp)⟩
  unfold Tape.child
  cases hit : t.children.find? (fun e => decide (e.owner = x.owner ∧ e.piece.site = x.piece.site)) with
  | none =>
    have no := List.find?_eq_none.mp hit
    obtain ⟨s,hs,h⟩ := known
    specialize no s hs
    simp [h] at no
  | some e =>
    have eMem := List.mem_of_find?_eq_some hit
    have isMatch : decide (e.owner = x.owner ∧ e.piece.site = x.piece.site) = true := (List.find?_eq_some_iff_append.mp hit).1
    have eMatch := of_decide_eq_true isMatch
    rw [attached_child_eq ((coverage e).1 eMem) hx eMatch.1 eMatch.2]

theorem find_child_absent {f : File} {t : Tape} {i : Nat} {s : Site}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (noneWritten : ∀ part sp, part.site = s → ¬ OriginalPieceAt f i part sp) :
    t.child i s = none := by
  unfold Tape.child
  apply List.find?_eq_none.mpr
  intro e mem
  suffices ¬ (e.owner = i ∧ e.piece.site = s) by simp [this]
  rintro ⟨k, h⟩
  have orig := ((coverage e).1 mem).1
  rw [k] at orig
  exact noneWritten _ _ h orig

private theorem source_child {f : File} {t : Tape} {i : Nat} {s : Span} {part : Piece}
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span)
    (hp : OriginalPieceAt f i part s) :
    t.child i part.site = some ⟨i,⟨s,sourceSlice f s⟩,part⟩ :=
  find_child_present (x := ⟨i,⟨s,sourceSlice f s⟩,part⟩) coverage ⟨hp,rfl⟩

private theorem inside_trans {a b c : Span}
    (ab : Span.inside a b = true) (bc : Span.inside b c = true) : Span.inside a c = true := by
  unfold Span.inside at *
  simp only [decide_eq_true_eq] at ab bc ⊢
  omega

/-- Proposed decoder proof for the next round. Its hypotheses are directly
checkable from source top entries and child membership, not the round-trip. -/
theorem read_statement_from_top_and_child_catalog {f : File} {t : Tape}
    {i : Nat} {src : Located Statement} (atSrc : f.statements[i]? = some src)
    (spans : SpanScope f = true)
    (top : t.top[i]? = some ⟨⟨src.span,sourceSlice f src.span⟩, headerOf src.value⟩)
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span) :
    t.atStatement i = some src := by
  have all := List.all_eq_true.mp spans src (List.mem_of_getElem? atSrc)
  have spanInfo := (Bool.and_eq_true_iff.mp all).2
  obtain ⟨outer, s⟩ := src
  cases s with
  | enum n a => simp [Tape.atStatement,top,headerOf]
  | role n b r m sp =>
    have h : OriginalPieceAt f i .roleSignature sp := ⟨_,atSrc,spanInfo,rfl⟩
    have readAt : t.child i .roleMember = some ⟨i,⟨sp,sourceSlice f sp⟩,.roleSignature⟩ :=
      source_child coverage h
    simp [Tape.atStatement,top,headerOf,readAt]
  | recursive s =>
    have h : OriginalPieceAt f i .recursiveExpr s.rhs := ⟨_,atSrc,spanInfo,rfl⟩
    have readAt : t.child i .recursiveRhs = some ⟨i,⟨s.rhs,sourceSlice f s.rhs⟩,.recursiveExpr⟩ :=
      source_child coverage h
    simp [Tape.atStatement,top,headerOf,readAt]
  | invocation c =>
    have hs : Span.inside outer c.site = true ∧ Span.inside c.site c.item.span = true :=
      Bool.and_eq_true_iff.mp spanInfo
    have h : OriginalPieceAt f i .callExpr c.site := ⟨_,atSrc,hs.1,rfl⟩
    have h₂ : OriginalPieceAt f i (.listItem c.item.value) c.item.span :=
      ⟨_,atSrc,inside_trans hs.1 hs.2,rfl⟩
    have readAt : t.child i .callRhs = some ⟨i,⟨c.site,sourceSlice f c.site⟩,.callExpr⟩ :=
      source_child coverage h
    have readItem : t.child i .receiverItem =
        some ⟨i,⟨c.item.span,sourceSlice f c.item.span⟩,.listItem c.item.value⟩ :=
      source_child coverage h₂
    simp [Tape.atStatement,top,headerOf,readAt,readItem]
  | implementation d =>
    have hBody : Span.inside outer d.rhs.span = true := (Bool.and_eq_true_iff.mp spanInfo).1
    have h : OriginalPieceAt f i (.memberQuoted d.rhs.value) d.rhs.span :=
      ⟨_,atSrc,hBody,rfl⟩
    have readAt : t.child i .implMember =
        some ⟨i,⟨d.rhs.span,sourceSlice f d.rhs.span⟩,.memberQuoted d.rhs.value⟩ :=
      source_child coverage h
    cases hc : d.prereq with
    | none =>
      have absent : t.child i .literalWhere = none := by
        apply find_child_absent coverage
        intro part sp key ⟨src', loc, _, ok⟩
        have := Option.some.inj (loc.symm.trans atSrc)
        subst src'
        cases part <;> simp [Piece.site] at key
        case clause value =>
          change d.prereq = some ⟨sp,value⟩ at ok
          rw [hc] at ok
          contradiction
      simp [Tape.atStatement,top,headerOf,readAt,absent]
      rw [← hc]
    | some rq =>
      have spec := (Bool.and_eq_true_iff.mp spanInfo).2
      change (match d.prereq with
        | none => true
        | some req => Span.inside outer req.span && decide (req.span.endByte ≤ d.rhs.span.startByte)) = true at spec
      rw [hc] at spec
      have rqInside := (Bool.and_eq_true_iff.mp spec).1
      have hr : OriginalPieceAt f i (.clause rq.value) rq.span :=
        ⟨_,atSrc,rqInside,by cases rq; exact hc⟩
      have readWhere : t.child i .literalWhere =
          some ⟨i,⟨rq.span,sourceSlice f rq.span⟩,.clause rq.value⟩ :=
        source_child coverage hr
      simp [Tape.atStatement,top,headerOf,readAt,readWhere]
      have e : some (⟨rq.span,rq.value⟩ : Located Clause) = d.prereq := hc.symm
      rw [e]

private theorem mapM_congr_mem {α β : Type} {xs : List α}
    {a b : α → Option β} (h : ∀ x, x ∈ xs → a x = b x) :
    xs.mapM a = xs.mapM b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem read_all_by_index {α : Type} (xs : List α) :
    (List.range xs.length).mapM (fun i => xs[i]?) = some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons,List.mapM_map]
    change ((List.range as.length).mapM (fun i => as[i]?)).bind (fun ys => some (a :: ys)) = some (a :: as)
    rw [ih]; rfl

theorem read_whole_syntax_from_top_and_child_catalog {f : File} {t : Tape}
    (spans : SpanScope f = true)
    (topCount : t.top.length = f.statements.length)
    (top : ∀ (i : Nat) (src : Located Statement), f.statements[i]? = some src →
      t.top[i]? = some (⟨⟨src.span,sourceSlice f src.span⟩, headerOf src.value⟩ : Top))
    (coverage : ∀ e, e ∈ t.children ↔ OriginalPieceAt f e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice f e.raw.span) :
    t.rebuildStatements = some f.statements := by
  unfold Tape.rebuildStatements
  rw [topCount, ← read_all_by_index f.statements]
  apply mapM_congr_mem
  intro i m
  have ih := List.mem_range.mp m
  have loc : f.statements[i]? = some f.statements[i] := List.getElem?_eq_getElem ih
  rw [loc]
  exact read_statement_from_top_and_child_catalog loc spans (top i _ loc) coverage

#print axioms original_piece_unique
#print axioms attached_child_eq
#print axioms find_child_present
#print axioms find_child_absent
#print axioms read_statement_from_top_and_child_catalog
#print axioms read_whole_syntax_from_top_and_child_catalog

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.NextOwnerPreflight
