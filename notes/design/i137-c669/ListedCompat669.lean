import Submission669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask

inductive ExtendedArg where
  | core (a : TinyArgument)
  | listed (operator argument : Bytes)
  deriving DecidableEq, Repr

def readListBody (s : Bytes) : Option ExtendedArg :=
  match readExpr s with
  | some (.apply (.bare f) (.bare x)) => some (.listed f x)
  | _ => none

def ListWritten (s f x : Bytes) : Prop :=
  ∃ p body, TrimWritten s (91::(body++[93])) ∧ p = TinyExpr.apply (.bare f) (.bare x) ∧
    ExprWritten body p

def readListGroup (s : Bytes) : Option ExtendedArg :=
  (unwrap 91 93 (stripHorizontal s)).bind readListBody

theorem listed_exact (s f x : Bytes) :
    readListGroup s = some (.listed f x) ↔ ListWritten s f x := by
  constructor
  · intro h
    unfold readListGroup at h
    obtain ⟨b,brace,q⟩ := Option.bind_eq_some_iff.mp h
    unfold readListBody at q
    split at q
    · rename_i z u e
      have eq := ExtendedArg.listed.inj (Option.some.inj q)
      obtain ⟨f',x'⟩ := eq
      subst z
      subst u
      exact ⟨_,b,(trim_exact _ _).mp ((unwrap_exact _ _ _ _).mp brace),rfl,(expr_exact _ _).mp e⟩
    · contradiction
  · rintro ⟨p,b,t,rfl,e⟩
    have brace := (unwrap_exact 91 93 (stripHorizontal s) b).mpr ((trim_exact _ _).mpr t)
    have read := (expr_exact _ _).mpr e
    simp [readListGroup,brace,readListBody,read]

def readExtended (s : Bytes) : Option ExtendedArg := do
  let inside ← unwrap 40 41 s
  if (inside.dropWhile horizontalByte).head? = some 91 then readListGroup inside
  else (readInner inside).map .core

def ExtendedWritten (s : Bytes) : ExtendedArg → Prop
  | .core a => ∃ inside, s = 40::(inside++[41]) ∧
      (inside.dropWhile horizontalByte).head? ≠ some 91 ∧ InnerWritten inside a
  | .listed f x => ∃ inside, s = 40::(inside++[41]) ∧
      (inside.dropWhile horizontalByte).head? = some 91 ∧ ListWritten inside f x

theorem extended_exact (s : Bytes) (a : ExtendedArg) :
    readExtended s = some a ↔ ExtendedWritten s a := by
  unfold readExtended
  constructor
  · intro h
    obtain ⟨inside,p,q⟩ := Option.bind_eq_some_iff.mp h
    split at q
    · rename_i yes
      cases a with
      | core v =>
        unfold readListGroup at q
        obtain ⟨b,_,r⟩ := Option.bind_eq_some_iff.mp q
        unfold readListBody at r
        split at r <;> simp at r
      | listed f x => exact ⟨inside,(unwrap_exact _ _ _ _).mp p,yes,(listed_exact _ _ _).mp q⟩
    · rename_i no
      obtain ⟨e,r,eq⟩ := Option.map_eq_some_iff.mp q
      cases eq
      exact ⟨inside,(unwrap_exact _ _ _ _).mp p,no,(inner_exact _ _).mp r⟩
  · intro h
    cases a with
    | core v =>
      obtain ⟨inside,same,no,ok⟩ := h
      have p := (unwrap_exact 40 41 s inside).mpr same
      have q := (inner_exact _ _).mpr ok
      simp [p,no,q]
    | listed f x =>
      obtain ⟨inside,same,yes,ok⟩ := h
      have p := (unwrap_exact 40 41 s inside).mpr same
      simp [p,yes,(listed_exact _ _ _).mpr ok]

theorem ordinary_word_all_ascii {s : Bytes} (w : OrdinaryWord s) :
    ∀ c ∈ s, asciiFieldByte c = true := by
  obtain ⟨a,t,rfl,first,rest⟩ := w
  intro c h
  rcases List.mem_cons.mp h with rfl|m
  · simp only [identStart,decide_eq_true_eq] at first
    simp only [asciiFieldByte,decide_eq_true_eq]
    rcases first with l|r|u
    · exact Or.inl l
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Or.inr u))
  · exact rest.1 c m

theorem isolated_word {s : Bytes} (w : OrdinaryWord s) : WordPrefix s s [] := by
  exact ⟨by simp,w,ordinary_word_all_ascii w,by simp⟩

theorem canonical_bare_word {a : Bytes} (w : OrdinaryWord a) :
    AtomPrefix a (.bare a) [] := by
  exact .bare (isolated_word w) (by intro m; simp)

theorem canonical_qualified_word {a b : Bytes} (w : OrdinaryWord a) (q : OrdinaryWord b) :
    AtomPrefix (a++[58,58]++b) (.qualified a b) [] := by
  have p : WordPrefix (a++[58,58]++b) a (58::58::b) := by
    refine ⟨by simp [List.append_assoc],w,ordinary_word_all_ascii w,?_⟩
    intro c t same
    cases same
    rfl
  exact .qualified p (isolated_word q)

theorem no_leading_gap {s : Bytes} (a : Atom) (r : Bytes) (w : AtomPrefix s a r) :
    Gap s [] s := by
  have head : ∃ c t, s = c::t ∧ horizontalByte c = false := by
    have word (s0 a0 b0 : Bytes) (p : WordPrefix s0 a0 b0) :
        ∃ c t, s0 = c::t ∧ horizontalByte c = false := by
      obtain ⟨eq,g,_,_⟩ := p
      obtain ⟨c,t,shape,beg,_,_⟩ := g
      refine ⟨c,t++b0,by simp [eq,shape],?_⟩
      simp only [identStart,decide_eq_true_eq] at beg
      have no : horizontalByte c ≠ true := by
        intro hc
        simp only [horizontalByte,Bool.or_eq_true,beq_iff_eq] at hc
        rcases hc with eq|eq <;> subst c <;> simp at beg
      exact Bool.eq_false_iff.mpr no
    cases w with
    | bare x _ => exact word _ _ _ x
    | qualified x _ => exact word _ _ _ x
  refine ⟨rfl,by intro c h; simp at h,?_⟩
  intro c cs e
  obtain ⟨b,bs,e',no⟩ := head
  rw [e] at e'
  cases e'
  exact no


theorem literal_head_gap (c : UInt8) (tail : Bytes) (no : horizontalByte c = false) :
    Gap (c::tail) [] (c::tail) := by
  exact ⟨rfl,by intro _ h; simp at h,by intro b t e; cases e; exact no⟩

theorem bracket_trim (a b : UInt8) (x : Bytes)
    (first : horizontalByte a = false) (last : horizontalByte b = false) :
    TrimWritten (a::(x++[b])) (a::(x++[b])) := by
  refine ⟨[],a::(x++[b]),[],literal_head_gap _ _ first,?_⟩
  have z : (a::(x++[b])).reverse = b::(x.reverse++[a]) := by simp [List.reverse_append]
  rw [z]
  exact literal_head_gap _ _ last

theorem canonical_direct (a b : Bytes) (wa : OrdinaryWord a) (wb : OrdinaryWord b) :
    ExprWritten (a++[32]++b) (.apply (.bare a) (.bare b)) := by
  have bp : AtomPrefix b (.bare b) [] := canonical_bare_word wb
  have aw : WordPrefix (a++[32]++b) a (32::b) := by
    refine ⟨by simp [List.append_assoc],wa,ordinary_word_all_ascii wa,?_⟩
    intro c t eq
    cases eq
    rfl
  have ap : AtomPrefix (a++[32]++b) (.bare a) (32::b) :=
    .bare aw (by intro m eq; simp at eq)
  have w : Gap (32::b) [32] b := by
    obtain ⟨_,_,end'⟩ := no_leading_gap _ _ bp
    exact ⟨rfl,by intro x h; simp at h; simp [h,horizontalByte],end'⟩
  have non : b ≠ [] := by obtain ⟨c,t,rfl,_,_,_⟩ := wb; simp
  have doneGap : Gap [] [] [] := by simp [Gap,horizontalOnly]
  exact ⟨[],_,_,_,no_leading_gap _ _ ap,ap,.apply w (by simp) non bp doneGap⟩

theorem canonical_atom (a b : Bytes) (wa : OrdinaryWord a) (wb : OrdinaryWord b) :
    ExprWritten (a++[58,58]++b) (.atom (.qualified a b)) := by
  have p := canonical_qualified_word wa wb
  exact ⟨[],_,_,[],no_leading_gap _ _ p,p,.atom (by simp [Gap,horizontalOnly])⟩

def wrapper (x : Bytes) : Bytes := 40::(x++[41])

def canonicalSingle (a b : Bytes) : Bytes := a++[32]++b

def canonicalRecord (label f x : Bytes) : Bytes :=
  123::(label++[58,32]++canonicalSingle f x++[125])

theorem canonical_record_written (label f x : Bytes)
    (wl : OrdinaryWord label) (wf : OrdinaryWord f) (wx : OrdinaryWord x) :
    RecordWritten (label++[58,32]++canonicalSingle f x)
      (.singleField label (.apply (.bare f) (.bare x))) := by
  let rhs := 32::canonicalSingle f x
  have name : WordPrefix (label++[58,32]++canonicalSingle f x) label (58::rhs) := by
    refine ⟨by simp [rhs,List.append_assoc],wl,ordinary_word_all_ascii wl,?_⟩
    intro c t h
    cases h
    rfl
  have lead : Gap (label++[58,32]++canonicalSingle f x) [] (label++[58,32]++canonicalSingle f x) := by
    have a : AtomPrefix (label++[58,32]++canonicalSingle f x) (.bare label) (58::rhs) :=
      .bare name (by intro m n; simp [rhs] at n)
    exact no_leading_gap _ _ a
  have rhsRead : ExprWritten rhs (.apply (.bare f) (.bare x)) := by
    obtain ⟨h,t,g,r,split,p,k⟩ := canonical_direct f x wf wx
    refine ⟨32::h,t,g,r,?_,p,k⟩
    obtain ⟨eq,hor,nxt⟩ := split
    refine ⟨congrArg (List.cons 32) eq,?_,nxt⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl|m
    · rfl
    · exact hor c m
  exact ⟨[],_,label,58::rhs,[],rhs,_,lead,name,literal_head_gap _ _ rfl,rhsRead,rfl⟩

inductive LegacyOperand where
  | atom (path name : Bytes)
  | direct (operator argument : Bytes)
  | listed (operator argument : Bytes)
  | record (label operator argument : Bytes)

def canonicalBody : LegacyOperand → Bytes
  | .atom p n => p++[58,58]++n
  | .direct f x => canonicalSingle f x
  | .listed f x => 91::(canonicalSingle f x++[93])
  | .record l f x => canonicalRecord l f x

def canonicalResult : LegacyOperand → ExtendedArg
  | .atom p n => .core (.expression (.atom (.qualified p n)))
  | .direct f x => .core (.expression (.apply (.bare f) (.bare x)))
  | .listed f x => .listed f x
  | .record l f x => .core (.singleField l (.apply (.bare f) (.bare x)))

def OrdinaryOperands : LegacyOperand → Prop
  | .atom p n => OrdinaryWord p ∧ OrdinaryWord n
  | .direct f x | .listed f x => OrdinaryWord f ∧ OrdinaryWord x
  | .record l f x => OrdinaryWord l ∧ OrdinaryWord f ∧ OrdinaryWord x

/-- Pure byte path; no applicability or selected implementation required. -/
theorem preserve_canonical_noncontextual_legacy_arguments (o : LegacyOperand)
    (names : OrdinaryOperands o) :
    readExtended (wrapper (canonicalBody o)) = some (canonicalResult o) := by
  apply (extended_exact _ _).mpr
  cases o with
  | atom p n =>
    obtain ⟨a,b⟩ := names
    have w := canonical_atom p n a b
    obtain ⟨c,t,shape,first,_,_⟩ := a
    have bad : (List.dropWhile horizontalByte (p++[58,58]++n)).head? ≠ some 91 ∧
        (List.dropWhile horizontalByte (p++[58,58]++n)).head? ≠ some 123 := by
      have first' : horizontalByte c = false := by
        have pre := no_leading_gap _ _ (canonical_qualified_word (show OrdinaryWord p from ⟨c,t,shape,first,by assumption,by assumption⟩) b)
        exact pre.2.2 c (t++[58,58]++n) (by simp [shape,List.append_assoc])
      rw [shape]
      simp [first',List.cons_append]
      simp only [identStart,decide_eq_true_eq] at first
      exact ⟨fun e => by subst c; simp at first,fun e => by subst c; simp at first⟩
    exact ⟨canonicalBody (.atom p n),rfl,bad.1,Or.inl ⟨bad.2,_,w,rfl⟩⟩
  | direct f x =>
    obtain ⟨a,b⟩ := names
    have w := canonical_direct f x a b
    obtain ⟨c,t,shape,first,ht,hr⟩ := a
    have fp : WordPrefix (canonicalSingle f x) f (32::x) := by
      refine ⟨by simp [canonicalSingle,List.append_assoc],⟨c,t,shape,first,ht,hr⟩,
        ordinary_word_all_ascii (show OrdinaryWord f from ⟨c,t,shape,first,ht,hr⟩),?_⟩
      intro z zs q
      cases q
      rfl
    have first' : horizontalByte c = false := (no_leading_gap _ _
      (AtomPrefix.bare fp (by intro z e; simp at e))).2.2 c (t++[32]++x) (by simp [canonicalSingle,shape,List.append_assoc])
    have bad : (List.dropWhile horizontalByte (canonicalSingle f x)).head? ≠ some 91 ∧
        (List.dropWhile horizontalByte (canonicalSingle f x)).head? ≠ some 123 := by
      rw [show canonicalSingle f x = c::(t++[32]++x) by simp [canonicalSingle,shape]]
      simp [first']
      simp only [identStart,decide_eq_true_eq] at first
      exact ⟨fun e => by subst c; simp at first,fun e => by subst c; simp at first⟩
    exact ⟨canonicalBody (.direct f x),rfl,bad.1,Or.inl ⟨bad.2,_,w,rfl⟩⟩
  | listed f x =>
    obtain ⟨a,b⟩ := names
    exact ⟨canonicalBody (.listed f x),rfl,by rfl,_,_,bracket_trim 91 93 _ rfl rfl,rfl,
      canonical_direct f x a b⟩
  | record l f x =>
    obtain ⟨a,b,c⟩ := names
    let body := l++[58,32]++canonicalSingle f x
    have content := canonical_record_written l f x a b c
    have trim := bracket_trim 123 125 body rfl rfl
    obtain ⟨h,rest,tail,p,q⟩ := trim
    exact ⟨canonicalRecord l f x,rfl,by simp [canonicalRecord,horizontalByte],Or.inr ⟨h,tail,rest,body,p,q,content⟩⟩

#print axioms listed_exact
#print axioms extended_exact
#print axioms ordinary_word_all_ascii
#print axioms canonical_direct
#print axioms canonical_atom
#print axioms canonical_record_written
#print axioms preserve_canonical_noncontextual_legacy_arguments

end Dots.I137.C669
