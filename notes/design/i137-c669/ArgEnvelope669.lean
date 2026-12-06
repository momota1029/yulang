import Operand669

namespace Dots.I137.C669
open Dots.I137.C667.Mask Dots.I137.C668

def Gap (s h t : Bytes) : Prop :=
  s = h++t ∧ horizontalOnly h ∧ ∀ c cs, t = c::cs → horizontalByte c = false

theorem gap_exact (s h t : Bytes) :
    (s.takeWhile horizontalByte = h ∧ s.dropWhile horizontalByte = t) ↔ Gap s h t := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨List.takeWhile_append_dropWhile.symm,all_taken _ _,next_not_taken _ _⟩
  · rintro ⟨rfl,g,b⟩
    exact take_drop_exact horizontalByte h t g b

inductive TinyExpr where
  | atom (a : Atom)
  | apply (f x : Atom)
  deriving DecidableEq, Repr

def readExprTail (a : Atom) (r : Bytes) : Option TinyExpr :=
  let t := r.dropWhile horizontalByte
  if t = [] then some (.atom a)
  else if (r.takeWhile horizontalByte).isEmpty then none
  else do
    let (b,u) ← readAtom t
    if (u.dropWhile horizontalByte).isEmpty then some (.apply a b) else none

def readExpr (s : Bytes) : Option TinyExpr :=
  (readAtom (s.dropWhile horizontalByte)).bind (fun (a,r) => readExprTail a r)

inductive TailExpr (a : Atom) (r : Bytes) : TinyExpr → Prop
  | atom : Gap r r [] → TailExpr a r (.atom a)
  | apply {h t b u} : Gap r h t → h ≠ [] → t ≠ [] →
      AtomPrefix t b u → Gap u u [] → TailExpr a r (.apply a b)

def ExprWritten (s : Bytes) (e : TinyExpr) : Prop :=
  ∃ h t a r, Gap s h t ∧ AtomPrefix t a r ∧ TailExpr a r e

theorem entire_gap (r : Bytes) :
    r.dropWhile horizontalByte = [] ↔ Gap r r [] := by
  constructor
  · intro e
    have x := List.takeWhile_append_dropWhile (l:=r) (p:=horizontalByte)
    rw [e,List.append_nil] at x
    exact (gap_exact _ _ _).mp ⟨x,e⟩
  · intro h
    exact ((gap_exact _ _ _).mpr h).2

theorem expr_tail_exact (a : Atom) (r : Bytes) (e : TinyExpr) :
    readExprTail a r = some e ↔ TailExpr a r e := by
  constructor
  · intro h
    unfold readExprTail at h
    dsimp at h
    by_cases z : r.dropWhile horizontalByte = []
    · have eq : TinyExpr.atom a = e := by simpa [z] using h
      subst e
      exact .atom ((entire_gap _).mp z)
    · by_cases empty : (r.takeWhile horizontalByte).isEmpty = true
      · simp [z,empty] at h
      · have h' : (readAtom (r.dropWhile horizontalByte)).bind (fun x =>
            if (x.2.dropWhile horizontalByte).isEmpty then some (.apply a x.1) else none) = some e := by
          simpa [z,empty] using h
        obtain ⟨⟨b,u⟩,read,accept⟩ := Option.bind_eq_some_iff.mp h'
        by_cases full : u.dropWhile horizontalByte = []
        · have eq : TinyExpr.apply a b = e := by simpa [full] using accept
          subst e
          have ne : r.takeWhile horizontalByte ≠ [] := by
            intro x
            simp [x] at empty
          exact .apply ((gap_exact _ _ _).mp ⟨rfl,rfl⟩) ne z
            ((atom_prefix_exact _ _ _).mp read) ((entire_gap _).mp full)
        · simp [full] at accept
  · intro h
    cases h with
    | atom all => simp [readExprTail,(entire_gap _).mpr all]
    | apply split non more on tail =>
      have w := (gap_exact _ _ _).mpr split
      have read := (atom_prefix_exact _ _ _).mpr on
      have full := (entire_gap _).mpr tail
      simp [readExprTail,w.1,w.2,non,more,read,full]

theorem expr_exact (s : Bytes) (e : TinyExpr) : readExpr s = some e ↔ ExprWritten s e := by
  constructor
  · intro h
    unfold readExpr at h
    obtain ⟨⟨a,r⟩,p,t⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨s.takeWhile horizontalByte,s.dropWhile horizontalByte,a,r,(gap_exact _ _ _).mp ⟨rfl,rfl⟩,
      (atom_prefix_exact _ _ _).mp p,(expr_tail_exact _ _ _).mp t⟩
  · rintro ⟨h,t,a,r,g,word,tail⟩
    have e := ((gap_exact _ _ _).mpr g).2
    have w := (atom_prefix_exact _ _ _).mpr word
    have q := (expr_tail_exact _ _ _).mpr tail
    simp [readExpr,e,w,q]

def unwrap (openB closeB : UInt8) : Bytes → Option Bytes
  | c::cs => if c = openB then
      match cs.reverse with
      | d::tail => if d = closeB then some tail.reverse else none
      | _ => none
    else none
  | _ => none

theorem unwrap_exact (openB closeB : UInt8) (s r : Bytes) :
    unwrap openB closeB s = some r ↔ s = openB::(r++[closeB]) := by
  constructor
  · intro h
    cases s with
    | nil => simp [unwrap] at h
    | cons c cs =>
      by_cases eq : c = openB
      · subst c
        cases e : cs.reverse with
        | nil => simp [unwrap,e] at h
        | cons d tail =>
          by_cases last : d = closeB
          · subst d
            have value : tail.reverse = r := by simpa [unwrap,e] using h
            have raw := congrArg List.reverse e
            simp at raw
            rw [raw,value]
          · simp [unwrap,e,last] at h
      · simp [unwrap,eq] at h
  · rintro rfl
    simp [unwrap]

inductive TinyArgument where
  | expression (e : TinyExpr)
  | singleField (label : Bytes) (e : TinyExpr)
  deriving DecidableEq, Repr

def recordContent (b : Bytes) : Option TinyArgument := do
  let (label,tail) ← readWord (b.dropWhile horizontalByte)
  match tail.dropWhile horizontalByte with
  | 58::rhs => (readExpr rhs).map (.singleField label)
  | _ => none

def RecordWritten (b : Bytes) (a : TinyArgument) : Prop :=
  ∃ h t label r g rhs e, Gap b h t ∧ WordPrefix t label r ∧
    Gap r g (58::rhs) ∧ ExprWritten rhs e ∧ a = .singleField label e

theorem record_exact (b : Bytes) (a : TinyArgument) :
    recordContent b = some a ↔ RecordWritten b a := by
  constructor
  · intro h
    unfold recordContent at h
    obtain ⟨⟨label,r⟩,w,remain⟩ := Option.bind_eq_some_iff.mp h
    change (match r.dropWhile horizontalByte with
      | 58::rhs => (readExpr rhs).map (.singleField label)
      | _ => none) = some a at remain
    split at remain
    · rename_i x rhs sep
      obtain ⟨e,read,eq⟩ := Option.map_eq_some_iff.mp remain
      exact ⟨_,_,label,r,_,rhs,e,(gap_exact _ _ _).mp ⟨rfl,rfl⟩,
        (word_prefix_exact _ _ _).mp w,(gap_exact _ _ _).mp ⟨rfl,sep⟩,
        (expr_exact _ _).mp read,eq.symm⟩
    · contradiction
  · rintro ⟨h,t,l,r,g,rhs,e,basis,w,gap,body,rfl⟩
    have h := ((gap_exact _ _ _).mpr basis).2
    have g := ((gap_exact _ _ _).mpr gap).2
    simp [recordContent,h,g,(word_prefix_exact _ _ _).mpr w,(expr_exact _ _).mpr body]

def readInner (s : Bytes) : Option TinyArgument :=
  let t := s.dropWhile horizontalByte
  if t.head? = some 123 then
    (unwrap 123 125 ((t.reverse.dropWhile horizontalByte).reverse)).bind recordContent
  else (readExpr s).map .expression

def readArgument (s : Bytes) : Option TinyArgument :=
  (unwrap 40 41 s).bind readInner

def InnerWritten (s : Bytes) (a : TinyArgument) : Prop :=
  ((s.dropWhile horizontalByte).head? ≠ some 123 ∧ ∃ e, ExprWritten s e ∧ a = .expression e) ∨
  (∃ lead trail rest core, Gap s lead rest ∧ Gap rest.reverse trail ((123::(core++[125])).reverse) ∧
    RecordWritten core a)

theorem inner_exact (s : Bytes) (a : TinyArgument) : readInner s = some a ↔ InnerWritten s a := by
  constructor
  · intro read
    unfold readInner at read
    dsimp at read
    split at read
    · obtain ⟨core,unwrapRead,contents⟩ := Option.bind_eq_some_iff.mp read
      have ans := (unwrap_exact _ _ _ _).mp unwrapRead
      have e := congrArg List.reverse ans
      rw [List.reverse_reverse] at e
      exact Or.inr ⟨_,_,s.dropWhile horizontalByte,core,(gap_exact _ _ _).mp ⟨rfl,rfl⟩,
        (gap_exact _ _ _).mp ⟨rfl,e⟩,(record_exact _ _).mp contents⟩
    · rename_i no
      obtain ⟨e,read',eq⟩ := Option.map_eq_some_iff.mp read
      exact Or.inl ⟨no,e,(expr_exact _ _).mp read',eq.symm⟩
  · rintro (⟨no,e,read,rfl⟩|⟨lead,trail,rest,core,front,back,content⟩)
    · simp [readInner,no,(expr_exact _ _).mpr read]
    · have f := ((gap_exact _ _ _).mpr front).2
      have b := ((gap_exact _ _ _).mpr back).2
      have h : rest.head? = some 123 := by
        obtain ⟨same,g,_⟩ := back
        have e := congrArg List.reverse same
        simp at e
        rw [e]
        simp
      have shape : unwrap 123 125 ((rest.reverse.dropWhile horizontalByte).reverse) = some core :=
        (unwrap_exact _ _ _ _).mpr (by rw [b,List.reverse_reverse])
      simp [readInner,f,h,shape,(record_exact _ _).mpr content]

theorem argument_exact (s : Bytes) (a : TinyArgument) :
    readArgument s = some a ↔ ∃ inside, s = 40::(inside++[41]) ∧ InnerWritten inside a := by
  simp [readArgument,Option.bind_eq_some_iff,unwrap_exact,inner_exact]

#print axioms gap_exact
#print axioms entire_gap
#print axioms expr_tail_exact
#print axioms expr_exact
#print axioms unwrap_exact
#print axioms record_exact
#print axioms inner_exact
#print axioms argument_exact

end Dots.I137.C669
