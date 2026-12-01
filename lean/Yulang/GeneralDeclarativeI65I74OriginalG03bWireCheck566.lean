import Yulang.GeneralDeclarativeI65I74OriginalG03bLegacyWalks566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open WhereSites450.OriginalCohorts451 (ActualPoint)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)

def boundMark566 : RawMark565 → Bool
  | .interval _ | .comparison _ => true
  | _ => false

theorem boundMark566_exact (m : RawMark565) :
    boundMark566 m = true ↔ IsDirectedBound565 m := by
  cases m <;> simp [boundMark566,IsDirectedBound565]

def aliasMark566 : RawMark565 → Bool
  | .alias _ _ => true
  | _ => false

theorem aliasMark566_exact (m : RawMark565) :
    aliasMark566 m = true ↔ ∃ i b, m = .alias i b := by
  cases m <;> simp [aliasMark566]

def structuralMark566 : RawMark565 → Bool
  | .structural _ _ => true
  | _ => false

theorem structuralMark566_exact (m : RawMark565) :
    structuralMark566 m = true ↔ ∃ i j, m = .structural i j := by
  cases m <;> simp [structuralMark566]

def edgeEnd566 (g : FreshAfterGraph565) (a slot : Nat) (test : RawMark565 → Bool) : Option Nat :=
  (g.edges[slot]?).bind (fun e => if e.src = a ∧ test e.mark = true then some e.dst else none)

theorem edgeEnd566_spec (g : FreshAfterGraph565) (a b i : Nat) (test : RawMark565 → Bool) :
    edgeEnd566 g a i test = some b ↔
      ∃ m, g.edges[i]? = some ⟨a,b,m⟩ ∧ test m = true := by
  simp only [edgeEnd566,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨x,y,m⟩,h,good⟩
    change (if x = a ∧ test m = true then some y else none) = some b at good
    split at good
    · rename_i ok
      obtain ⟨rfl,verified⟩ := ok
      have e := Option.some.inj good
      subst y
      exact ⟨m,h,verified⟩
    · simp at good
  · rintro ⟨m,h,good⟩
    exact ⟨⟨a,b,m⟩,h,by simp [good]⟩

def readBoundEnd566 (g : FreshAfterGraph565) (a : Nat) : List Nat → Option Nat
  | [] => some a
  | i::tail => (edgeEnd566 g a i boundMark566).bind (fun b => readBoundEnd566 g b tail)

theorem readBoundEnd566_exact (g : FreshAfterGraph565) (a b : Nat) (wire : List Nat) :
    readBoundEnd566 g a wire = some b ↔ ListedBoundWalk565 g a b wire := by
  induction wire generalizing a b with
  | nil =>
    constructor
    · intro h
      have e := Option.some.inj h
      subst b
      exact .nil a
    · intro h
      cases h
      rfl
  | cons i tail ih =>
    simp only [readBoundEnd566,Option.bind_eq_some_iff,edgeEnd566_spec]
    constructor
    · rintro ⟨mid,⟨mark,atSlot,good⟩,further⟩
      exact .cons atSlot ((boundMark566_exact mark).mp good) ((ih mid b).mp further)
    · intro checked
      cases checked with
      | cons slot directed more =>
        exact ⟨_,⟨_,slot,(boundMark566_exact _).mpr directed⟩,(ih _ b).mpr more⟩

def readReturnHop566 (g : FreshAfterGraph565) (a : Nat) : ReturnHop565 → Option (Nat × Bool)
  | .alias i => (edgeEnd566 g a i aliasMark566).map (fun b => (b,false))
  | .pairedBounds there back => (readBoundEnd566 g a there).bind (fun b =>
      if readBoundEnd566 g b back = some a then some (b,false) else none)
  | .structural i => (edgeEnd566 g a i structuralMark566).map (fun b => (b,true))

inductive ExactReturnHop566 (g : FreshAfterGraph565) :
    Nat → Nat → Bool → ReturnHop565 → Prop where
  | alias {i a b ord back} : g.edges[i]? = some ⟨a,b,.alias ord back⟩ →
      ExactReturnHop566 g a b false (.alias i)
  | paired {a b u v} : ListedBoundWalk565 g a b u → ListedBoundWalk565 g b a v →
      ExactReturnHop566 g a b false (.pairedBounds u v)
  | structural {i a b ord j} : g.edges[i]? = some ⟨a,b,.structural ord j⟩ →
      ExactReturnHop566 g a b true (.structural i)

theorem readReturnHop566_exact (g : FreshAfterGraph565) (a b : Nat) (strict : Bool) (hop : ReturnHop565) :
    readReturnHop566 g a hop = some (b,strict) ↔ ExactReturnHop566 g a b strict hop := by
  cases hop with
  | alias i =>
    simp only [readReturnHop566,Option.map_eq_some_iff,edgeEnd566_spec,Prod.mk.injEq]
    constructor
    · rintro ⟨j,⟨m,slot,ok⟩,rfl,rfl⟩
      obtain ⟨ord,back,rfl⟩ := (aliasMark566_exact m).mp ok
      exact .alias slot
    · intro h
      cases h with
      | alias slot => exact ⟨_,⟨_,slot,rfl⟩,rfl,rfl⟩
  | pairedBounds u v =>
    simp only [readReturnHop566,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨j,one,two⟩
      split at two
      · rename_i ok
        have eq := Option.some.inj two
        cases eq
        exact .paired ((readBoundEnd566_exact _ _ _ _).mp one)
          ((readBoundEnd566_exact _ _ _ _).mp ok)
      · simp at two
    · intro h
      cases h with
      | paired one two =>
        refine ⟨_,(readBoundEnd566_exact _ _ _ _).mpr one,?_⟩
        rw [(readBoundEnd566_exact _ _ _ _).mpr two]
        simp
  | structural i =>
    simp only [readReturnHop566,Option.map_eq_some_iff,edgeEnd566_spec,Prod.mk.injEq]
    constructor
    · rintro ⟨j,⟨m,slot,ok⟩,rfl,rfl⟩
      obtain ⟨ord,live,rfl⟩ := (structuralMark566_exact m).mp ok
      exact .structural slot
    · intro h
      cases h with
      | structural slot => exact ⟨_,⟨_,slot,rfl⟩,rfl,rfl⟩

def readReturnEnd566 (g : FreshAfterGraph565) (a : Nat) : List ReturnHop565 → Option (Nat × Bool)
  | [] => some (a,false)
  | hop::tail => (readReturnHop566 g a hop).bind (fun (b,first) =>
      (readReturnEnd566 g b tail).map (fun (c,rest) => (c,first || rest)))

theorem exactReturnHop566_prepend {g : FreshAfterGraph565} {a b c : Nat}
    {strict more : Bool} {hop : ReturnHop565} {wire : List ReturnHop565}
    (one : ExactReturnHop566 g a b strict hop) (rest : ListedReturnWalk565 g b c more wire) :
    ListedReturnWalk565 g a c (strict || more) (hop::wire) := by
  cases one with
  | alias h => exact .alias h rest
  | paired u v => exact .pairedBounds u v rest
  | structural h => exact .structural h rest

theorem readReturnEnd566_exact (g : FreshAfterGraph565) (a b : Nat)
    (strict : Bool) (wire : List ReturnHop565) :
    readReturnEnd566 g a wire = some (b,strict) ↔ ListedReturnWalk565 g a b strict wire := by
  induction wire generalizing a b strict with
  | nil =>
    constructor
    · intro h
      have e := Option.some.inj h
      cases e
      exact .nil a
    · intro h
      cases h
      rfl
  | cons hop tail ih =>
    simp only [readReturnEnd566,Option.bind_eq_some_iff,Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨x,first⟩, h, ⟨y,more⟩,rest,eq⟩
      cases eq
      exact exactReturnHop566_prepend ((readReturnHop566_exact _ _ _ _ _).mp h) ((ih _ _ _).mp rest)
    · intro h
      cases h with
      | alias slot rest =>
        exact ⟨(_,false),(readReturnHop566_exact _ _ _ _ _).mpr (.alias slot),
          (_,strict),(ih _ _ _).mpr rest,rfl⟩
      | pairedBounds there back rest =>
        exact ⟨(_,false),(readReturnHop566_exact _ _ _ _ _).mpr (.paired there back),
          (_,strict),(ih _ _ _).mpr rest,rfl⟩
      | structural slot rest =>
        exact ⟨(_,true),(readReturnHop566_exact _ _ _ _ _).mpr (.structural slot),
          (_,_),(ih _ _ _).mpr rest,rfl⟩

def readOriginalRoot566 (g : FreshAfterGraph565) (i : Nat) : Option Nat :=
  (g.originals[i]?).bind (fun (j,q) => if i = j then readPointCenter566 q else none)

theorem readOriginalRoot566_exact (g : FreshAfterGraph565) (i n : Nat) :
    readOriginalRoot566 g i = some n ↔
      ∃ (q : I72.Request) (point : ActualPoint q), g.originals[i]? = some (i,q) ∧ point.center = n := by
  simp only [readOriginalRoot566,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨j,q⟩,atSlot,h⟩
    split at h
    · rename_i eq
      change i = j at eq
      subst j
      obtain ⟨point,e⟩ := (readPointCenter566_spec q n).mp h
      exact ⟨q,point,atSlot,e⟩
    · simp at h
  · rintro ⟨q,point,atSlot,e⟩
    exact ⟨(i,q),atSlot,by simpa using (readPointCenter566_spec q n).mpr ⟨point,e⟩⟩

/-- Check a finite witness at the exact original request position. No
negative diagnostic is inferred from rejecting a supplied list. -/
def checkOriginalReturn566 (g : FreshAfterGraph565) (i : Nat) (wire : List ReturnHop565) : Bool :=
  match readOriginalRoot566 g i with
  | none => false
  | some n => decide (readReturnEnd566 g n wire = some (n,true))

theorem checkOriginalReturn566_exact (g : FreshAfterGraph565) (i : Nat) (wire : List ReturnHop565) :
    checkOriginalReturn566 g i wire = true ↔
      ∃ (q : I72.Request) (point : ActualPoint q), g.originals[i]? = some (i,q) ∧
        ListedReturnWalk565 g point.center point.center true wire := by
  constructor
  · intro h
    unfold checkOriginalReturn566 at h
    split at h
    · contradiction
    · rename_i n r
      obtain ⟨q,point,atSlot,eq⟩ := (readOriginalRoot566_exact g i n).mp r
      subst n
      exact ⟨q,point,atSlot,(readReturnEnd566_exact _ _ _ _ _).mp (of_decide_eq_true h)⟩
  · rintro ⟨q,point,atSlot,path⟩
    have r := (readOriginalRoot566_exact g i point.center).mpr ⟨q,point,atSlot,rfl⟩
    simp only [checkOriginalReturn566,r,decide_eq_true_eq]
    exact (readReturnEnd566_exact _ _ _ _ _).mpr path

theorem original_child_return566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (closed : ClosedOrdinaryPhase565 s)
    (i : Nat) (q : I72.Request) (point : ActualPoint q) (atSlot : parent.children[i]? = some q) :
    (∃ wire, checkOriginalReturn566 (readFreshAfterGraph566 parent s) i wire = true) ↔
      AliasCycle s (observed s) point.center := by
  have read := (readFreshAfterGraph566_original_at parent s i q).mpr atSlot
  have r := (readOriginalRoot566_exact (readFreshAfterGraph566 parent s) i point.center).mpr ⟨q,point,read,rfl⟩
  rw [← listed_return_cycle_iff566 (readFreshAfterGraph566_exact parent s).2.1 closed point.center]
  simp only [checkOriginalReturn566,r,decide_eq_true_eq,readReturnEnd566_exact]

/-- I-109 stage 5: the immutable C565 goal, with no additional precondition.
The computations read the given after snapshot, never a before diagnostic. -/
theorem fixed_original_g03b_phase_goal_holds566 : OriginalG03bPhaseGoal565 := by
  intro p stage parent before after _ _ closed
  let g := readFreshAfterGraph566 parent after
  exact ⟨g,readFreshAfterGraph566_exact parent after,checkOriginalReturn566 g,
    checkOriginalReturn566_exact g,original_child_return566 parent after closed⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
