import Fresh.ProductTree

/-! §3b.3–4. Infer presence from all arms before checking the
    unguarded arms. A skipped field differs from a wildcard on the
    payload: only the latter inspects the presence of the field. -/
namespace Fresh.ProductCoverage.Presence
open Tree Matrix
variable {B : Type u}

/-- At a field, none omits the whole subtree. Some (none, t) reads
    the field even when t binds the payload without further tests. -/
def Pattern : Shape → Type
  | .bit => Bool → Bool
  | .int => List IntegerCoverage.Span
  | .pair a b => Pattern a × Pattern b
  | .field a => Option (Option (Value a) × Pattern a)

def wildcard : (s : Shape) → Pattern s
  | .bit => fun _ => true
  | .int => [⟨none,none⟩]
  | .pair a b => (wildcard a,wildcard b)
  | .field _ => none

def child (s : Shape) (p : Pattern (.field s)) : Pattern s :=
  (p.map Prod.snd).getD (wildcard s)

def Matches : (s : Shape) → Pattern s → Value s → Prop
  | .bit, t, x => t x = true
  | .int, t, x => InSpans t x
  | .pair a b, t, x => Matches a t.1 x.1 ∧ Matches b t.2 x.2
  | .field a, p, x => match p with
    | none => True
    | some (d,t) => ∃ y, (x = some y ∨ (x = none ∧ d = some y)) ∧ Matches a t y

theorem any_value (s : Shape) (x : Value s) : Matches s (wildcard s) x := by
  induction s with
  | bit | field => simp [Matches,wildcard]
  | int => simp [Matches,wildcard,InSpans,IntegerCoverage.Within,IntegerCoverage.Above]
  | pair _ _ ha hb => exact ⟨ha _,hb _⟩

/-- Decide a known replacement independently of input demands. -/
def accepts : (s : Shape) → Pattern s → Value s → Bool
  | .bit, t, x => t x
  | .int, t, x => Tree.accepts .int t x
  | .pair a b, t, x => accepts a t.1 x.1 && accepts b t.2 x.2
  | .field a, p, x => p.all fun q => (x.or q.1).any (accepts a q.2)

theorem accepts_iff (s : Shape) (p : Pattern s) (x : Value s) :
    accepts s p x = true ↔ Matches s p x := by
  induction s with
  | bit => rfl
  | int => exact Tree.accepts_iff .int p x
  | pair a b ha hb => simp [accepts,Matches,ha,hb]
  | field a ih =>
    cases p with
    | none => simp [accepts,Matches]
    | some q =>
      cases x <;> cases h : q.1 <;> simp [accepts,Matches,Option.or,ih,h,Value]

theorem present (a : Shape) (p : Pattern (.field a)) (x : Value a) :
    Matches a (child a p) x ↔ Matches (.field a) p (some x) := by
  cases p <;> simp [Matches,child,any_value,Value]

/-- Option Bool distinguishes an open demand from a declaration.
    Output flags say whether a field must be supplied. -/
def Flags (D : Type) : Shape → Type
  | .bit | .int => Unit
  | .pair a b => Flags D a × Flags D b
  | .field a => D × Flags D a

def needs (s : Shape) (p : Pattern (.field s)) := p.any fun q => q.1.isNone

def infer (rows : List B) : (s : Shape) → Flags (Option Bool) s →
    (B → Pattern s) → Flags Bool s
  | .bit, _, _ | .int, _, _ => ()
  | .pair a b, d, t =>
    (infer rows a d.1 (fun r => (t r).1),infer rows b d.2 (fun r => (t r).2))
  | .field a, d, t =>
    (d.1.getD (rows.all fun r => needs a (t r)),infer rows a d.2 (fun r => child a (t r)))

def Admits : (s : Shape) → Flags Bool s → Value s → Prop
  | .bit, _, _ | .int, _, _ => True
  | .pair a b, d, x => Admits a d.1 x.1 ∧ Admits b d.2 x.2
  | .field a, d, x => match x with
    | none => d.1 = false
    | some v => Admits a d.2 v

/-- Declarative input domain. For an unannotated field one
    omission or default suffices, including in a guarded arm. -/
def Input (rows : List B) : (s : Shape) → Flags (Option Bool) s →
    (B → Pattern s) → Value s → Prop
  | .bit, _, _, _ | .int, _, _, _ => True
  | .pair a b, d, t, x =>
    Input rows a d.1 (fun r => (t r).1) x.1 ∧ Input rows b d.2 (fun r => (t r).2) x.2
  | .field a, d, t, x => match x with
    | some v => Input rows a d.2 (fun r => child a (t r)) v
    | none => match d.1 with
      | some b => b = false
      | none => ∃ r ∈ rows, t r = none ∨ ∃ v p, t r = some (some v,p)

private theorem some_skip (rows : List B) (p : B → Bool) :
    rows.all p = false ↔ ∃ r ∈ rows, p r = false := by
  induction rows with
  | nil => simp
  | cons r rs ih => cases h : p r <;> simp [h,ih]

theorem inferred (rows : List B) (s : Shape) (d : Flags (Option Bool) s)
    (t : B → Pattern s) (x : Value s) :
    Admits s (infer rows s d t) x ↔ Input rows s d t x := by
  induction s with
  | bit | int => exact Iff.rfl
  | pair _ _ ha hb => exact and_congr (ha _ _ _) (hb _ _ _)
  | field a ih =>
    cases x with
    | some x => exact ih _ _ x
    | none =>
      cases e : d.1 with
      | some b => simp [Admits,Input,infer,e]
      | none =>
        have eq (p : Pattern (.field a)) :
            needs a p = false ↔ p = none ∨ ∃ v q, p = some (some v,q) := by
          cases p with
          | none => simp [needs,Pattern]
          | some p => obtain ⟨d,t⟩ := p; cases d <;> simp [needs,Pattern]
        simp only [Admits,infer,Input,e,Option.getD_none,some_skip,eq]

/-- Split the supplied values and, only for an optional field,
    check the missing branch. Continue with the sibling columns. -/
def visit : (s : Shape) → Flags Bool s → (B → Pattern s) →
    List B → (List B → Bool) → Bool
  | .bit, _, t, rs, k => ((Axis.bits t).groups rs).all k
  | .int, _, t, rs, k => ((Axis.ranges t).groups rs).all k
  | .pair a b, d, t, rs, k =>
    visit a d.1 (fun r => (t r).1) rs
      (fun left => visit b d.2 (fun r => (t r).2) left k)
  | .field a, d, t, rs, k =>
    (d.1 || k (rs.filter (fun r => accepts (.field a) (t r) none))) &&
      visit a d.2 (fun r => child a (t r)) rs k

theorem split {C : Type} (s : Shape) (d : Flags Bool s) (t : B → Pattern s)
    (rs : List B) (k : List B → Bool) (rest : B → C → Prop)
    (agree : ∀ g, k g = true ↔ ∀ z, ∃ r ∈ g, rest r z) :
    visit s d t rs k = true ↔
      ∀ x, Admits s d x → ∀ z, ∃ r ∈ rs, Matches s (t r) x ∧ rest r z := by
  induction s generalizing C rs k with
  | bit =>
    simp only [visit,List.all_eq_true,agree,Admits,true_implies]
    exact (Axis.bits t).split rs rest
  | int =>
    simp only [visit,List.all_eq_true,agree,Admits,true_implies]
    rw [(Axis.ranges t).split rs rest]
    change (∀ x : Value .int, ∀ z, ∃ r ∈ rs, accepts .int (t r) x = true ∧ rest r z) ↔ _
    simp only [accepts_iff]
  | pair a b ia ib =>
    let Right := {x : Value b // Admits b d.2 x}
    let tail (r : B) (v : Right × C) := Matches b (t r).2 v.1.val ∧ rest r v.2
    have next (g : List B) :
        visit b d.2 (fun r => (t r).2) g k = true ↔ ∀ v : Right × C, ∃ r ∈ g, tail r v := by
      rw [ib _ _ _ _ _ agree]
      exact ⟨fun h v => h v.1.val v.1.property v.2,fun h x hx z => h (⟨x,hx⟩,z)⟩
    rw [visit,ia _ _ _ _ tail next]
    constructor
    · intro h x hx z
      obtain ⟨r,m,l,q,u⟩ := h x.1 hx.1 (⟨x.2,hx.2⟩,z)
      exact ⟨r,m,⟨l,q⟩,u⟩
    · intro h x hx v
      obtain ⟨r,m,⟨l,q⟩,u⟩ := h (x,v.1.val) ⟨hx,v.1.property⟩ v.2
      exact ⟨r,m,l,q,u⟩
  | field a ih =>
    rw [visit,Bool.and_eq_true,Bool.or_eq_true,agree,ih _ _ _ _ _ agree]
    have missing (r : B) : accepts (.field a) (t r) none = true ↔
        Matches (.field a) (t r) none := accepts_iff ..
    simp only [List.mem_filter,missing,and_assoc,present]
    constructor
    · intro h x hx
      cases x with
      | some v => exact h.2 v hx
      | none =>
        rcases h.1 with h|h
        · change d.1 = false at hx
          simp [hx] at h
        · exact h
    · intro h
      refine ⟨?_,fun x hx => h (some x) hx⟩
      cases e : d.1 with
      | true => exact .inl rfl
      | false => exact .inr (h none e)

def check (s : Shape) (d : Flags (Option Bool) s) (t : B → Pattern s)
    (rows : List B) (guarded : B → Bool) :=
  visit s (infer rows s d t) t (rows.filter fun r => !guarded r) (fun rs => !rs.isEmpty)

theorem exact_coverage (s : Shape) (d : Flags (Option Bool) s) (t : B → Pattern s)
    (rows : List B) (guarded : B → Bool) :
    check s d t rows guarded = true ↔
      ∀ x, Input rows s d t x → ∃ r ∈ rows, guarded r = false ∧ Matches s (t r) x := by
  rw [check,split _ _ _ _ _ (fun _ (_ : Unit) => True) (by intro g; cases g <;> simp)]
  simp [inferred,and_assoc]

/-- Sparse implementation: a field contributes at most once per
    arm. Only the arms that actually mention it need to be counted. -/
theorem counted (rows : List B) (a : Shape) (d : Flags (Option Bool) a) (t : B → Pattern (.field a)) :
    (infer rows (.field a) (none, d) t).1 = true ↔
    rows.countP (fun r => needs a (t r)) = rows.length := by
  simp [infer,List.countP_eq_length]

theorem permuted {rs ss : List B} (perm : rs.Perm ss) (s : Shape)
    (d : Flags (Option Bool) s) (t : B → Pattern s) (guarded : B → Bool) :
    check s d t rs guarded = check s d t ss guarded := by
  have same : ∀ (a : Shape) (f : Flags (Option Bool) a) (p : B → Pattern a),
      infer rs a f p = infer ss a f p := by
    intro a
    induction a with
    | bit | int => intros; rfl
    | pair a b ha hb => intro f p; simp only [infer,ha,hb]; rfl
    | field a ih =>
      intro f p
      have eq : (rs.all fun r => needs a (p r)) = (ss.all fun r => needs a (p r)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true,perm.mem_iff]
      simp only [infer,eq,ih]; rfl
  apply Bool.eq_iff_iff.mpr
  simp only [exact_coverage,← inferred,same,perm.mem_iff]

namespace Examples

abbrev two := Shape.pair (.field .bit) (.field .bit)
def openFields : Flags (Option Bool) two := ((none,()),(none,()))
def read (f : Bool → Bool) : Pattern (.field .bit) := some (none,f)
def eitherField : List (Pattern two) :=
  [(read fun _ => true,none),(none,read fun _ => true)]

theorem needs_empty :
    check two openFields id eitherField (fun _ => false) = false := by decide +kernel

theorem with_empty :
    check two openFields id (eitherField ++ ([(none,none)] : List (Pattern two))) (fun _ => false) = true := by
  decide +kernel

def branch : List (Pattern two) :=
  [(read id,read id),(read id,read (!·)),(read (!·),none)]

theorem missing_second :
    check two openFields id branch (fun _ => false) = false := by decide +kernel

theorem explicit_required :
    check two ((none,()),(some true,())) id branch (fun _ => false) = true := by decide +kernel

theorem wildcard_reads :
    check two openFields id (branch.take 2 ++ ([(read (!·),read fun _ => true)] : List (Pattern two)))
      (fun _ => false) = true := by decide +kernel

end Examples

end Fresh.ProductCoverage.Presence
