import Fresh.ScriptOrigin

/-! §5.3. The same row may be called from several instructions. Project
    its labels onto the interface of its caller without identifying paths.
    The semantics below observes one path at a time. Only the finite list
    of PCs in a frame is used, and distinct PCs may share a child. -/
namespace Fresh.ScriptSlice
open Components ScriptOrder ScriptOrigin

structure Label where
  slot : Nat
  prior : Nat → Bool

def Label.rename (t : Label) (f : Nat → Nat) : Label := { t with slot := f t.slot }

inductive Row where
  | leaf (labels : List Label)
  | frame (g : Graph) (pcs : List Nat) (rename : Nat → Nat → Nat) (child : Nat → Row)

def At : Row → Address → Label → Prop
  | .leaf xs, p, y => p = [] ∧ y ∈ xs
  | .frame .., [], _ => False
  | .frame _ pcs f c, i::p, y =>
      i ∈ pcs ∧ ∃ z, At (c i) p z ∧ y = z.rename (f i)

/-- Cache one interface per row. Only the immediate children's interfaces
    are needed. Renaming is allowed to identify different local slots. -/
def slots : Row → List Nat
  | .leaf xs => (xs.map Label.slot).eraseDups
  | .frame _ pcs f c => (pcs.flatMap fun i => (slots (c i)).map (f i)).eraseDups

theorem exported (t : Row) (j : Nat) :
    j ∈ slots t ↔ ∃ p y, At t p y ∧ y.slot = j := by
  cases t with
  | leaf xs =>
    simp only [slots,List.mem_eraseDups,List.mem_map,At]
    constructor
    · rintro ⟨y,m,h⟩
      exact ⟨[],y,⟨rfl,m⟩,h⟩
    · rintro ⟨_,y,⟨_,m⟩,h⟩
      exact ⟨y,m,h⟩
  | frame g pcs f c =>
    simp only [slots,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨i,mem,x,m,rfl⟩
      obtain ⟨p,y,atY,rfl⟩ := (exported (c i) x).mp m
      exact ⟨i::p,_,⟨mem,y,atY,rfl⟩,rfl⟩
    · rintro ⟨_ | ⟨i,p⟩,y,h,rfl⟩
      · contradiction
      obtain ⟨mem,z,atZ,rfl⟩ := h
      exact ⟨i,mem,z.slot,(exported (c i) z.slot).mpr ⟨p,z,atZ,rfl⟩,rfl⟩
termination_by structural t

abbrev Select := Nat → Bool

def starts (pcs : List Nat) (f : Nat → Nat → Nat) (c : Nat → Row) (s : Select) :=
  pcs.filter fun i => (slots (c i)).any (s ∘ f i)

def scanFrom (g : Graph) (xs : List Nat) : Interval.UnionFlow.Scan :=
  scan ⟨g,[],xs,[]⟩ 0

theorem live (g : Graph) (xs : List Nat) (j : Nat) :
    j ∈ (scanFrom g xs).seen ↔ ∃ i ∈ xs, Strict g i j := by
  simp only [scanFrom,visited,ScriptSuffix.exact,ScriptSuffix.Later,site,List.not_mem_nil,
    or_false,Strict]

theorem source (g : Graph) (pcs f c s i) :
    i ∈ starts pcs f c s ↔ ∃ p y, At (.frame g pcs f c) (i::p) y ∧ s y.slot = true := by
  simp only [starts,List.mem_filter,List.any_eq_true,Function.comp_apply,At]
  constructor
  · rintro ⟨m,j,h,sel⟩
    obtain ⟨p,y,atY,rfl⟩ := (exported (c i) j).mp h
    exact ⟨p,_,⟨m,y,atY,rfl⟩,sel⟩
  · rintro ⟨p,_,⟨m,z,h,rfl⟩,sel⟩
    exact ⟨m,z.slot,(exported (c i) _).mpr ⟨p,z,h,rfl⟩,sel⟩

/-- The row shape is stable across queries, even when a child has no
    surviving slot. The implementation omits empty children. -/
def Earlier : Row → Bool → Address → Address → Prop
  | .leaf _, b, p, q => p = [] ∧ q = [] ∧ b = true
  | .frame g _ _ c, b, i::p, j::q =>
      Strict g i j ∨ (i = j ∧ Earlier (c j) b p q)
  | .frame .., _, _, _ => False

def cut (op : Nat) (s : Select) : Row → Row
  | .leaf xs =>
    .leaf (if xs.any (s ∘ Label.slot) then xs.filter fun t => t.prior op else [])
  | .frame g pcs f c =>
    let seen := (scanFrom g (starts pcs f c s)).seen
    .frame g pcs f (fun i => if i ∈ seen then c i else cut op (s ∘ f i) (c i))

def After (t : Row) (s : Select) (op : Nat) (q : Address) (y : Label) :=
  At t q y ∧ ∃ p x, At t p x ∧ s x.slot = true ∧ Earlier t (y.prior op) p q

theorem local_cut (t : Row) (op : Nat) (s : Select) (q : Address) (y : Label) :
    At (cut op s t) q y ↔ After t s op q y := by
  cases t with
  | leaf xs =>
    simp only [cut,At,After,Earlier]
    split
    next h =>
      obtain ⟨x,m,sel⟩ := List.any_eq_true.mp h
      rw [List.mem_filter]
      constructor
      · rintro ⟨rfl,mem,b⟩
        exact ⟨⟨rfl,mem⟩,[],x,⟨rfl,m⟩,sel,rfl,rfl,b⟩
      · rintro ⟨⟨e,m⟩,_,_,_,_,_,_,b⟩
        exact ⟨e,m,b⟩
    next h =>
      constructor
      · rintro ⟨_,m⟩
        contradiction
      · rintro ⟨_,_,x,⟨_,m⟩,sel,_⟩
        exact False.elim (h (List.any_eq_true.mpr ⟨x,m,sel⟩))
  | frame g pcs f c =>
    cases q with
    | nil => simp [cut,At,After]
    | cons j q =>
      rw [cut]
      simp only [At,After]
      constructor
      · rintro ⟨mem,z,a,rfl⟩
        split at a
        next h =>
          obtain ⟨i,u,earlier⟩ := (live ..).mp h
          obtain ⟨p,x,b,sel⟩ := (source g ..).mp u
          exact ⟨⟨mem,z,a,rfl⟩,i::p,x,b,sel,.inl earlier⟩
        next =>
          obtain ⟨now,p,x,b,sel,earlier⟩ := (local_cut (c j) op (s ∘ f j) q z).mp a
          exact ⟨⟨mem,z,now,rfl⟩,j::p,_,⟨mem,x,b,rfl⟩,sel,.inr ⟨rfl,earlier⟩⟩
      · rintro ⟨⟨mem,z,a,rfl⟩,_ | ⟨i,p⟩,x,b,sel,earlier⟩
        · contradiction
        refine ⟨mem,z,?_,rfl⟩
        split
        · exact a
        next h =>
          rcases earlier with order | ⟨rfl,order⟩
          · exact False.elim (h ((live ..).mpr
              ⟨i,(source g ..).mpr ⟨p,x,b,sel⟩,order⟩))
          · obtain ⟨_,w,m,rfl⟩ := b
            exact (local_cut _ _ _ _ _).mpr ⟨a,p,w,m,sel,order⟩
termination_by structural t

theorem stable (t : Row) (op : Nat) (s : Select) (b : Bool) (p q : Address) :
    Earlier (cut op s t) b p q ↔ Earlier t b p q := by
  cases t with
  | leaf => simp [cut,Earlier]
  | frame g pcs f c =>
    cases p <;> cases q <;> simp only [cut,Earlier]
    split
    · rfl
    · rw [stable _ _ _ b]
termination_by structural t

structure Handler where
  operation : Nat
  select : Select

def residual (t : Row) : List Handler → Row
  | [] => t
  | a::rest => cut a.operation a.select (residual t rest)

theorem order (t : Row) (as : List Handler) (b p q) :
    Earlier (residual t as) b p q ↔ Earlier t b p q := by
  induction as with
  | nil => rfl
  | cons a rest ih => rw [residual,stable,ih]

/-- Declarative semantics over the original paths, independent of the
    compressed representation of any intermediate suffix. -/
inductive Present (t : Row) : List Handler → Address → Label → Prop where
  | start (h : At t p x) : Present t [] p x
  | resume {a : Handler} (src : Present t rest p x) (dst : Present t rest q y)
      (sel : a.select x.slot = true) (before : Earlier t (y.prior a.operation) p q) :
      Present t (a::rest) q y

theorem paths (t : Row) (as : List Handler) (q y) :
    At (residual t as) q y ↔ Present t as q y := by
  induction as generalizing q y with
  | nil =>
    constructor
    · exact Present.start
    · rintro h
      cases h with | start m => exact m
  | cons a rest ih =>
    rw [residual,local_cut]
    constructor
    · rintro ⟨m,p,x,h,sel,b⟩
      exact .resume ((ih p x).mp h) ((ih q y).mp m) sel ((order ..).mp b)
    · intro h
      cases h with
      | resume src dst sel b =>
        exact ⟨(ih ..).mpr dst,_,_,(ih ..).mpr src,sel,(order ..).mpr b⟩

theorem exact (t : Row) (as : List Handler) (j : Nat) :
    j ∈ slots (residual t as) ↔ ∃ p y, Present t as p y ∧ y.slot = j := by
  simp only [exported,paths]

/-- Unmarked children may be dropped without a recursive query. -/
theorem absent (t : Row) (op : Nat) (s : Select)
    (none : ∀ k ∈ slots t, s k ≠ true) : slots (cut op s t) = [] := by
  cases h : slots (cut op s t) with
  | nil => rfl
  | cons i rest =>
    have m : i ∈ slots (cut op s t) := by rw [h]; exact .head _
    obtain ⟨q,y,m,_⟩ := (exported ..).mp m
    obtain ⟨_,p,x,a,sel,_⟩ := (local_cut ..).mp m
    exact False.elim (none _ ((exported ..).mpr ⟨p,x,a,rfl⟩) sel)

def key (t : Row) (s : Select) := (slots t).filter s

/-- Cache keys need only the selected slots of this row. In particular,
    different call positions need not have identical outer renamings. -/
theorem reuse (t : Row) (op : Nat) (s u : Select) (agree : key t s = key t u)
    (q y) : At (cut op s t) q y ↔ At (cut op u t) q y := by
  rw [local_cut,local_cut,After,After]
  have eq (p x) (m : At t p x) : s x.slot = true ↔ u x.slot = true := by
    have h := (exported t x.slot).mpr ⟨p,x,m,rfl⟩
    have same : x.slot ∈ key t s ↔ x.slot ∈ key t u := by rw [agree]
    simpa only [key,List.mem_filter,h,true_and] using same
  apply and_congr_right'
  constructor
  · rintro ⟨p,x,h,a,b⟩
    exact ⟨p,x,h,(eq p x h).mp a,b⟩
  · rintro ⟨p,x,h,a,b⟩
    exact ⟨p,x,h,(eq p x h).mpr a,b⟩

open Interval.UnionFlow (walk reach)

/-- Jobs are interned by row identity and selected slot set for one
    fixed source operation. A link records a child query that could
    not be answered directly by keeping or dropping its entire row. -/
structure Jobs where
  links : Graph
  roots : List Nat
  cfg : Nat → Graph
  seeds : Nat → List Nat

theorem once (g : Graph) (seen todo) (nd : seen.Nodup) :
    (walk g seen todo).seen.Nodup := by
  fun_induction walk with
  | case1 => exact nd
  | case2 => rename_i ih; exact ih nd
  | case3 => rename_i m ih; exact ih (List.nodup_cons.mpr ⟨m,nd⟩)

def visits (w : Jobs) := reach w.links w.roots

def pops (w : Jobs) (xs : List Nat) :=
  (xs.map fun i => (scanFrom (w.cfg i) (w.seeds i)).pops).sum

def edges (w : Jobs) (xs : List Nat) := (xs.map fun i => (w.cfg i).length).sum

theorem cost (w : Jobs) (xs : List Nat) : pops w xs ≤ 2 * edges w xs := by
  induction xs with
  | nil => simp [pops]
  | cons i xs ih =>
    have h : (scanFrom (w.cfg i) (w.seeds i)).pops ≤ 2 * (w.cfg i).length := per_op _ _
    simp only [pops,edges,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem compile (w : Jobs) :
    (∀ i, i ∈ visits w ↔ ∃ j ∈ w.roots, Path w.links j i) ∧
    (visits w).Nodup ∧
    (walk w.links [] w.roots).pops + pops w (visits w) ≤
      w.roots.length + w.links.length + 2 * edges w (visits w) :=
  ⟨Interval.UnionFlow.path w.links w.roots,once _ _ _ (by simp),
   Nat.add_le_add (Interval.UnionFlow.linear ..) (cost ..)⟩

end Fresh.ScriptSlice
