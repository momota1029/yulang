import Fresh.UnionReturnCode
import Fresh.UnionReturnLaws

/-! Concrete input keys and finite return masks. Instances share a
    representation for the tagged result; there is no product of choices
    for its parameters. Each key has a single monomorphic signature. -/
namespace Fresh.Interval.UnionFlow.Returns
open Fresh.Mono (Index)
open Specialize (key key_eq requests)

structure Entry where
  kind : Kind
  outputs : List (Nat × List Base)
  body : Block
  deriving Repr

def Entry.row (e : Entry) : Row := fun j k => ∃ xs, (j,xs) ∈ e.outputs ∧ k ∈ xs
def Entry.Offers (e : Entry) (k : Kind) (r : Row) :=
  e.kind = k ∧ ∀ j, Sub (e.row j) (r j)

abbrev Image := List (Nat × Entry)
abbrev Table := Index Entry

def bits (q : Scheme Base) (a : Base) := atoms.filter fun k =>
  q.lower k || (q.copy && decide (k = a))

def pack (ds : Catalog) (d : Def) (k : Kind) (qs : Nat → Scheme Base) (a : Base) : Entry :=
  ⟨k,(ports ds k).map fun j => (j,bits (qs j) a),lower d.body⟩

def instanceOf (ds : Catalog) (b : Bank) (d : Defs) (i : Nat) (a : Base) : Option Entry :=
  (b i).bind fun (k,qs) =>
    if (ports ds k).all fun j => (qs j).upper a then some (pack ds (d i) k qs a) else none

theorem packed_row (ds d k qs a j x) :
    (pack ds d k qs a).row j x ↔
      j ∈ ports ds k ∧ ((qs j).lower x = true ∨ ((qs j).copy = true ∧ x = a)) := by
  have mem (j) : x ∈ bits (qs j) a ↔
      ((qs j).lower x = true ∨ ((qs j).copy = true ∧ x = a)) := by simp [bits,all]
  rw [← mem]
  constructor
  · rintro ⟨xs,m,h⟩
    obtain ⟨l,inList,eq⟩ := List.mem_map.mp m
    cases eq
    exact ⟨inList,h⟩
  · exact fun ⟨m,h⟩ => ⟨_,List.mem_map.mpr ⟨j,m,rfl⟩,h⟩

theorem admitted (ds b d i a k r) :
    (∃ e, instanceOf ds b d i a = some e ∧ e.Offers k r) ↔ view ds b i k (atom a) r := by
  constructor
  · rintro ⟨e,ok,eq,sub⟩
    obtain ⟨⟨l,qs⟩,hit,h⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at h
    split at h <;> try contradiction
    rename_i high
    rw [List.all_eq_true] at high
    cases h
    change l = k at eq
    subst l
    refine ⟨qs,hit,fun j m => ⟨fun x hx => ?_,fun x hx => sub j x ?_,fun c x hx => sub j x ?_⟩⟩
    · cases hx; exact high j m
    · exact (packed_row ..).mpr ⟨m,.inl hx⟩
    · exact (packed_row ..).mpr ⟨m,.inr ⟨c,hx⟩⟩
  · rintro ⟨qs,h,offers⟩
    refine ⟨pack ds (d i) k qs a,?_,rfl,?_⟩
    · rw [instanceOf,h,Option.bind_some]
      exact ite_eq_left (List.all_eq_true.mpr fun j m => (offers j m).1 _ rfl)
    · intro j x mem
      rcases (packed_row ..).mp mem with ⟨m,lo|⟨copy,eq⟩⟩
      · exact (offers j m).2.1 x lo
      · exact (offers j m).2.2 copy x eq

theorem body_eq {ds b d i a e} (h : instanceOf ds b d i a = some e) :
    e.body = lower (d i).body := by
  obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hit
  split at hit
  · cases hit; rfl
  contradiction

def assemble (ds : Catalog) (b : Bank) (d : Defs) (xs : List (Nat × Base)) : Image :=
  xs.filterMap fun (i,a) => (instanceOf ds b d i a).map (key i a,·)

def load : Image → Table
  | [] => .empty
  | (k,e)::xs => (load xs).write k e

def build (m : Module) (b : Bank) :=
  assemble m.catalog b m.defs (requests m.names.eraseDups)

def analyze (m : Module) : Option Bank :=
  if m.deps.closed then infer m.catalog m.defs empty m.groups else none

def compile (m : Module) : Option Image := (analyze m).map (build m)

theorem request_mem (ns i a) : (i,a) ∈ requests ns ↔ i ∈ ns := by
  simp [requests,all]

theorem fetch (ds b d xs i a) :
    (load (assemble ds b d xs)).read (key i a) =
      if (i,a) ∈ xs then instanceOf ds b d i a else none := by
  induction xs with
  | nil => simp [load,assemble]
  | cons x xs ih =>
    obtain ⟨j,c⟩ := x
    simp only [assemble,List.filterMap_cons]
    unfold assemble at ih
    cases eq : instanceOf ds b d j c with
    | none =>
      by_cases same : (i,a) = (j,c)
      · cases same; simp [ih,eq]
      · simp [ih,same]
    | some e =>
      by_cases same : (i,a) = (j,c)
      · cases same; simp [load,eq]
      · have ne : key i a ≠ key j c := fun h => same (by simp only [Prod.mk.injEq]; exact (key_eq ..).mp h)
        simp [load,ih,ne,same]

theorem lookup_entry (m b i a) :
    (load (build m b)).read (key i a) =
      if i ∈ m.names then instanceOf m.catalog b m.defs i a else none := by
  simp only [build,fetch,request_mem,List.mem_eraseDups]

theorem import_ok {m b} (ok : analyze m = some b) :
    m.Closed ∧ infer m.catalog m.defs empty m.groups = some b ∧ m.Solution (view m.catalog b) := by
  unfold analyze at ok
  split at ok
  next closed =>
    have h := m.closed.mp closed
    exact ⟨h,ok,(m.solution h _).mpr ⟨(infer_exact ..).mp ⟨_,ok⟩,
      fun _ _ => congrFun (interface_exact ok) _⟩⟩
  contradiction

theorem assigned {ds d prev gs b i q} (ok : infer ds d prev gs = some b) (hit : b i = some q) :
    prev i = some q ∨ ∃ g ∈ gs, i ∈ g := by
  induction gs generalizing prev with
  | nil => cases ok; exact .inl hit
  | cons g rest ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    rcases ih tail with h|⟨s,mem,t⟩
    · by_cases m : i ∈ g
      · exact .inr ⟨g,.head _,m⟩
      · unfold inferGroup checkGroup at head
        simp only at head
        split at head
        · cases head; exact .inl (by simpa only [ite_eq_right m] using h)
        · contradiction
    · exact .inr ⟨s,.tail _ mem,t⟩

theorem declared {m b i q} (ok : analyze m = some b) (hit : b i = some q) :
    i ∈ m.names := by
  obtain ⟨closed,solved,_⟩ := import_ok ok
  rcases assigned solved hit with h|⟨g,mem,here⟩
  · contradiction
  rw [m.groups_eq,List.mem_reverse] at mem
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp mem
  have built := Scc.Program.scheduled ((Scc.Program.closed_exact _).mp (m.closed.mpr closed))
  exact (built.1.whole h here).2


def step (t : Table) (f : Exec) : Exec := fun i v =>
  match t.read (key i v.kind) with
  | none => .stuck
  | some e => execute f (fun _ => .scalar v) e.body

def drive (t : Table) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => step t (drive t n)

theorem step_refines (m b) {f g : Exec}
    (ih : ∀ i v, Refines .stuck (f i v) (g i v)) (i v) :
    Refines .stuck (step (load (build m b)) f i v)
      (evaluate g (fun _ => .scalar v) (m.defs i).body) := by
  simp only [step,lookup_entry]
  split
  · exact .inl rfl
  next e h =>
    split at h
    · rw [body_eq h,lowered]; exact mono ih _ _
    contradiction

theorem refines (m b n i v) :
    Refines .stuck (drive (load (build m b)) n i v) (run m.defs n i v) := by
  induction n generalizing i v with
  | zero => exact refl
  | succ n ih => exact step_refines m b ih i v

theorem concrete {m b i k a r x} (ok : analyze m = some b)
    (h : view m.catalog b i k a r) (hv : a x) :
    i ∈ m.names ∧ view m.catalog b i k (atom x) r ∧
      ∃ e, instanceOf m.catalog b m.defs i x = some e ∧ e.Offers k r := by
  obtain ⟨qs,hit,offers⟩ := h
  have use : view m.catalog b i k (atom x) r := by
    refine ⟨qs,hit,fun j m => ⟨?_,(offers j m).2.1,?_⟩⟩
    · intro y hy; cases hy; exact (offers j m).1 _ hv
    · intro c y hy; cases hy; exact (offers j m).2.2 c _ hv
  exact ⟨declared ok hit,use,(admitted ..).mpr use⟩

theorem step_safe {m b} (ok : analyze m = some b) {f}
    (ih : Implements m.catalog f (view m.catalog b)) :
    Implements m.catalog (step (load (build m b)) f) (view m.catalog b) := by
  intro i k a r h v hv
  obtain ⟨mem,use,e,called,_⟩ := concrete ok h hv
  have sol := (import_ok ok).2.2
  obtain ⟨s,ty,eq,input,output⟩ := ((sol i mem).2 _ _ _).mp use
  have calls : Implements m.catalog f
      (localUse m.catalog m.defs (m.deps.members i) (view m.catalog b) s) := by
    intro j l u w accepted
    rw [localUse] at accepted
    split at accepted
    next member =>
      have known := ((m.deps.members_exact i j).mp member).1
      apply ih j l u w
      apply ((sol j known).2 _ _ _).mpr
      rw [Scc.Program.same_members member]
      exact ⟨s,ty,accepted⟩
    exact ih j l u w accepted
  simp only [step,lookup_entry,ite_eq_left mem,called,body_eq called,lowered]
  apply wider (evaluate_ok calls (ty.1 i (Scc.Program.self mem)) _) eq output
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨rfl,input _ rfl⟩

theorem safe {m b} (ok : analyze m = some b) (n) :
    Implements m.catalog (drive (load (build m b)) n) (view m.catalog b) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ n ih => exact step_safe ok ih

end Fresh.Interval.UnionFlow.Returns
