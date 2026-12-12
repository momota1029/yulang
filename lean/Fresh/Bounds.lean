import Fresh.Union
import Fresh.Horn

namespace Fresh.Union
open Flow Companion Deferred Horn

/-- A fact (i, A) says the return type of binding i includes A applied
    to the common parameter. Branches contribute independent seeds. -/
abbrev Fact := Nat × Owner

def constructor (e : Term 0) : Option Owner :=
  match result e with
  | .nominal o (.leaf ()) => some o
  | _ => none

def seed (r : Rule) : Option Owner :=
  match r.rhs with
  | .seed e => constructor e
  | _ => none

def vocabulary (rs : List Rule) := rs.filterMap seed

inductive Has (d : Registry) (rs : List Rule) : Nat → Owner → Prop where
  | value : (⟨i, .seed e⟩ : Rule) ∈ rs → constructor e = some x → Has d rs i x
  | copy : (⟨i, .copy j⟩ : Rule) ∈ rs → Has d rs j x → Has d rs i x
  | dot : (⟨i, .dot j k⟩ : Rule) ∈ rs → Has d rs j x →
      m ∈ d.methods x k → Has d rs m y → Has d rs i y

theorem finite_heads {d rs i x} (h : Has d rs i x) : x ∈ vocabulary rs := by
  induction h with
  | value mem eq => exact List.mem_filterMap.mpr ⟨_, mem, eq⟩
  | copy _ _ ih => exact ih
  | dot _ _ _ _ _ ih => exact ih

/-- Positive propagation records all potential providers. Uniqueness and
    conversions are checked only after every lower bound has arrived. -/
def expand (d : Registry) (heads : List Owner) (r : Rule) : List (Clause Fact) :=
  match r.rhs with
  | .seed e => (constructor e).toList.map fun x => ⟨(r.dst, x), []⟩
  | .copy j => heads.map fun x => ⟨(r.dst, x), [(j,x)]⟩
  | .dot j k =>
    heads.flatMap fun x =>
      (d.methods x k).flatMap fun m =>
        heads.map fun y => ⟨(r.dst, y), [(j,x), (m,y)]⟩

def program (d : Registry) (rs : List Rule) :=
  rs.flatMap (expand d (vocabulary rs))

def summary (d : Registry) (rs : List Rule) := close (program d rs) []

theorem summary_exact (d rs i x) : (i,x) ∈ summary d rs ↔ Has d rs i x := by
  constructor
  · apply least (P := fun a => Has d rs a.1 a.2) _ (by simp) (i,x)
    intro clause mem ok
    obtain ⟨⟨dst,rhs⟩, hr, hc⟩ := List.mem_flatMap.mp mem
    cases rhs with
    | seed e =>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact .value hr (by simpa using ha)
    | copy j =>
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      exact .copy hr (ok (j,a) (by simp))
    | dot j k =>
      obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hc
      obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact .dot hr (ok (j,a) (by simp)) hm (ok (m,b) (by simp))
  · intro h
    induction h with
    | @value i e a mem eq =>
      apply closed _ _ ⟨(i,a), []⟩ _ (by simp)
      exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨a, by simp [eq], rfl⟩⟩
    | @copy i j a mem pre ih =>
      apply closed _ _ ⟨(i,a), [(j,a)]⟩
      · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨a, finite_heads pre, rfl⟩⟩
      · intro p hp; simp at hp; subst p; exact ih
    | @dot i j k a m b mem ha hm hb ia ib =>
      apply closed _ _ ⟨(i,b), [(j,a),(m,b)]⟩
      · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_flatMap.mpr ⟨a, finite_heads ha,
          List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨b, finite_heads hb, rfl⟩⟩⟩⟩
      · intro p hp; simp at hp; rcases hp with rfl | rfl
        · exact ia
        · exact ib

def headsAt (facts : List Fact) (i : Nat) : List Owner :=
  (facts.filter (fun p => decide (p.1 = i))).map Prod.snd

theorem head_mem (facts i x) : x ∈ headsAt facts i ↔ (i,x) ∈ facts := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, m, rfl⟩ := List.mem_map.mp h
    have e : a = i := of_decide_eq_true (List.mem_filter.mp m).2
    subst i
    exact (List.mem_filter.mp m).1
  · intro h
    exact List.mem_map.mpr ⟨(i,x), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

end Fresh.Union
