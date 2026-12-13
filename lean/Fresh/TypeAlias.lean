import Fresh.UnionReach

/-! §4.6. A declaration "type a = b" contributes the edge (b,a).
    Nodes are resolved name IDs. Roots denote existing primitive types. -/
namespace Fresh.Interval.UnionFlow.TypeAlias
open Components

structure Table where
  roots : List Nat
  edges : Graph
  initial : ∀ {b a}, (b,a) ∈ edges → a ∉ roots
  single : ∀ {u v a}, (u,a) ∈ edges → (v,a) ∈ edges → u = v

def Resolves (t : Table) (a r : Nat) := r ∈ t.roots ∧ Path t.edges r a

theorem same (t : Table) {a b} (e : (b,a) ∈ t.edges) (r) :
    Resolves t a r ↔ Resolves t b r := by
  constructor
  · rintro ⟨m,p⟩
    cases p with
    | refl => exact False.elim (t.initial e m)
    | next prev h =>
      cases t.single h e
      exact ⟨m,prev⟩
  · exact fun ⟨m,p⟩ => ⟨m,.next p e⟩

theorem unique (t : Table) {a r s} (first : Resolves t a r)
    (other : Resolves t a s) : r = s := by
  obtain ⟨m,p⟩ := first
  induction p with
  | refl =>
    obtain ⟨_,q⟩ := other
    cases q with
    | refl => rfl
    | next _ e => exact False.elim (t.initial e m)
  | next _ e ih => exact ih ((same t e _).mp other)

def accepts (t : Table) :=
  let found := reach t.edges t.roots
  t.edges.all (fun e => decide (e.2 ∈ found))

theorem exact (t : Table) : accepts t = true ↔
    ∀ e ∈ t.edges, ∃ r, Resolves t e.2 r ∧ ∀ s, Resolves t e.2 s → r = s := by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq,path]
  constructor
  · intro h e m
    obtain ⟨r,mem,p⟩ := h e m
    exact ⟨r,⟨mem,p⟩,fun _ q => unique t ⟨mem,p⟩ q⟩
  · intro h e m
    obtain ⟨r,⟨mem,p⟩,_⟩ := h e m
    exact ⟨r,mem,p⟩

theorem bound (t : Table) :
    (walk t.edges [] t.roots).pops ≤ t.roots.length + t.edges.length :=
  linear t.edges t.roots
end Fresh.Interval.UnionFlow.TypeAlias
