import Fresh.ScriptSelectedLeast

/-! §7.3. A display name denotes a union, including when strict and
    filtered paths co-occur. The name certificate uses the ports of the
    uncompressed arrows and the names at each public result position. -/
namespace Fresh.Effect.ScriptRows.Display
open Selected

structure Site where
  ports : List Nat
  names : List String
  deriving DecidableEq

structure Report where
  labels : List (Nat × String)
  sites : List Site

namespace Report
variable (d : Report) {n : Nat}

/-- Every slot is named. A displayed name is present exactly where
    each of its individual ports is used. -/
def check := d.sites.all fun s =>
  (s.ports.all fun i => d.labels.any fun p => decide (p.1 = i)) &&
  (s.names.all fun a => d.labels.any fun p => decide (p.2 = a)) &&
  d.labels.all fun p => decide (p.1 ∈ s.ports ↔ p.2 ∈ s.names)

def compact := d.labels.all fun i => d.labels.all fun j =>
  !(d.sites.all fun s => decide (i.1 ∈ s.ports ↔ j.1 ∈ s.ports)) || decide (i.2 = j.2)

def denotation (rows : Nat → Row n) (a : String) : Row n :=
  fun x => ∃ i, (i,a) ∈ d.labels ∧ rows i x

def read (rows : Nat → Row n) (s : Site) : Row n :=
  fun x => ∃ a ∈ s.names, d.denotation rows a x

/-- The same name can describe a union of response types. Every
    occurrence, including one in a result field, must be checked. -/
theorem unionExact (ok : d.check = true) (s : Site) (mem : s ∈ d.sites)
    {α : Type} (types : Nat → α → Prop) (x : α) :
    (∃ a ∈ s.names, ∃ i, (i,a) ∈ d.labels ∧ types i x) ↔ ∃ i ∈ s.ports, types i x := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨cover,_⟩,sites⟩ := ok s mem
  constructor
  · rintro ⟨a,m,i,hp,hit⟩
    exact ⟨i,(sites _ hp).mpr m,hit⟩
  · rintro ⟨i,m,hit⟩
    obtain ⟨⟨j,a⟩,hp,rfl⟩ := cover i m
    exact ⟨a,(sites _ hp).mp m,j,hp,hit⟩

theorem exact (ok : d.check = true) (s : Site) (mem : s ∈ d.sites)
    (rows : Nat → Row n) (x : Mark n) :
    d.read rows s x ↔ ∃ i ∈ s.ports, rows i x :=
  d.unionExact ok s mem rows x

/-- With maximal compression, two labels agree iff no observation
    separates the ports. Nothing here equates the rows on the ports. -/
theorem together (ok : d.check = true) (small : d.compact = true) {i j : Nat} {a b : String}
    (l : (i,a) ∈ d.labels) (r : (j,b) ∈ d.labels) :
    a = b ↔ ∀ s ∈ d.sites, (i ∈ s.ports ↔ j ∈ s.ports) := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · rintro rfl s m
    exact ((ok s m).2 _ l).trans ((ok s m).2 _ r).symm
  · intro agree
    have h := List.all_eq_true.mp (List.all_eq_true.mp small _ l) _ r
    have yes : (d.sites.all fun s => decide (i ∈ s.ports ↔ j ∈ s.ports)) = true :=
      List.all_eq_true.mpr fun s m => decide_eq_true (agree s m)
    rw [yes] at h
    simp at h
    exact h

def paths (c : Choice) (input : Row n) (i : Nat) : Row n := fun o =>
  ∃ p ∈ c.family.inputs, p.src = i ∧ (c.family.report p).forced c.family.paths.result input o

theorem projection (ok : d.check = true) (c : Choice) (valid : c.check = true)
    (s : Site) (mem : s ∈ d.sites) (same : s.ports = c.family.inputs.map Shared.Input.src)
    (input : Row n) (x : Mark n) :
    d.read (paths c input) s x ↔ c.family.output input x := by
  rw [d.exact ok s mem,same,c.projected valid]
  constructor
  · rintro ⟨_,_,p,hp,_,h⟩
    exact ⟨p,hp,h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p.src,List.mem_map.mpr ⟨p,hp,rfl⟩,p,hp,rfl,h⟩

theorem principal (ok : d.check = true) (c : Choice) (valid : c.check = true)
    (apart : c.disjoint = true) (quiet : c.family.emitted = [])
    (s : Site) (mem : s ∈ d.sites) (same : s.ports = c.family.inputs.map Shared.Input.src)
    (input pre output : Row n) :
    c.Covers input pre output ↔ ∀ o, join (d.read (paths c input) s) pre o → output o := by
  have eq : d.read (paths c input) s = input := funext fun o => propext
    ((d.projection ok c valid s mem same input o).trans (c.unchanged valid apart quiet input o))
  rw [eq]
  exact c.mixed valid apart quiet input pre output

end Report
end Fresh.Effect.ScriptRows.Display
