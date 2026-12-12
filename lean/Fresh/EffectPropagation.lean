import Fresh.EffectInference
import Fresh.Horn

/-! Finalization of one block with whole-row forwarding between members.
    Propagate known parents and uninstantiated tails as different facts. -/
namespace Fresh.Effect.Block

inductive Head where
  | known (parent : Nat)
  | tail (slot : Nat)
  deriving DecidableEq, Repr

structure Member where
  name : Nat
  heads : List Head
  calls : List Nat
  annotation : Option (List Nat)
  deriving DecidableEq, Repr

abbrev Fact := Nat × Head

def Model (ds : List Member) (m : Fact → Prop) :=
  ∀ d ∈ ds, (∀ x ∈ d.heads, m (d.name,x)) ∧
    ∀ j ∈ d.calls, ∀ x, m (j,x) → m (d.name,x)

def Forced (ds : List Member) (f : Fact) := ∀ m, Model ds m → m f

def heads (ds : List Member) := ds.flatMap Member.heads

def initial (ds : List Member) : List Fact :=
  ds.flatMap fun d => d.heads.map fun x => (d.name,x)

def rules (ds : List Member) : List (Horn.Clause Fact) :=
  ds.flatMap fun d => d.calls.flatMap fun j =>
    (heads ds).map fun x => ⟨(d.name,x),[(j,x)]⟩

def snapshot (ds : List Member) := Horn.close (rules ds) (initial ds)

variable {ds : List Member} {f : Fact}

theorem supported (h : f ∈ snapshot ds) : f.2 ∈ heads ds := by
  rcases Horn.origin h with seed | ⟨c,m,rfl⟩
  · obtain ⟨d,md,e⟩ := List.mem_flatMap.mp seed
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp e
    exact List.mem_flatMap.mpr ⟨d,md,mx⟩
  · obtain ⟨_,_,e⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp e
    exact mx

theorem snapshot_model (ds : List Member) : Model ds (· ∈ snapshot ds) := by
  intro d md
  constructor
  · intro x mx
    exact Horn.keep _ _ (List.mem_flatMap.mpr ⟨d,md,List.mem_map.mpr ⟨x,mx,rfl⟩⟩)
  · intro j mj x h
    have m : (⟨(d.name,x),[(j,x)]⟩ : Horn.Clause Fact) ∈ rules ds :=
      List.mem_flatMap.mpr ⟨d,md,List.mem_flatMap.mpr ⟨j,mj,
        List.mem_map.mpr ⟨x,supported h,rfl⟩⟩⟩
    exact Horn.closed _ _ _ m (by simpa only [List.forall_mem_singleton,snapshot] using h)

theorem snapshot_exact (ds : List Member) (f : Fact) :
    f ∈ snapshot ds ↔ Forced ds f := by
  refine ⟨fun h m ok => ?_,fun h => h _ (snapshot_model ds)⟩
  apply Horn.least (P := m) _ _ f h
  · intro r mem req
    obtain ⟨d,md,e⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,mj,e⟩ := List.mem_flatMap.mp e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    exact (ok d md).2 j mj x (req _ List.mem_cons_self)
  · intro t mt
    obtain ⟨d,md,e⟩ := List.mem_flatMap.mp mt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp e
    exact (ok d md).1 _ mx

theorem forced_congr {es : List Member} (eq : ∀ d, d ∈ ds ↔ d ∈ es) (f) :
    Forced ds f ↔ Forced es f := by
  simp only [Forced,Model,eq]

end Fresh.Effect.Block
