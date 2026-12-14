import Fresh.ScriptRowProducts
import Fresh.EffectArgsCall

/-! §§3.3, 3b.3, 4.3. A default contributes its value and immediate
    effects at the application of the record. A conditional inclusion
    can be kept open across another function boundary by replacing each
    source of possible absence with its incoming alternatives. -/
namespace Fresh.Effect.ScriptRows.Defaults

variable {n : Nat} {α β : Type}

structure Link (α : Type) where
  sources : List α
  edge : Nat × Nat

def reopen (w : Link α) (origins : α → List β) : Link β :=
  ⟨w.sources.flatMap origins,w.edge⟩

def selected (absent : α → Bool) (w : Link α) : Option (Nat × Nat) :=
  if w.sources.any absent then some w.edge else none

theorem opened (w : Link α) (origins : α → List β) (absent : β → Bool) :
    selected absent (reopen w origins) =
      selected (fun i => (origins i).any absent) w := by
  have eq : (w.sources.flatMap origins).any absent =
      w.sources.any (fun i => (origins i).any absent) := by
    induction w.sources with
    | nil => rfl
    | cons a xs ih => simp [ih]
  simp [selected,reopen,eq]

def connect (g : Graph) (ws : List (Link α)) (absent : α → Bool) : Graph :=
  { g with edges := g.edges ++ ws.filterMap (selected absent) }

theorem compose (g : Graph) (ws : List (Link α)) (origins : α → List β) (absent : β → Bool) :
    connect g (ws.map (fun w => reopen w origins)) absent =
      connect g ws (fun i => (origins i).any absent) := by
  simp [connect,List.filterMap_map,Function.comp_def,opened]

def Required (ws : List (Link α)) (absent : α → Bool) (r : Nat → Row n) : Prop :=
  ∀ w ∈ ws, ∀ i ∈ w.sources, absent i = true → ∀ m, r w.edge.1 m → r w.edge.2 m

theorem models (g : Graph) (ws : List (Link α)) (absent : α → Bool)
    (ρ : Atom → Row n) (r : Nat → Row n) :
    (connect g ws absent).Model ρ r ↔ g.Model ρ r ∧ Required ws absent r := by
  constructor
  · rintro ⟨seed,edges⟩
    refine ⟨⟨seed,fun i j e => edges i j (List.mem_append.mpr (.inl e))⟩,?_⟩
    intro w mem i src h
    have ok : w.sources.any absent = true := List.any_eq_true.mpr ⟨i,src,h⟩
    apply edges
    exact List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨w,mem,by simp [selected,ok]⟩))
  · rintro ⟨⟨seed,edges⟩,req⟩
    refine ⟨seed,?_⟩
    intro i j e
    rcases List.mem_append.mp e with e | e
    · exact edges i j e
    obtain ⟨w,mem,h⟩ := List.mem_filterMap.mp e
    unfold selected at h
    split at h
    · rename_i test
      obtain ⟨a,src,hole⟩ := List.any_eq_true.mp test
      simpa [Option.some.inj h] using req w mem a src hole
    · contradiction

/-- The signed row bound of the selected defaults in an arbitrary
    surrounding inclusion graph, including recursive uses. -/
theorem exact (g : Graph) (ws : List (Link α)) (absent : α → Bool)
    (input shared : Nat → Row n) (port : Nat) (m : Mark n) :
    (connect g ws absent).result (Atom.eval input shared) port m ↔
      ∀ r, g.Model (Atom.eval input shared) r → Required ws absent r → r port m := by
  rw [Graph.exact]
  simp only [models,and_imp]

open Fresh.Effect.Branch.Regular.Nested.Args

def slots (p : Pack α) : List (Option α) :=
  (if p.record.isSome then [none] else []) ++ p.rest.map some

/-- A later named argument shifts the formal index of every positional
    expression, including the ones to its left. -/
theorem positional (xs : List (Arg α)) (head kind) (h : names xs ≠ []) (i : Nat) :
    ∃ p, group head kind xs = some p ∧ p.record = some (names xs) ∧
      (slots p)[i+1]? = (positions xs)[i]?.map some := by
  refine ⟨_,named_first head kind xs h,rfl,?_⟩
  simp [slots]

end Fresh.Effect.ScriptRows.Defaults
