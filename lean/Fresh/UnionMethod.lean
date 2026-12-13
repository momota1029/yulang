import Fresh.EffectRoleRequirements

/-! A caller resolves each dot on the whole receiver. An explicit
    handler needs no lookup. A role consumes only the value, preserving
    the marked row for later handlers. The choices stored for a root are
    replayed at its exits without performing selection again. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect (raw)
open Fresh.Effect.Branch.Method.Mixed (pick pick_exact pick_iff Selected Available)
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Step Body)
open Fresh.Effect.Branch.Method.Mixed (Catalog Pick)
variable {n : Nat}

structure Roles (n : Nat) where
  catalog : Catalog n := ⟨fun _ => 0,fun _ _ => [],fun _ => 0,fun _ _ => none⟩
  needs : Components.Graph := []

variable (w : Roles n)

def choose (s : Summary n) : Step n → Option (Pick n)
  | .explicit h => some (.act h)
  | .dot c => pick c (w.catalog.indexed w.needs) s

def Matches (s : Summary n) : Step n → Pick n → Prop
  | .explicit h,k => k = .act h
  | .dot c,k => Selected c w.catalog s k ∧
      ∀ r m, (c.site s.vals).Answers (fun j => ∃ op, raw op ∈ s.row ∧ op.parent = j)
        (.unique (.role r m)) → w.catalog.Supports w.needs s.vals r

theorem choose_exact (s k h) : choose w s k = some h ↔ Matches w s k h := by
  cases k with
  | explicit => simp [choose,Matches,eq_comm]
  | dot c =>
    rw [choose,Catalog.indexed_eq,pick_iff,pick_exact,Matches]
    simp only [Available,← Fresh.Effect.Dot.Site.resolve_exact _ _
      (Fresh.Effect.Block.visible_exact s.row)]
    rfl

def select : List (Step n) → Summary n → Option (List (Pick n))
  | [],s => if Action.boundary s then some [] else none
  | k :: ks,s => do
    let h ← choose w s k
    let t ← h.infer w.catalog s
    return h :: (← select ks t)

def Selects : List (Step n) → Summary n → List (Pick n) → Prop
  | [],s,hs => Action.Closed s ∧ hs = []
  | k :: ks,s,hs => ∃ h t rest, Matches w s k h ∧ h.Typing w.catalog s t ∧
    Selects ks t rest ∧ hs = h :: rest

theorem select_exact (ks : List (Step n)) (s hs) :
    select w ks s = some hs ↔ Selects w ks s hs := by
  induction ks generalizing s hs with
  | nil =>
    simp only [select,Selects,← Action.boundary_exact]
    cases e : Action.boundary s <;> simp [eq_comm]
  | cons k ks ih =>
    simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      choose_exact,Pick.exact,ih,Selects]
    exact ⟨fun ⟨h,a,t,b,r,c,e⟩ => ⟨h,t,r,a,b,c,e.symm⟩,
      fun ⟨h,t,r,a,b,c,e⟩ => ⟨h,a,t,b,r,c,e.symm⟩⟩

def wrap (hs : List (Pick n)) (t : Term n) := hs.foldl Pick.wrap t

theorem expansion {ks s hs} (ok : Selects w ks s hs) {t} (input : Term.Typing t {} s) :
    ∃ u, (wrap hs t).Typing {} u ∧ Action.Closed u := by
  induction ks generalizing s hs t with
  | nil =>
    obtain ⟨closed,rfl⟩ := ok
    exact ⟨_,input,closed⟩
  | cons _ _ ih =>
    obtain ⟨_,_,_,_,ty,rest,rfl⟩ := ok
    exact ih rest (Pick.expansion input ty)

open Action (operations values instructions emitted_nodes)

def added : Pick n → Nat
  | .act h => 1 + operations h.operations + values h.values
  | .role i => 1 + 3 * i.body.nodes

theorem wrap_size (hs : List (Pick n)) (t) :
    instructions (Fresh.Effect.Branch.Machine.emit (wrap hs t)) ≤ Action.nodes t + (hs.map added).sum := by
  induction hs generalizing t with
  | nil => simp [wrap,emitted_nodes]
  | cons h hs ih =>
    have step : Action.nodes (h.wrap t) ≤ Action.nodes t + added h := by
      cases h with
      | act => simp only [Pick.wrap,Body.wrap,Action.nodes,added]; omega
      | role i =>
        have bound := Pick.size t i
        simp only [emitted_nodes,added] at bound ⊢
        omega
    simp only [wrap,List.foldl_cons,List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact Nat.le_trans (ih _) (Nat.add_le_add_right step _)

end Fresh.Interval.UnionFlow.Tail
