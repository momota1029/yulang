import Fresh.BodyBounds

/-!
Use the existing name-resolved return expressions as the sole source
of both dependency discovery and structural typing. The nominal model
admits exactly one payload, the common parameter of the unary functions.
-/
namespace Fresh.BodySource
open Deferred Components Fresh.Union

/-- Direct references of a source body, including the function producing
    a receiver and the actual declaration selected on that receiver. -/
def Ref (d : Registry) (group : Group) : Body → Nat → Prop
  | .value _, _ => False
  | .call i, j => j = i
  | .select i k, j => j = i ∨ ∃ o, Pick d group i k o j
  | .branch a b, j => Ref d group a j ∨ Ref d group b j

/-- A local certificate from the current round. Its nominal payload
    claim is expressed using the independent evaluation of Flow.Term. -/
def Settled (d : Registry) (rs : List Rule) (facts : List Fact) : Body → Prop
  | .value e => ∃ o, ∀ x : Input,
      Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x)
  | .call _ => True
  | .select i k => ∃ o j, choose d (headsAt facts i) k = .ok (o,j) ∧ Chosen d rs i k o j
  | .branch a b => Settled d rs facts a ∧ Settled d rs facts b

variable {d : Registry} {rs : List Rule} {g : Graph} {root i : Nat}

theorem settled_body (base : initial rs ⊆ g) (ok : Ready d rs g root)
    (path : Path g root i) {b} (sub : Deferred.generate i b ⊆ rs) :
    Settled d rs (roundFacts d rs g) b := by
  induction b with
  | value e =>
    have h := ok ⟨i,.seed e⟩ (sub (by simp [Deferred.generate])) path
    change (constructor e).isSome = true at h
    simpa only [Settled, ← constructor_exact, Option.isSome_iff_exists] using h
  | call => trivial
  | select j k =>
    obtain ⟨o,m,eq,_,chosen⟩ := choice_fixed base ok path
      (show (⟨i,.dot j k⟩ : Rule) ∈ rs from sub (by simp [Deferred.generate]))
    exact ⟨o,m,eq,chosen⟩
  | branch a b ia ib =>
    exact ⟨ia (fun _ h => sub (List.mem_append_left _ h)),
      ib (fun _ h => sub (List.mem_append_right _ h))⟩

private def Depends (d : Registry) (rs : List Rule) (j : Nat) : Source → Prop
  | .seed _ => False
  | .copy f => j = f
  | .dot f k => j = f ∨ ∃ o, Chosen d rs f k o j

private theorem emitted (d group i b j l) :
    (∃ r ∈ Deferred.generate i b, r.dst = l ∧ Depends d (constraints group) j r.rhs) ↔
      i = l ∧ Ref d group b j := by
  induction b with
  | branch a b ia ib =>
    simp only [Deferred.generate,List.mem_append,or_and_right,exists_or,ia,ib,Ref,and_or_left]
  | _ => simp [Deferred.generate, Depends, Ref, pick_exact]

private theorem ref_rule (d group i j) :
    (∃ b, (i,b) ∈ group ∧ Ref d group b j) ↔
      (i,j) ∈ initial (constraints group) ∨
      ∃ f k o, (⟨i,.dot f k⟩ : Rule) ∈ constraints group ∧ Chosen d (constraints group) f k o j := by
  let rs := constraints group
  have mem : (∃ r ∈ rs, r.dst = i ∧ Depends d rs j r.rhs) ↔
      ∃ b, (i,b) ∈ group ∧ Ref d group b j := by
    constructor
    · rintro ⟨r,h,eq,dep⟩
      obtain ⟨⟨l,b⟩,hb,hr⟩ := List.mem_flatMap.mp h
      obtain ⟨rfl,ref⟩ := (emitted d group l b j i).mp ⟨r,hr,eq,dep⟩
      exact ⟨b,hb,ref⟩
    · rintro ⟨b,hb,ref⟩
      obtain ⟨r,hr,eq,dep⟩ := (emitted d group i b j i).mpr ⟨rfl,ref⟩
      exact ⟨r,List.mem_flatMap.mpr ⟨(i,b),hb,hr⟩,eq,dep⟩
  rw [← mem]
  constructor
  · rintro ⟨⟨l,rhs⟩,h,rfl,dep⟩
    cases rhs with
    | seed => contradiction
    | copy f =>
      cases dep
      exact .inl (List.mem_flatMap.mpr ⟨_,h,by simp⟩)
    | dot f k =>
      rcases dep with rfl | ⟨o,choice⟩
      · exact .inl (List.mem_flatMap.mpr ⟨_,h,by simp⟩)
      · exact .inr ⟨f,k,o,h,choice⟩
  · rintro (edge | ⟨f,k,o,site,choice⟩)
    · obtain ⟨⟨l,rhs⟩,h,e⟩ := List.mem_flatMap.mp edge
      cases rhs <;> simp at e
      · obtain ⟨rfl,rfl⟩ := e
        exact ⟨_,h,rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := e
        exact ⟨_,h,rfl,.inl rfl⟩
    · exact ⟨_,site,rfl,.inr ⟨o,choice⟩⟩

/-- The computed graph and the references of the original bodies agree
    in both directions, including selections whose result was still empty. -/
theorem dependencies {group report} (h : analyze d group = some report) (i j) :
    (i,j) ∈ report.graph ↔ ∃ b, (i,b) ∈ group ∧ Ref d group b j :=
  (report_edges h i j).trans (ref_rule d group i j).symm

theorem registered {group} (base : initial (constraints group) ⊆ g)
    (ok : Ready d (constraints group) g root) (path : Path g root i)
    {b j} (mem : (i,b) ∈ group) (ref : Ref d group b j) : (i,j) ∈ g := by
  rcases (ref_rule d group i j).mp ⟨b,mem,ref⟩ with edge | ⟨f,k,o,site,choice⟩
  · exact base edge
  · exact outgoing_fixed base ok path ((graph_exact _ _ _ _).mpr
      (.inr ⟨f,k,o,site,choice.1,choice.2.1.1⟩))

/-- Reachability defined entirely by the references of source terms. -/
inductive Walk (d : Registry) (group : Group) (start : Nat) : Nat → Prop where
  | refl : Walk d group start start
  | next {i j : Nat} {b : Body} : Walk d group start i → (i,b) ∈ group → Ref d group b j →
      Walk d group start j

variable {group : Group}

theorem edges_at (base : initial (constraints group) ⊆ g)
    (ok : Ready d (constraints group) g root) (limit : g ⊆ regroup d (constraints group))
    (path : Path g root i) (j) :
    (i,j) ∈ g ↔ ∃ b, (i,b) ∈ group ∧ Ref d group b j := by
  constructor
  · intro e
    apply (ref_rule _ _ _ _).mpr
    rcases (graph_exact _ _ _ _).mp (limit e) with old | ⟨f,k,o,site,head,found⟩
    · exact .inl old
    obtain ⟨a,m,_,_,choice⟩ := choice_fixed base ok path site
    have he := choice.2.2.1 o head j found
    subst o
    have same := choice.2.1.2 j found
    subst j
    exact .inr ⟨f,k,a,site,choice⟩
  · rintro ⟨b,mem,ref⟩
    exact registered base ok path mem ref

theorem paths_at (base : initial (constraints group) ⊆ g)
    (ok : Ready d (constraints group) g root) (limit : g ⊆ regroup d (constraints group))
    (path : Path g root i) (j) :
    Path g i j ↔ Walk d group i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | next p edge ih =>
      obtain ⟨b,mem,ref⟩ := (edges_at base ok limit (path.trans p) _).mp edge
      exact .next ih mem ref
  · intro h
    induction h with
    | refl => exact .refl
    | next _ mem ref ih => exact .next ih (registered base ok (path.trans ih) mem ref)

theorem same_at (base : initial (constraints group) ⊆ g)
    (ok : Ready d (constraints group) g root) (limit : g ⊆ regroup d (constraints group)) (j) :
    same g root j = true ↔ Walk d group root j ∧ Walk d group j root := by
  rw [same_exact]
  constructor
  · rintro ⟨out,back⟩
    exact ⟨(paths_at base ok limit .refl _).mp out,(paths_at base ok limit out _).mp back⟩
  · rintro ⟨out,back⟩
    have h := (paths_at base ok limit .refl _).mpr out
    exact ⟨h,(paths_at base ok limit h _).mpr back⟩

end Fresh.BodySource
