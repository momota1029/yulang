import Yulang.BindingClauses
import Yulang.ProductDispatch

/-! §§6.3–6.4. The resolved client fragment retains a method's
declaration identity before lowering variable references. Collect its
dictionary arguments from source occurrences and prove that each
occurrence reads the slot the linker supplies. Ordinary captures are
shifted behind the dictionary prefix; lexical binders keep their slots.
This starts after method selection, and does not infer impl premises. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses

open DictionaryParameters
open FieldInference (Layout shapes)
open Roles (Goal)
open BindingClauses (Demand Binders requirement additional)
open PartialEvaluation (Result)
open ProductPackets (Data Signature)

structure Use where
  demand : Demand
  member : Option Nat

inductive Client (Atom : Type) where
  | var (index : Nat)
  | head (id : Nat)
  | lit (value : Atom)
  | method (use : Use)
  | pair (left right : Client Atom)
  | app (fn arg : Client Atom)
  | letE (rhs body : Client Atom)
  | lam (input : Layout) (body : Client Atom)

/-- Source order defines slots, including distinct uses of an identical
requirement. Cache sharing is independent of positions in this list. -/
def references : Client Atom → List Use
  | .method u => [u]
  | .pair l r | .app l r | .letE l r => references l ++ references r
  | .lam _ t => references t
  | _ => []

variable {n : Nat} {Key Atom : Type}

def goal (δ : Decls n Key Atom) (vars : Binders) (u : Use) : Option Goal := do
  let g ← requirement δ vars u.demand
  match δ.bundle g.role, u.member with
  | none, none => some g
  | some b, some label => if label ∈ b.labels then some g else none
  | _, _ => none

theorem absent_member_rejected (δ : Decls n Key Atom) (vars : Binders)
    (demand : Demand) (g : Goal) (b : Bundle n Key) (label : Nat)
    (resolved : requirement δ vars demand = some g) (bundled : δ.bundle g.role = some b)
    (absent : label ∉ b.labels) :
    goal δ vars ⟨demand,some label⟩ = none := by
  simp [goal, resolved, bundled, absent]

def select (member : Option Nat) (slot : Nat) : FieldInference.Term n Key Atom :=
  match member with
  | none => .var slot
  | some name => .field (.var slot) name

def emitUsing (slot : Nat → Nat) (size first depth : Nat) : Client Atom → FieldInference.Term n Key Atom
  | .var i => .var (if i < depth then i else i + size)
  | .head h => .head h
  | .lit x => .lit x
  | .method u => select u.member (depth + slot first)
  | .pair l r =>
      .pair (emitUsing slot size first depth l) (emitUsing slot size (first + (references l).length) depth r)
  | .app l r =>
      .app (emitUsing slot size first depth l) (emitUsing slot size (first + (references l).length) depth r)
  | .letE l r =>
      .letE (emitUsing slot size first depth l) (emitUsing slot size (first + (references l).length) (depth + 1) r)
  | .lam layout body => .lam layout (emitUsing slot size first (depth + 1) body)

abbrev emit := emitUsing (n := n) (Key := Key) (Atom := Atom) id

inductive Step where
  | left | right | body

/-- A source path describes a syntactic occurrence, independently of
whether requirement generation and elaboration succeed. -/
def occurrence : Client Atom → List Step → Option (Nat × Nat × Use)
  | .method u, [] => some (0, 0, u)
  | .pair l _, .left :: p | .app l _, .left :: p | .letE l _, .left :: p =>
      occurrence l p
  | .pair l r, .right :: p | .app l r, .right :: p =>
      (occurrence r p).map (fun (i,d,u) => ((references l).length + i,d,u))
  | .letE l r, .right :: p =>
      (occurrence r p).map (fun (i,d,u) => ((references l).length + i,d+1,u))
  | .lam _ t, .body :: p => (occurrence t p).map (fun (i,d,u) => (i,d+1,u))
  | _, _ => none

def atPath : FieldInference.Term n Key Atom → List Step → Option (FieldInference.Term n Key Atom)
  | t, [] => some t
  | .pair l _, .left :: p | .app l _, .left :: p | .letE l _, .left :: p => atPath l p
  | .pair _ r, .right :: p | .app _ r, .right :: p | .letE _ r, .right :: p => atPath r p
  | .lam _ t, .body :: p => atPath t p
  | _, _ => none

private theorem leftIndex {l r : List Use} {i : Nat} {u : Use}
    (h : l[i]? = some u) : (l ++ r)[i]? = some u := by
  rw [List.getElem?_append_left]
  · exact h
  · exact (List.getElem?_eq_some_iff.mp h).choose

private theorem rightIndex {l r : List Use} {i : Nat} {u : Use}
    (h : r[i]? = some u) : (l ++ r)[l.length + i]? = some u := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h

theorem occurrence_reference {t : Client Atom} {path : List Step} {i d : Nat} {u : Use}
    (hit : occurrence t path = some (i,d,u)) : (references t)[i]? = some u := by
  induction t generalizing path i d u <;> cases path with
  | nil =>
      simp only [occurrence] at hit
      first | contradiction | (cases Option.some.inj hit; rfl)
  | cons step p =>
      cases step <;> simp only [occurrence] at hit
      all_goals try contradiction
      all_goals simp only [references]
      all_goals first
        | apply leftIndex; solve_by_elim
        | obtain ⟨⟨j,e,v⟩, h, eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          first | apply rightIndex; solve_by_elim | solve_by_elim

theorem occurrence_emitUsing (slot : Nat → Nat) {t : Client Atom} {path : List Step} {i d : Nat} {u : Use}
    (hit : occurrence t path = some (i,d,u)) (size first depth : Nat) :
    atPath (emitUsing (n := n) (Key := Key) slot size first depth t) path =
      some (select u.member (depth + d + slot (first + i))) := by
  induction t generalizing path i d u first depth <;> cases path with
  | nil =>
      simp only [occurrence] at hit
      first | contradiction | (cases Option.some.inj hit; simp [emitUsing, atPath])
  | cons step p =>
      cases step <;> simp only [occurrence] at hit
      all_goals try contradiction
      all_goals simp only [emitUsing, atPath]
      all_goals first
        | solve_by_elim
        | obtain ⟨⟨j,e,v⟩, h, eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          first
            | rename_i l r leftIH rightIH
              first
                | simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    (rightIH h (first + (references l).length) depth)
                | simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    (rightIH h (first + (references l).length) (depth + 1))
            | rename_i layout b ih
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (ih h first (depth + 1))


theorem occurrence_emit {t : Client Atom} {path : List Step} {i d : Nat} {u : Use}
    (hit : occurrence t path = some (i,d,u)) (size first depth : Nat) :
    atPath (emit (n := n) (Key := Key) size first depth t) path =
      some (select u.member (depth + d + first + i)) := by
  simpa [Nat.add_assoc] using
    (occurrence_emitUsing (n := n) (Key := Key) id hit size first depth)

theorem mappedAt {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = some ys) {i : Nat} {x : α} (hit : xs[i]? = some x) :
    ∃ y, f x = some y ∧ ys[i]? = some y := by
  induction xs generalizing ys i with
  | nil => cases hit
  | cons h t ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y, hy, next⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨tail, ht, last⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj last
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,hy,rfl⟩
    | succ i => exact ih ht hit

theorem mappedMem {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (mapped : xs.mapM f = some ys) (g : B) :
    g ∈ ys ↔ ∃ x ∈ xs, f x = some g := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj mapped; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    simp only [List.mem_cons, ih ht]
    constructor
    · rintro (rfl | ⟨source, hs, hv⟩)
      · exact ⟨x, Or.inl rfl, hy⟩
      · exact ⟨source, Or.inr hs, hv⟩
    · rintro ⟨source, rfl | hs, hv⟩
      · exact Or.inl (Option.some.inj (hy.symm.trans hv)).symm
      · exact Or.inr ⟨source, hs, hv⟩

def lower (δ : Decls n Key Atom) (vars : Binders) (written : List Demand)
    (t : Client Atom) : Option (Source n Key Atom) := do
  let implied ← (references t).mapM (goal δ vars)
  let explicit ← written.mapM (requirement δ vars)
  let all := implied ++ additional implied explicit
  return ⟨all, .finish (.last (emit all.length 0 0 t))⟩

theorem emitted_body {δ : Decls n Key Atom} {vars : Binders} {written : List Demand}
    {t : Client Atom} {src : Source n Key Atom} (lowered : lower δ vars written t = some src) :
    src.body = .finish (.last (emit src.requires.length 0 0 t)) := by
  unfold lower at lowered
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  rfl

theorem requirements_exact {δ : Decls n Key Atom} {vars : Binders} {written : List Demand}
    {t : Client Atom} {src : Source n Key Atom} (lowered : lower δ vars written t = some src)
    (g : Goal) :
    g ∈ src.requires ↔
      (∃ u ∈ references t, goal δ vars u = some g) ∨
      ∃ d ∈ written, requirement δ vars d = some g := by
  unfold lower at lowered
  obtain ⟨qs, collected, next⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨explicit, checked, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  exact (BindingClauses.union_exact qs explicit g).trans
    (or_congr (mappedMem collected g) (mappedMem checked g))

/-- The read found at an accepted source path uses exactly the slot of
the generated goal, even when additional explicit goals are present. -/
theorem lowered_site {δ : Decls n Key Atom} {vars : Binders} {written : List Demand}
    {t : Client Atom} {src : Source n Key Atom}
    (lowered : lower δ vars written t = some src)
    {path : List Step} {i d : Nat} {u : Use} (hit : occurrence t path = some (i,d,u)) :
    ∃ g, goal δ vars u = some g ∧ src.requires[i]? = some g ∧
      atPath (emit (n := n) (Key := Key) src.requires.length 0 0 t) path =
        some (select u.member (d + i)) := by
  unfold lower at lowered
  obtain ⟨qs, swept, next⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨writtenGoals, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨g, hg, pos⟩ := mappedAt swept (occurrence_reference hit)
  refine ⟨g, hg, ?_, ?_⟩
  · rw [List.getElem?_append_left]
    · exact pos
    · exact (List.getElem?_eq_some_iff.mp pos).choose
  · simpa only [Nat.zero_add, Nat.add_zero] using
      (occurrence_emit (n := n) (Key := Key) hit (qs ++ additional qs writtenGoals).length 0 0)

open FieldInference (Local localAt)
open OperationalTyping (Env)
open InfiniteOperationalCorrespondence (CoreComp)
open Inference (Base)

theorem supplied_at (δ : Decls n Key Atom) (cache : Cache δ) (θ : Roles.Subst)
    {Γ : List Layout} (env : Env (Result n Key Atom) (shapes Γ)) (qs : List Goal)
    (actual : Env (Result n Key Atom) (shapes (extend δ qs Γ)))
    (linked : supply δ cache θ env qs = some actual)
    {i : Nat} {q : Goal} (hit : qs[i]? = some q) :
    ∃ (slot : Local (extend δ qs Γ) i (layoutOf δ q.role))
      (value : Result n Key Atom (layoutOf δ q.role).shape),
      localAt (extend δ qs Γ) i = some ⟨_,slot⟩ ∧
      actual slot.index = value ∧ cache (q.subst θ) = some value := by
  induction qs generalizing i with
  | nil => cases hit
  | cons head rest ih =>
    rw [supply] at linked
    obtain ⟨v, found, more⟩ := Option.bind_eq_some_iff.mp linked
    obtain ⟨tail, supplied, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨.here, v, rfl, rfl, found⟩
    | succ i =>
      obtain ⟨position, value, read, stored, recovered⟩ := ih tail supplied hit
      refine ⟨.there position, value, ?_, stored, recovered⟩
      change localAt (layoutOf δ head.role :: extend δ rest Γ) (i + 1) =
        some ⟨_, .there position⟩
      rw [localAt, read]
      rfl

variable {Leaf α : Type} [DecidableEq Key]
variable (sig : Signature Key α) (keys : List Key) (tag : Leaf → Base)
  (δ : Decls n Key (Data Leaf)) (Γ : List Layout)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
  (vars : Binders) (written : List Demand) (client : Client (Data Leaf))

private theorem local_fixes {s : ProductPackets.Scope} {m : Nat}
    (fix : ∀ i < m, s.index i = i) :
    ∀ i < m + 1, s.local.index i = i := by
  intro i hi
  simp only [ProductPackets.Scope.local, ProductPackets.Scope.enter, Nat.add_zero]
  split
  · rfl
  · rw [fix (i - 1) (by omega)]
    omega

private theorem converted_term (slot : Nat → Nat) (t : Client (Data Leaf)) (s : ProductPackets.Scope)
    (size first depth : Nat) :
    ∃ lowered, ProductPackets.lower sig keys s (emitUsing (n := n) slot size first depth t) =
      some lowered := by
  induction t generalizing s first depth with
  | var | head | lit => exact ⟨_, rfl⟩
  | method u => cases h : u.member <;> simp [emitUsing, select, h, ProductPackets.lower]
  | pair l r hl hr | app l r hl hr =>
    obtain ⟨a, ha⟩ := hl s first depth
    obtain ⟨b, hb⟩ := hr s (first + (references l).length) depth
    simp [emitUsing, ProductPackets.lower, ha, hb]
  | letE l r hl hr =>
    obtain ⟨a, ha⟩ := hl s first depth
    obtain ⟨b, hb⟩ := hr s.local (first + (references l).length) (depth + 1)
    simp [emitUsing, ProductPackets.lower, ha, hb]
  | lam layout body ih =>
    obtain ⟨a, ha⟩ := ih s.local first (depth + 1)
    simp [emitUsing, ProductPackets.lower, ha]

/-- The adapter-lowering pass does not overwrite a dictionary read.
A binder extends the protected prefix by one, and only positions
outside that prefix can be moved by the adapter pass. -/
theorem converted_siteUsing (slot : Nat → Nat) (s : ProductPackets.Scope) (size first depth : Nat)
    {t : Client (Data Leaf)} {path : List Step} {i d : Nat} {u : Use}
    (hit : occurrence t path = some (i,d,u))
    (within : slot (first + i) < size)
    (fix : ∀ j < depth + size, s.index j = j) :
    ∃ term, ProductPackets.lower sig keys s (emitUsing (n := n) slot size first depth t) = some term ∧
      atPath term path = some (select u.member (depth + d + slot (first + i))) := by
  induction t generalizing s first depth path i d u <;> cases path with
  | nil =>
      simp only [occurrence] at hit
      all_goals first
        | contradiction
        | cases Option.some.inj hit
          rename_i used
          have shifted := fix (depth + slot first) (by simpa using within)
          cases h : used.member <;> simp [emitUsing, select, h, ProductPackets.lower, shifted, atPath]
  | cons step p =>
      cases step <;> simp only [occurrence] at hit
      all_goals try contradiction
      all_goals simp only [emitUsing, ProductPackets.lower]
      all_goals first
        | rename_i l r leftIH rightIH
          have ⟨a, ha, readA⟩ := leftIH s first depth hit within fix
          first
            | obtain ⟨b, hb⟩ := converted_term (n := n) sig keys slot r s size
                (first + (references l).length) depth
              simp [ha, hb, atPath, readA]
              done
            | obtain ⟨b, hb⟩ := converted_term (n := n) sig keys slot r s.local size
                (first + (references l).length) (depth + 1)
              simp [ha, hb, atPath, readA]
              done
        | obtain ⟨⟨j,e,v⟩, h, eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          first
            | rename_i l r leftIH rightIH
              obtain ⟨a, ha⟩ := converted_term (n := n) sig keys slot l s size first depth
              first
                | obtain ⟨b, hb, readB⟩ := rightIH s
                    (first + (references l).length) depth h (by simpa [Nat.add_assoc] using within) fix
                  simp [ha, hb, atPath, readB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  done
                | have f := local_fixes fix
                  obtain ⟨b, hb, readB⟩ := rightIH s.local (first + (references l).length)
                    (depth + 1) h (by simpa [Nat.add_assoc] using within) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using f)
                  simp [ha, hb, atPath, readB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  done
            | rename_i layout b ih
              have f := local_fixes fix
              obtain ⟨value, hv, read⟩ := ih s.local first (depth + 1) h within
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using f)
              simp [hv, atPath, read, Nat.add_comm, Nat.add_left_comm]

theorem converted_site (s : ProductPackets.Scope) (size first depth : Nat)
    {t : Client (Data Leaf)} {path : List Step} {i d : Nat} {u : Use}
    (hit : occurrence t path = some (i,d,u)) (within : first + i < size)
    (fix : ∀ j < depth + size, s.index j = j) :
    ∃ term, ProductPackets.lower sig keys s (emit (n := n) size first depth t) = some term ∧
      atPath term path = some (select u.member (depth + d + first + i)) := by
  simpa [Nat.add_assoc] using
    (converted_siteUsing (n := n) sig keys id s size first depth hit within fix)

/-- Method requests and their dictionary positions are not arguments. -/
def compile : Option (Artifact δ (ProductPackets.layouts sig keys Γ) α) :=
  match lower δ vars written client with
  | none => none
  | some src => ProductPackets.compile sig keys tag δ Γ ctx src

/-- At arbitrary observation depth, an accepted source occurrence
lowers to the corresponding dictionary read, including under binders.
For every fuel the client supply puts the selected dictionary in that
slot of the outer prefix. This is not an assertion that a delayed or
unreachable occurrence executes. -/
theorem sound (out : Artifact δ (ProductPackets.layouts sig keys Γ) α)
    (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key (Data Leaf)) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : compile sig keys tag δ Γ ctx vars written client = some out)
    (typed : Instance δ (scheme δ (ProductPackets.layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (ProductPackets.protocol tag sig) Γ ctx σ env) :
    ProductPackets.Safe sig keys tag δ Γ out σ c env depth ∧
    ∃ src, lower δ vars written client = some src ∧
      src.body = .finish (.last (emit src.requires.length 0 0 client)) ∧
      (∀ path i d u, occurrence client path = some (i,d,u) →
        ∃ q, goal δ vars u = some q ∧ src.requires[i]? = some q ∧
          (∃ code,
            ProductPackets.conversion sig keys src.requires.length 0
                (.last (emit (n := n) src.requires.length 0 0 client)) = some (.last code) ∧
            atPath code path = some (select u.member (d + i))) ∧
          Resolved δ σ (q.subst σ.nominal) ∧
          ∀ fuel,
            let cache := instantiate δ σ out.requires out.methods fuel
            ∃ args,
              supply δ cache σ.nominal
                (ProductPackets.install env (ProductPackets.slots sig keys)) out.requires = some args ∧
              ∃ (slot : Local (extend δ out.requires (ProductPackets.layouts sig keys Γ))
                  i (layoutOf δ q.role))
                (value : Result n Key (Data Leaf) (layoutOf δ q.role).shape),
                localAt (extend δ out.requires (ProductPackets.layouts sig keys Γ)) i =
                  some ⟨_,slot⟩ ∧ args slot.index = value ∧
                  cache (q.subst σ.nominal) = some value) := by
  cases lowered : lower δ vars written client with
  | none => simp [compile, lowered] at ok
  | some src =>
    have compiled : ProductPackets.compile sig keys tag δ Γ ctx src = some out := by
      simpa only [compile, lowered] using ok
    obtain ⟨safe, resolved, _⟩ :=
      ProductPackets.sound sig keys tag δ Γ ctx src out σ c env depth valid compiled typed inputs
    have same : out.requires = src.requires := by
      unfold ProductPackets.compile inferWith at compiled
      obtain ⟨catalog, _, next⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨body, _, eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      rfl
    refine ⟨safe, src, rfl, emitted_body lowered, ?_⟩
    intro path i d u occurrenceHere
    obtain ⟨q, interpreted, hit, _⟩ := lowered_site lowered occurrenceHere
    have mem : q ∈ src.requires := List.mem_of_getElem? hit
    have bounded := (List.getElem?_eq_some_iff.mp hit).choose
    have converts := converted_site (n := n) sig keys
      (ProductPackets.initial src.requires.length (ProductPackets.slots sig keys).length)
      src.requires.length 0 0 occurrenceHere (by simpa using bounded)
      (by intro j h; simp [ProductPackets.initial, show j < src.requires.length by omega])
    simp only [Nat.zero_add, Nat.add_zero] at converts
    obtain ⟨code, translated, reader⟩ := converts
    refine ⟨q, interpreted, hit, ⟨code, ?_, reader⟩, resolved _ (.root q mem), ?_⟩
    · simp [ProductPackets.conversion, ProductPackets.block, translated]
    intro fuel
    obtain ⟨args, linked, _⟩ :=
      ProductPackets.client_ports sig keys tag δ Γ ctx src out σ c env valid compiled typed inputs fuel
    exact ⟨args, linked, supplied_at δ _ _ _ _ args linked (same.symm ▸ hit)⟩

end Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses
