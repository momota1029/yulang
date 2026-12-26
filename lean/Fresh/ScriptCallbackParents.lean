import Fresh.ScriptRowPermissions

/-! §5.5, §7.3. The latent row of an ordinary callback exposes a parent
    without promising which operations it can request. Expand that input
    before applying the existing per-operation graph. Its projection to
    parents and signed weights agrees with removing only whole families. -/
namespace Fresh.Effect.ScriptRows.Callback
variable {n : Nat}

/-- The declaration list contains every operation of each parent in
    scope, including operations never mentioned in the handler. -/
def present (declared : List Key) (r : Row n) (p : Nat) (w : Fin n → Int) :=
  ∃ k ∈ declared, k.parent = p ∧ r ⟨k,w⟩

def expand (declared : List Key) (r : Row n) : Row n :=
  fun x => x.key ∈ declared ∧ present declared r x.key.parent x.weight

def restrict (declared removed : List Key) : List Key :=
  removed.filter fun k => decide (k ∈ declared) &&
    declared.all fun j => decide (j.parent = k.parent → j ∈ removed)

theorem member (declared removed : List Key) (k : Key) :
    k ∈ restrict declared removed ↔
      k ∈ declared ∧ ∀ j ∈ declared, j.parent = k.parent → j ∈ removed := by
  simp only [restrict,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨And.right,fun h => ⟨h.2 k h.1 rfl,h⟩⟩

def passes (removed : List Key) (x : Mark n) := ∀ k ∈ removed, x ≠ raw k

theorem signed (removed : List Key) (x : Mark n) (nz : ¬ ∀ i, x.weight i = 0) :
    passes removed x :=
  fun _ _ eq => nz (fun i => congrArg (fun y : Mark n => y.weight i) eq)

/-- A raw key survives the whole-family cut exactly when at least one
    declared operation of that parent escapes the individual cuts. -/
theorem raw_residual (declared removed : List Key) (k : Key) (mem : k ∈ declared) :
    passes (restrict declared removed) (raw k : Mark n) ↔
      ∃ j ∈ declared, j.parent = k.parent ∧ j ∉ removed := by
  constructor
  · intro ok
    by_cases found : ∃ j ∈ declared, j.parent = k.parent ∧ j ∉ removed
    · exact found
    · apply False.elim
      apply ok k _ rfl
      refine (member ..).mpr ⟨mem,?_⟩
      intro j m same
      by_cases hit : j ∈ removed
      · exact hit
      · exact False.elim (found ⟨j,m,same,hit⟩)
  · rintro ⟨j,m,same,missing⟩ u hit eq
    have id : k = u := congrArg Mark.key eq
    subst u
    exact missing (((member ..).mp hit).2 j m same)

def remaining (removed : List Key) (r : Row n) : Row n :=
  fun x => r x ∧ passes removed x

/-- For an arbitrary signed input row and any set of exclusions, each
    original parent and weight is retained by precisely the same rule
    in the expanded and the whole-family views. -/
theorem projected (declared removed : List Key) (r : Row n) (p : Nat) (w : Fin n → Int) :
    present declared (remaining removed (expand declared r)) p w ↔
      present declared (remaining (restrict declared removed) r) p w := by
  constructor
  · rintro ⟨j,m,rfl,⟨_,k,mem,same,h⟩,pass⟩
    refine ⟨k,mem,same,h,?_⟩
    by_cases zero : ∀ i, w i = 0
    · have eq : w = fun _ => 0 := funext zero
      subst w
      exact (raw_residual declared removed k mem).mpr ⟨j,m,same.symm,fun hit => pass j hit rfl⟩
    · exact signed _ _ zero
  · rintro ⟨k,mem,rfl,h,pass⟩
    by_cases zero : ∀ i, w i = 0
    · have eq : w = fun _ => 0 := funext zero
      subst w
      obtain ⟨j,m,same,miss⟩ := (raw_residual declared removed k mem).mp pass
      refine ⟨j,m,same,⟨m,k,mem,same.symm,h⟩,?_⟩
      intro u hit eq
      have id : j = u := congrArg Mark.key eq
      exact miss (id ▸ hit)
    · exact ⟨k,mem,rfl,⟨mem,k,mem,rfl,h⟩,signed _ _ zero⟩

/-- Callback slots are given by the resolved signature. A computation
    argument, a local emission and a captured row retain their inputs. -/
def callback (slots : List Nat) : Atom → Bool
  | .formal i => decide (i ∈ slots)
  | _ => false

def inputs (declared : List Key) (slots : List Nat) (ρ : Atom → Row n) (a : Atom) : Row n :=
  if callback slots a then expand declared (ρ a) else ρ a

/-- Apply the projection to every live source in the solved graph.
    The graph determines the exclusions after permissions and bypasses. -/
theorem graph_projected (g : Filtered) (declared : List Key) (slots : List Nat)
    (allow : Atom → Permission) (ρ : Atom → Row n) (i p : Nat) (w : Fin n → Int) :
    present declared (fun x => ∀ r, g.Admissible allow (inputs declared slots ρ) r →
      ∃ y, r i y ∧ release y = x) p w ↔
    ∃ s ∈ g.summary allow i, present declared
      (remaining (if callback slots s.1 then restrict declared s.2 else s.2) (ρ s.1)) p w := by
  have same (a : Atom) (removed : List Key) :
      present declared (remaining removed (inputs declared slots ρ a)) p w ↔
      present declared (remaining (if callback slots a then restrict declared removed else removed)
        (ρ a)) p w := by
    unfold inputs
    split
    · exact projected ..
    · exact Iff.rfl
  constructor
  · rintro ⟨k,m,parent,h⟩
    obtain ⟨s,mem,row,keep⟩ := (g.summary_exact allow (inputs declared slots ρ) i _).mpr h
    exact ⟨s,mem,(same ..).mp ⟨k,m,parent,row,keep⟩⟩
  · rintro ⟨s,mem,h⟩
    obtain ⟨k,m,parent,row,keep⟩ := (same s.1 s.2).mpr h
    exact ⟨k,m,parent,(g.summary_exact ..).mp ⟨s,mem,row,keep⟩⟩

/-- Every released occurrence forced by the original graph is also forced
    by the graph supplied with the callback upper bounds. -/
theorem upper (g : Filtered) (declared : List Key) (slots : List Nat)
    (allow : Atom → Permission) (ρ : Atom → Row n)
    (known : ∀ a, callback slots a → ∀ x, ρ a x → x.key ∈ declared)
    (i : Nat) (x : Mark n)
    (forced : ∀ r, g.Admissible allow ρ r → ∃ y, r i y ∧ release y = x) :
    ∀ r, g.Admissible allow (inputs declared slots ρ) r → ∃ y, r i y ∧ release y = x := by
  obtain ⟨s,m,h,keep⟩ := (g.summary_exact allow ρ i x).mpr forced
  apply (g.summary_exact ..).mp
  refine ⟨s,m,?_,keep⟩
  unfold inputs
  split
  · rename_i cb
    have mem := known s.1 cb x h
    exact ⟨mem,x.key,mem,rfl,h⟩
  · exact h

namespace Examples
def get : Key := ⟨0,0⟩
def peek : Key := ⟨0,1⟩
def box := [get,peek]

/-- Both slots request get. Only slot 0 is a function parameter. -/
def read := inputs box [0] (fun _ (x : Mark 0) => x = raw get)

theorem siblings :
    present box (remaining [get] (read (.formal 0))) 0 (fun _ => 0) ∧
    present box (remaining [peek] (read (.formal 0))) 0 (fun _ => 0) ∧
    ¬ present box (remaining box (read (.formal 0))) 0 (fun _ => 0) ∧
    ¬ present box (remaining [get] (read (.formal 1))) 0 (fun _ => 0) := by
  have zero (k : Key) : (root : Zone 0) k = fun _ => 0 := rfl
  simp [read,inputs,callback,remaining,passes,expand,present,box,get,peek,raw,origin,zero]

/-- The sibling introduced in the upper bound retains any positive
    or negative outer weight, even when both arms are total. -/
theorem outer_weight (w : Int) (nz : w ≠ 0) :
    remaining box (expand box (fun x : Mark 1 => x = ⟨get,fun _ => w⟩))
      ⟨peek,fun _ => w⟩ := by
  exact ⟨⟨.tail _ (.head _),get,.head _,rfl,rfl⟩,signed _ _ (fun zero => nz (zero 0))⟩

end Examples
end Fresh.Effect.ScriptRows.Callback
