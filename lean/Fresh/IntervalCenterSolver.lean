import Fresh.IntervalCenter
import Fresh.IntervalMemoTable

/-!
An interval constrains the actual argument named by its center. Any
endpoint can mention other centers at arbitrary depth. Sharing two
centers introduces an equation; comparing two actual types uses Le.
-/
namespace Fresh.Interval.Center
open Named (Term Problem eval)

inductive Clause where
  | le (a b : Term)
  | same (i j : Nat)
  | within (i : Nat) (lo hi : List Term)
  deriving Repr

abbrev System := List Clause

def Holds (d : Declarations) (ρ : Named.Env) (i : Nat) (lo hi : List Term) :=
  (∀ a ∈ lo, Le d (eval ρ a) (ρ i)) ∧ (∀ b ∈ hi, Le d (ρ i) (eval ρ b))

def Meaning (d : Declarations) (ρ : Named.Env) : Clause → Prop
  | .le a b => Le d (eval ρ a) (eval ρ b)
  | .same i j => ρ i = ρ j
  | .within i lo hi => Holds d ρ i lo hi

def Satisfies (d : Declarations) (cs : System) (ρ : Named.Env) := ∀ c ∈ cs, Meaning d ρ c

theorem merge_exact (d ρ i lo hi lo' hi') :
    Holds d ρ i (lo ++ lo') (hi ++ hi') ↔ Holds d ρ i lo hi ∧ Holds d ρ i lo' hi' := by
  simp only [Holds,List.forall_mem_append]
  exact ⟨fun ⟨⟨a,b⟩,c,e⟩ => ⟨⟨a,c⟩,b,e⟩,fun ⟨⟨a,c⟩,b,e⟩ => ⟨⟨a,b⟩,c,e⟩⟩

/-- Retain the equation: later constraints can still use either name. -/
theorem share_exact (d ρ i j lo hi lo' hi' tail) :
    Satisfies d (.same i j :: .within i lo hi :: .within j lo' hi' :: tail) ρ ↔
    Satisfies d (.same i j :: .within i (lo ++ lo') (hi ++ hi') :: tail) ρ := by
  simp only [Satisfies,List.forall_mem_cons,Meaning,merge_exact]
  apply and_congr_right
  intro eq
  simp only [Holds,eq,and_assoc]

private theorem chain_eq (ρ : Named.Env) (path : List String) (i j : Nat) :
    eval ρ (path.foldr Named.Tree.app (.var i)) = eval ρ (path.foldr Named.Tree.app (.var j)) ↔
      ρ i = ρ j := by
  induction path <;> simp_all [eval]

/-- An invariant comparison can expose shared centers under any
    common sequence of constructors, regardless of their variance. -/
theorem invariant_merge {d : Declarations} {k} (inv : d k = .invariant)
    (ρ : Named.Env) (path : List String) (i j lo hi lo' hi' tail) :
    Satisfies d (.le (.app k (path.foldr Named.Tree.app (.var i)))
        (.app k (path.foldr Named.Tree.app (.var j))) ::
      .within i lo hi :: .within j lo' hi' :: tail) ρ ↔
    Satisfies d (.same i j :: .within i (lo ++ lo') (hi ++ hi') :: tail) ρ := by
  rw [← share_exact]
  simp only [Satisfies,List.forall_mem_cons,Meaning,eval,Le,inv,true_and,chain_eq]

theorem cross {d ρ i lo hi} (h : Holds d ρ i lo hi) {a b} (l : a ∈ lo) (u : b ∈ hi) :
    Le d (eval ρ a) (eval ρ b) := trans (h.1 _ l) (h.2 _ u)

theorem point (d ρ i a) : Holds d ρ i [a] [a] ↔ ρ i = eval ρ a := by
  simp only [Holds,List.forall_mem_singleton]
  exact ⟨fun ⟨l,u⟩ => antisymm u l,fun e => by rw [e]; exact ⟨refl _ _,refl _ _⟩⟩

def expand : Clause → Problem
  | .le a b => [(a,b)]
  | .same i j => [(.var i,.var j),(.var j,.var i)]
  | .within i lo hi =>
    lo.map (fun a => (a,.var i)) ++ hi.map (fun b => (.var i,b))

def compile (d : Declarations) (cs : System) := Named.compile (direction d) (cs.flatMap expand)

theorem expand_exact (d ρ c) :
    (∀ e ∈ expand c, Le d (eval ρ e.1) (eval ρ e.2)) ↔ Meaning d ρ c := by
  cases c with
  | same i j =>
    simp [expand,Meaning,eval]
    exact ⟨fun ⟨l,r⟩ => antisymm l r,fun h => by rw [h]; exact ⟨refl _ _,refl _ _⟩⟩
  | le => simp [expand,Meaning]
  | within => simp only [expand,List.forall_mem_append,List.forall_mem_map,Meaning,Holds,eval]

private theorem system_exact (d ρ cs) :
    (∀ e ∈ cs.flatMap expand, Le d (eval ρ e.1) (eval ρ e.2)) ↔ Satisfies d cs ρ := by
  constructor
  · intro sat c m
    exact (expand_exact _ _ _).mp (fun e h => sat e (List.mem_flatMap.mpr ⟨c,m,h⟩))
  · intro sat e m
    obtain ⟨c,h,mem⟩ := List.mem_flatMap.mp m
    exact (expand_exact _ _ _).mpr (sat c h) e mem

def Admits (d : Declarations) (out : Constraints) (ρ : Named.Env) :=
  Rigid.Sat (fixed d) out (encode d ∘ ρ)

theorem compile_exact (d cs ρ) : Admits d (compile d cs) ρ ↔ Satisfies d cs ρ := by
  rw [← system_exact]
  constructor
  · rintro sat ⟨a,b⟩ mem
    have le := sat _ _ (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)
    exact (encode_exact d _ _).mp (by simpa only [encode,Named.read_encode] using le)
  · intro sat x y mem
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp mem
    cases eq
    simpa only [encode,Named.read_encode] using encode_mono d (sat (a,b) m)

variable {d : Declarations} {cs extra : System} {ρ : Named.Env} {out : Constraints}

theorem decode_sound {σ} (sat : Rigid.Sat (fixed d) (compile d cs) σ) :
    Satisfies d cs (decode d ∘ σ) := by
  rw [← system_exact]
  rintro ⟨a,b⟩ mem
  have le := sat _ _ (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)
  simpa only [decode,Named.decode_read] using decode_mono d le

def solve (d : Declarations) (cs : System) : Option Named.Env :=
  (Rigid.Memo.solve (fixed d) (compile d cs)).map fun σ => decode d ∘ σ

def infer (d : Declarations) (cs : System) := Rigid.Memo.infer (fixed d) (compile d cs)

theorem solve_reference (d cs) :
    solve d cs = (Rigid.solve (fixed d) (compile d cs)).map (fun σ => decode d ∘ σ) := by
  rw [solve,Rigid.Memo.solve_eq]

theorem solve_sound (ok : solve d cs = some ρ) : Satisfies d cs ρ := by
  rw [solve_reference] at ok
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact decode_sound (Rigid.solve_sound h)

theorem solve_exact (d cs) :
    (∃ ρ, solve d cs = some ρ) ↔ ∃ ρ, Satisfies d cs ρ := by
  constructor
  · rintro ⟨ρ,ok⟩; exact ⟨ρ,solve_sound ok⟩
  · rintro ⟨ρ,sat⟩
    rw [solve_reference]
    have run := Rigid.solve_complete ((compile_exact _ _ _).mpr sat)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,run,rfl⟩⟩

theorem rejection (d cs) : solve d cs = none ↔ ¬ ∃ ρ, Satisfies d cs ρ := by
  rw [← solve_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

theorem infer_exact (d cs) :
    (∃ out, infer d cs = some out) ↔ ∃ ρ, Satisfies d cs ρ := by
  unfold infer
  rw [Rigid.Memo.infer_exact]
  exact ⟨fun ⟨_,h⟩ => ⟨_,decode_sound h⟩,fun ⟨_,h⟩ => ⟨_,(compile_exact _ _ _).mpr h⟩⟩

theorem table_exact (ok : infer d cs = some out) (ρ) :
    Admits d out ρ ↔ Satisfies d cs ρ :=
  (Rigid.Memo.table_exact ok _).trans (compile_exact _ _ _)

theorem principal (d cs ρ) :
    (∃ out, infer d cs = some out ∧ Admits d out ρ) ↔ Satisfies d cs ρ := by
  constructor
  · rintro ⟨_,ok,adm⟩; exact (table_exact ok _).mp adm
  · intro sat
    obtain ⟨out,ok⟩ := (infer_exact d cs).mpr ⟨ρ,sat⟩
    exact ⟨out,ok,(table_exact ok _).mpr sat⟩

theorem intervals_exact (d cs ρ) :
    (∃ out, infer d cs = some out ∧ Rigid.Within (fixed d) out (encode d ∘ ρ)) ↔
    Satisfies d cs ρ := by
  constructor
  · rintro ⟨_,ok,h⟩
    exact (compile_exact _ _ _).mp ((Rigid.Memo.within_exact ok _).mp h)
  · intro sat
    obtain ⟨out,ok⟩ := (infer_exact d cs).mpr ⟨ρ,sat⟩
    exact ⟨out,ok,(Rigid.Memo.within_exact ok _).mpr ((compile_exact _ _ _).mpr sat)⟩

def extend (d : Declarations) (out : Constraints) (extra : System) : Option Named.Env :=
  (Rigid.Memo.solve (fixed d) (out ++ compile d extra)).map fun σ => decode d ∘ σ

theorem extend_reference (d out extra) :
    extend d out extra =
      (Rigid.solve (fixed d) (out ++ compile d extra)).map (fun σ => decode d ∘ σ) := by
  rw [extend,Rigid.Memo.solve_eq]

theorem add_exact (ok : infer d cs = some out) (extra σ) :
    Rigid.Sat (fixed d) (out ++ compile d extra) σ ↔
      Rigid.Sat (fixed d) (compile d (cs ++ extra)) σ := by
  rw [Rigid.Memo.add_exact ok]
  simp only [compile,Named.compile,List.flatMap_append,List.map_append]

theorem extend_sound (ok : infer d cs = some out) (run : extend d out extra = some ρ) :
    Satisfies d (cs ++ extra) ρ := by
  rw [extend_reference] at run
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp run
  exact decode_sound ((add_exact ok _ _).mp (Rigid.solve_sound h))

theorem extend_exact (ok : infer d cs = some out) (extra) :
    (∃ ρ, extend d out extra = some ρ) ↔ ∃ ρ, Satisfies d (cs ++ extra) ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,extend_sound ok h⟩
  · rintro ⟨ρ,sat⟩
    rw [extend_reference]
    have sub := (add_exact ok _ _).mpr ((compile_exact _ _ _).mpr sat)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,Rigid.solve_complete sub,rfl⟩⟩

end Fresh.Interval.Center
