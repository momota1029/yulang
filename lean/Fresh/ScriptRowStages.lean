import Fresh.ScriptRowComposition

/-! §7.3. Project a computation at one result arrow of its consumer.
    No route and a route with no subtraction have different meanings.
    Each later arrow has its own projection, even for the same input. -/
namespace Fresh.Effect.ScriptRows.Composition
namespace Stage
variable {n : Nat}

abbrev Routes := List (List Key)

def common : Routes → Option (List Key)
  | [] => none
  | ks :: more => some (ks.filter fun k => more.all fun other => decide (k ∈ other))

def project (p : Permission) (rs : Routes) :=
  (common rs).map fun ks => ks.filter p.allows

def Pass (x : Mark n) (ks : List Key) := ∀ k ∈ ks, x ≠ raw k

def accepts (s : Option (List Key)) (x : Mark n) : Prop :=
  match s with
  | some ks => Pass x ks
  | none => False

theorem pass_iff (x : Mark n) (ks : List Key) :
    Pass x ks ↔ x = raw x.key → x.key ∉ ks := by
  constructor
  · exact fun h eq m => h _ m eq
  · rintro h k m rfl
    exact h rfl m

private theorem missing {k : Key} {rs : Routes} (miss : ¬∀ ks ∈ rs, k ∈ ks) :
    ∃ ks ∈ rs, k ∉ ks := by
  induction rs with
  | nil => exact False.elim (miss (by simp))
  | cons h t ih =>
    by_cases m : k ∈ h
    · have no : ¬∀ ks ∈ t, k ∈ ks := by
        intro all
        apply miss
        intro ks mem
        exact (List.mem_cons.mp mem).elim (fun e => e.symm ▸ m) (all ks)
      obtain ⟨ks,inT,absent⟩ := ih no
      exact ⟨ks,.tail _ inT,absent⟩
    · exact ⟨h,.head _,m⟩

theorem project_exact (p : Permission) (rs : Routes) (x : Mark n) :
    accepts (project p rs) x ↔ ∃ ks ∈ rs, Pass (admit p x) ks := by
  cases rs with
  | nil => simp [accepts,project,common]
  | cons head tail =>
    simp only [accepts,project,common,Option.map_some,
      pass_iff,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
    change ((_ → _) ↔ ∃ ks ∈ head :: tail, admit p x = raw x.key → x.key ∉ ks)
    rw [show (admit p x = raw x.key) = (x = raw x.key ∧ p.allows x.key = true) from
      propext (admit_raw ..)]
    constructor
    · intro h
      by_cases active : x = raw x.key ∧ p.allows x.key = true
      · by_cases mem : x.key ∈ head
        · have miss : ¬∀ ks ∈ tail, x.key ∈ ks :=
            fun all => h active.1 ⟨⟨mem,all⟩,active.2⟩
          obtain ⟨ks,m,no⟩ := missing miss
          exact ⟨ks,.tail _ m,fun _ => no⟩
        · exact ⟨head,.head _,fun _ => mem⟩
      · exact ⟨head,.head _,fun a => False.elim (active a)⟩
    · rintro ⟨ks,m,h⟩ rawX ⟨⟨first,all⟩,allowed⟩
      exact h ⟨rawX,allowed⟩ ((List.mem_cons.mp m).elim (fun e => e.symm ▸ first) (all ks))

def instantiate (p : Permission) (rs : Routes) (e d : Row n) : Row n :=
  fun x => d x ∨ (e x ∧ accepts (project p rs) x)

theorem certified (p : Permission) (rs : Routes) (s : Option (List Key))
    (ok : project p rs = s) (e d : Row n) (x : Mark n) :
    (d x ∨ (e x ∧ accepts s x)) ↔
      d x ∨ (e x ∧ ∃ ks ∈ rs, Pass (admit p x) ks) := by
  rw [← ok,project_exact]

theorem release_exact (p : Permission) (rs : Routes) (e d : Row n) :
    instantiate p rs e d =
      result (consume p e d fun y => ∃ ks ∈ rs, Pass y ks) := by
  funext x
  apply propext
  rw [instantiate,exact,project_exact]

theorem absent (p : Permission) (e d : Row n) : instantiate p [] e d = d := by
  funext x
  simp [instantiate,project_exact]

theorem unchanged (p : Permission) (rs : Routes) (d : Row n) :
    instantiate p rs (fun _ => False) d = d := by
  funext x
  simp [instantiate]

theorem forwards (p : Permission) (e d : Row n) :
    instantiate p [[]] e d = join d e := by
  funext x
  simp [instantiate,project_exact,Pass,join]

theorem order {a b : Routes} (same : ∀ ks, ks ∈ a ↔ ks ∈ b)
    (p : Permission) (e d : Row n) : instantiate p a e d = instantiate p b e d := by
  funext x
  simp only [instantiate,project_exact,same]

/-- The rows used to construct the table can come from any finite
    filtered graph, with cycles, bypasses and shallow resumptions. -/
def routes (g : Filtered) (origins : List Nat) (dst : Nat) : Routes :=
  (origins.filter fun src => decide (dst ∈ g.routes (.formal 0) src)).map fun src =>
    g.removed .glob src dst

theorem graph_exact (g : Filtered) (origins : List Nat) (dst : Nat)
    (p : Permission) (e d : Row n) (x : Mark n) :
    instantiate p (routes g origins dst) e d x ↔
      d x ∨ (e x ∧ ∃ src ∈ origins,
        dst ∈ g.routes (Filtered.probe (admit p x)) src) := by
  rw [instantiate,project_exact]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  simp only [routes,List.mem_map,List.mem_filter,decide_eq_true_eq]
  have lift : Filtered.probe (admit .glob (admit p x)) = Filtered.probe (admit p x) := by
    unfold Filtered.probe
    simp only [admit_raw,Permission.allows,and_true]
    rfl
  constructor
  · rintro ⟨_,⟨i,⟨m,reach⟩,rfl⟩,ok⟩
    refine ⟨i,m,?_⟩
    rw [← lift,g.route_exact]
    exact ⟨reach,ok⟩
  · rintro ⟨i,m,reach⟩
    rw [← lift,g.route_exact] at reach
    exact ⟨_,⟨i,⟨m,reach.1⟩,rfl⟩,reach.2⟩

end Stage
end Fresh.Effect.ScriptRows.Composition
