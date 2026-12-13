import Fresh.UnionSchedule

/-! Bound the propagation work by syntax, including rejected programs.
    An edge may be scanned once in each direction for each atom, plus
    a forward search per exported argument. This counts worklist pops. -/
namespace Fresh.Interval.UnionFlow

def Expr.nodes : Expr → Nat
  | .lit .. | .read _ => 1
  | .action _ x => 1 + x.volume
  | .bind _ a b | .binary _ _ a b => a.nodes + b.nodes + 1
  | .branch _ c a b => c.nodes + a.nodes + b.nodes + 1
  | .cover _ us a => a.nodes + 2 * us.length + 1
  | .ascribe _ ks a => a.nodes + ks.length + 1
  | .index _ r a => a.nodes + r.count + 1
  | .call _ _ a | .display _ a | .abort _ a => a.nodes + 1

def weight (g : Graph) := g.seeds.length + g.bans.length + 2 * g.edges.length

theorem weight_limit (i) (f : Base → Bool) (g) : weight (limit i f g) ≤ weight g + 5 := by
  have h : (atoms.filter fun a => !f a).length ≤ 5 := List.length_filter_le ..
  simp only [limit,weight,List.length_append,List.length_map]
  omega

theorem weight_seed (i a g) : weight (seed i a g) = weight g + 1 := by
  simp only [weight,seed,List.length_cons]; omega

theorem weight_edge (i j g) : weight (edge i j g) = weight g + 2 := by
  simp only [weight,edge,List.length_cons]; omega

theorem weight_invalid (g) : weight (invalid g) ≤ weight g + 6 := by
  rw [invalid,weight_seed,bottom]
  have h := weight_limit 0 (fun _ => false) g
  omega

theorem weight_call (t x y g) : weight (request t x y g) ≤ weight g + 12 := by
  cases t with
  | missing => exact Nat.le_trans (weight_invalid g) (by omega)
  | localFn => rw [request,weight_edge,weight_edge]; omega
  | imported q =>
    let b := if q.copy then edge x y g else g
    have bound : weight b ≤ weight g + 2 := by
      unfold b; split
      · rw [weight_edge]; exact Nat.le_refl _
      · omega
    have h := weight_limit x q.upper b
    have sz : (atoms.filter q.lower).length ≤ 5 := List.length_filter_le ..
    have eq : weight (request (.imported q) x y g) =
        (atoms.filter q.lower).length + weight (limit x q.upper b) := by
      simp [request,b,weight,limit,Nat.add_assoc]
    rw [eq]; omega

theorem weight_arms (t x us g) :
    weight (armRequests t x us g) ≤ weight g + 13 * us.length := by
  induction us with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    rw [armRequests,List.length_cons]
    refine Nat.le_trans (weight_call ..) ?_
    split
    · rw [weight_seed]; omega
    · omega

theorem weight_slots (ns x js g) :
    weight (slotEdges ns x js g) ≤ weight g + 6 * js.length := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [slotEdges,List.length_cons]
    split
    · rw [weight_edge]; omega
    · exact Nat.le_trans (weight_invalid _) (by omega)

theorem weight_expr (t ns e g) :
    weight (generate t ns e g) ≤ weight g + 12 * e.nodes := by
  induction e generalizing ns g with
  | lit => rw [generate,Expr.nodes,weight_seed]; omega
  | action i x =>
    rw [generate,Expr.nodes,addAction]
    cases x.infer with
    | none => exact Nat.le_trans (weight_invalid _) (by omega)
    | some u =>
      have bound : (atoms.filter u).length ≤ 5 := List.length_filter_le ..
      simp only [weight,List.length_append,List.length_map]
      omega
  | read i =>
    rw [generate,Expr.nodes]; split
    · omega
    · exact Nat.le_trans (weight_invalid _) (by omega)
  | bind i a b ia ib =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ia ..) ?_
    rw [weight_edge]
    have := ib (i::ns) g
    omega
  | call x f a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    have := weight_call (t f) a.slot x g
    omega
  | binary x op a b ia ib =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ia ..) ?_
    have h := ib ns (numeric a.slot op.input (numeric b.slot op.input (seed x op.output g)))
    have upper (i k m) : weight (numeric i k m) ≤ weight m + 5 := weight_limit ..
    have := upper a.slot op.input (numeric b.slot op.input (seed x op.output g))
    have := upper b.slot op.input (seed x op.output g)
    have := weight_seed x op.output g
    omega
  | branch x c a b ic ia ib =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ic ..) ?_
    let u := edge a.slot x (edge b.slot x g)
    have h : weight u = weight g + 4 := by unfold u; rw [weight_edge,weight_edge]
    change weight (need c.slot .bool (generate t ns a (generate t ns b u))) + _ ≤ _
    have := ib ns u
    have := ia ns (generate t ns b u)
    have upper : weight (need c.slot .bool (generate t ns a (generate t ns b u))) ≤
        weight (generate t ns a (generate t ns b u)) + 5 := weight_limit ..
    omega
  | cover x us a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    rw [weight_edge]
    have := weight_arms t x us g
    omega
  | index x r a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    have upper : weight (need a.slot .int (slotEdges ns x r.slots g)) ≤
        weight (slotEdges ns x r.slots g) + 5 := weight_limit ..
    have h := weight_slots ns x r.slots g
    have sz : r.slots.length = r.count := by simp [ListSpan.slots]
    omega
  | ascribe x ks a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    unfold annotate
    refine Nat.le_trans (Nat.add_le_add_right (weight_limit ..) _) ?_
    simp only [weight,List.length_append,List.length_map]
    omega
  | display x a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    rw [weight_seed]; omega
  | abort x a ih =>
    rw [generate,Expr.nodes]
    refine Nat.le_trans (ih ..) ?_
    have upper : weight (need a.slot .str (bottom x g)) ≤ weight (bottom x g) + 5 :=
      weight_limit ..
    have lower : weight (bottom x g) ≤ weight g + 5 := weight_limit ..
    omega

def volume (d : Defs) (is : List Nat) := (is.map fun i => (d i).body.nodes).sum

theorem weight_group (d t is) : weight (collect d t is) ≤ 12 * volume d is := by
  induction is with
  | nil => simp [collect,volume,weight]
  | cons i is ih =>
    rw [collect]
    refine Nat.le_trans (weight_expr ..) ?_
    simp only [volume,List.map_cons,List.sum_cons] at ih ⊢
    omega

def allowance (d : Defs) (is : List Nat) :=
  60 * volume d is + is.length * (1 + 6 * volume d is)

theorem per_group (d is prev) :
    (batch atoms (system d is prev) (is.map fun i => (d i).param)).pops ≤ allowance d is := by
  refine Nat.le_trans (cost ..) ?_
  rw [List.length_map]
  have h : weight (system d is prev) ≤ 12 * volume d is := weight_group ..
  unfold weight at h
  unfold allowance
  apply Nat.add_le_add
  · rw [show atoms.length = 5 from rfl]; omega
  · exact Nat.mul_le_mul_left _ (by omega)

/-- The unsuccessful group is charged too. No later group is visited. -/
def measure (d : Defs) (prev : Bank) : Groups → Option Bank × Nat
  | [] => (some prev,0)
  | is :: rest =>
    match checkGroup d prev is with
    | (none,n) => (none,n)
    | (some b,n) =>
      let later := measure d b rest
      (later.1,n + later.2)

def budget (d : Defs) (gs : Groups) := (gs.map (allowance d)).sum

theorem measured (d prev gs) :
    (measure d prev gs).1 = infer d prev gs ∧ (measure d prev gs).2 ≤ budget d gs := by
  induction gs generalizing prev with
  | nil => simp [infer,measure,budget]
  | cons is rest ih =>
    have bound : (checkGroup d prev is).2 ≤ allowance d is := per_group ..
    rw [measure,infer,inferGroup]
    rw [show budget d (is::rest) = allowance d is + budget d rest from List.sum_cons]
    cases h : checkGroup d prev is with
    | mk result n =>
      rw [h] at bound
      cases result with
      | none => exact ⟨rfl,Nat.le_trans bound (Nat.le_add_right ..)⟩
      | some b => exact ⟨(ih b).1,Nat.add_le_add bound (ih b).2⟩

end Fresh.Interval.UnionFlow
