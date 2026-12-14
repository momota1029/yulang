import Fresh.ScriptSelected

/-! A common row must cover either result of the selector. If the arms
    handle disjoint operations, every argument event can be forwarded by
    at least one branch. Local sends additionally require a reachable arm. -/
namespace Fresh.Effect.ScriptRows.Selected
open CollectorCheck StateRows ScriptHandlerState

variable {n : Nat} {q : Row n}

private theorem parts (t : Trace n Nat) (f : Nat → Trace n Nat) (ok : safe q (t.bind f)) :
    safe q t ∧ ∃ x, safe q (f x) := by
  induction t with
  | ret x => exact ⟨True.intro,x,ok⟩
  | ask o x k ih => exact ⟨⟨ok.1,fun a => (ih a (ok.2 a)).1⟩,(ih 0 (ok.2 0)).2⟩

private theorem emitted (s : Nat) (k : Nat → Trace n Nat)
    (again : Nat → Args 1 Nat → Trace n Nat) (e : StateRows.Source.Expr)
    (ok : safe q (e.eval s k again)) (op : Key) (mem : op ∈ sends e) : q (raw op) := by
  induction e with
  | send p =>
    obtain rfl := List.mem_singleton.mp mem
    exact ok.1
  | add a b ia ib =>
    rw [StateRows.Source.Expr.eval] at ok
    obtain ⟨left,x,right⟩ := parts _ _ ok
    exact (List.mem_append.mp mem).elim (ia left) (ib (parts _ _ right).1)
  | _ => contradiction

private theorem local_send (d : Decl) (p : Pair)
    (allowed : (Permission.only d.allowed).allows (key p) = true)
    (hit : (d.lookup (key p)).isSome = true)
    (h : safe q (d.interpret (.ask (raw (key p)) 0 .ret)))
    (op : Key) (mem : op ∈ sends (d.body (key p))) : q (raw op) := by
  have inward (t : Trace (n+1) Nat) (ht : safe q (Collect.moveMarks release t)) :
      safe (fun o => q (release o)) t := by
    induction t with
    | ret => exact True.intro
    | ask _ _ _ ih => exact ⟨ht.1,fun a => ih a (ht.2 a)⟩
  rw [Decl.interpret,Collect.moveMarks,
    (admit_raw ..).mpr ⟨rfl,allowed⟩,run] at h
  have found : (d.handler (n+1)).accepts (raw (key p)) 0 (fun _ => 0) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,hit⟩
  rw [ite_eq_left found] at h
  exact emitted _ _ _ (d.body (key p)) (inward _ h) op mem

namespace Choice
variable (c : Choice)

def disjoint := c.yes.arms.all fun a => (c.no.lookup (key a.1)).isNone

def Covers (input pre output : Row n) :=
  ∀ (test : Trace n Bool), safe pre test → ∀ arg, safe input arg →
    safe output (test.bind fun v => (c.select v).interpret arg)

private theorem miss (apart : c.disjoint = true) (k : Key) :
    ∃ v, ((c.select v).lookup k).isNone = true := by
  cases h : c.yes.lookup k with
  | none => exact ⟨true,by simp [select,h]⟩
  | some a =>
    unfold Decl.lookup at h
    have found := List.find?_some h
    have eq : key a.1 = k := of_decide_eq_true found
    have no := List.all_eq_true.mp apart a (List.mem_of_find?_eq_some h)
    rw [eq] at no
    exact ⟨false,no⟩

theorem necessary (apart : c.disjoint = true) {input pre output : Row n}
    (all : c.Covers input pre output) (o : Mark n) (h : join input pre o) : output o := by
  rcases h with arg | sel
  · obtain ⟨v,missed⟩ := c.miss apart o.key
    have t : safe output ((c.select v).interpret (.ask o 0 .ret)) :=
      all (.ret v) True.intro _ ⟨arg,fun _ => True.intro⟩
    have pass : ((c.select v).handler (n+1)).accepts
        (admit (.only (c.select v).allowed) o) 0 (fun _ => 0) ≠ true := by
      intro caught
      have hit : ((c.select v).lookup o.key).isSome = true :=
        (Bool.and_eq_true_iff.mp caught).2
      rw [Option.isNone_iff_eq_none.mp missed] at hit
      contradiction
    rw [Decl.interpret,Collect.moveMarks,run,ite_eq_right pass,
      Collect.moveMarks,release_admit] at t
    exact t.1
  · exact (all (.ask o 0 fun _ => .ret true) ⟨sel,fun _ => True.intro⟩
      (.ret 0) True.intro).1

theorem retains (ok : c.check = true) (apart : c.disjoint = true)
    (input : Row n) (o : Mark n) (h : input o) : c.family.output input o :=
  (c.necessary apart (c.execution ok input (fun _ => False)) o (.inl h)).elim id False.elim

theorem unchanged (ok : c.check = true) (apart : c.disjoint = true)
    (quiet : c.family.emitted = []) (input : Row n) (o : Mark n) :
    c.family.output input o ↔ input o := by
  refine ⟨?_,c.retains ok apart input o⟩
  rintro (⟨h,_⟩|⟨_,mem,_⟩)
  · exact h
  · simp [quiet] at mem

/-- The selector and argument are evaluated on different sides of
    the selected handler. Neither row can absorb the other. -/
theorem mixed (ok : c.check = true) (apart : c.disjoint = true)
    (quiet : c.family.emitted = []) (input pre output : Row n) :
    c.Covers input pre output ↔ ∀ o, join input pre o → output o := by
  refine ⟨c.necessary apart,fun inc test ht arg ha =>
    (c.execution ok input pre test ht arg ha).mono ?_ (fun _ => id)⟩
  exact fun o h => inc o (Or.imp (c.unchanged ok apart quiet input o).mp id h)

def witnesses (sources : List Pair) :=
  c.family.emitted.all fun op => sources.any fun p => [true,false].any fun v =>
    let d := c.select v
    (Permission.only d.allowed).allows (key p) && (d.lookup (key p)).isSome &&
      decide (key op ∈ sends (d.body (key p)))

theorem principal (ok : c.check = true) (apart : c.disjoint = true)
    (sources : List Pair) (reach : c.witnesses sources = true)
    (input pre output : Row n) (allowed : ∀ p ∈ sources, input (raw (key p))) :
    c.Covers input pre output ↔ ∀ o, join (c.family.output input) pre o → output o := by
  refine ⟨fun all o h => ?_,fun inc test ht arg ha =>
    (c.execution ok input pre test ht arg ha).mono inc (fun _ => id)⟩
  rcases h with (⟨arg,_⟩|⟨op,mem,rfl⟩)|sel
  · exact c.necessary apart all _ (.inl arg)
  · obtain ⟨op,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp reach op m)
    obtain ⟨v,_,hit⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    exact local_send (c.select v) p hit.1.1 hit.1.2
      (all (.ret v) True.intro (.ask (raw (key p)) 0 .ret)
        ⟨allowed p hp,fun _ => True.intro⟩) _ hit.2
  · exact c.necessary apart all _ (.inr sel)

end Choice
end Fresh.Effect.ScriptRows.Selected
