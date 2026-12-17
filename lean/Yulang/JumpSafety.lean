import Yulang.JumpValues

/-!
# Scalar machine safety from stack certificates

The proof is indexed by remaining dispatches, not by the call graph.
The continuation predicate says how to use any result belonging to a
callee's mask. It is established when saving a caller and is inherited
on a tail call. At the outermost frame it is discharged by membership
alone. No behavior of a called function is assumed.
-/
namespace Yulang.Jump.VM.Typing
open Fresh.Interval.UnionFlow (Value Outcome)

variable {δ : Env} {p : Proc} {g : Image} {n : Nat} {want : Mask}
  {cells outer vs : Array Value} {i budget : Nat} {saved : List Frame}

def Safe (g : Image) (n : Nat) (want : Mask) (x : Status Value) : Prop :=
  ∀ k ≤ n, ∀ out, steps (original g) k x = .done out → out.Safe (· ∈ want)

private theorem done {out : Outcome} (h : out.Safe (· ∈ want)) :
    Safe g n want (.done out) := by
  intro k _ v e
  have eq := stable (original g) (fun _ => rfl) (n := 0) (s := .done out)
    (result := out) rfl (Nat.zero_le k)
  rw [eq] at e
  cases e
  exact h

private theorem advance {s} (h : Safe g n want (original g (.live s))) :
    Safe g (n+1) want (.live s) := by
  intro k le out e
  cases k with
  | zero => contradiction
  | succ k => exact h k (Nat.le_of_succ_le_succ le) out e

def deliver (outer : Array Value) (x : Value) : List Frame → Status Value
  | [] => .done (.ok x)
  | f::fs => .live ⟨f,outer.push x,fs⟩

def Continue (g : Image) (n : Nat) (want : Mask) (outer : Array Value)
    (saved : List Frame) (result : Mask) : Prop :=
  ∀ x : Value, x.kind ∈ result → Safe g n want (deliver outer x saved)

def active (p : Proc) (i budget : Nat) (outer vs : Array Value) (saved : List Frame) :
    State Value := ⟨⟨p.id,i,outer.size,budget⟩,vs,saved⟩

private def Frames (δ : Env) (cells : Array Value) (n : Nat) (want : Mask) :=
  ∀ (p : Proc) (i budget : Nat) (outer vs : Array Value) (saved : List Frame),
    Enabled δ p → Typed δ p i outer vs →
    Continue (Replay.source δ.file cells) n want outer saved p.result →
    Safe (Replay.source δ.file cells) n want (.live (active p i budget outer vs saved))

private theorem send_ok {ok : Bool} {es edges : Edges} (h : send ok es = some edges) :
    ok = true ∧ es = edges := by cases ok <;> simp [send] at h ⊢; exact h

private theorem emit_safe {out : Outcome} {s : Stack} {m : Mask}
    (h : out.Safe (· ∈ m)) (next : ∀ xs, Fits outer xs (m::s) →
      Safe g n want (.live (active p (i+1) budget outer xs saved)))
    (prior : Fits outer vs s) (stack : Array Value) :
    Safe g n want (finish plain g.resolve (active p i budget outer stack saved)
      (emit id (i+1) vs out)) := by
  cases out with
  | ok x => exact next _ (.push prior h)
  | abort | timeout => exact done trivial
  | stuck => contradiction

private theorem call_safe {j : Nat} {x : Value} {m : Mask} {s : Stack} {omitCaller : Bool}
    (ok : check δ = true) (ih : Frames δ cells n want)
    (fits : Fits outer vs s) (arg : x.kind ∈ m)
    (resume : Continue (Replay.source δ.file cells) n want outer saved p.result)
    (valid : callable δ p j m = true)
    (omitOk : omitCaller = true → sub (results δ p j m) p.result = true)
    (keepOk : omitCaller = false → ∀ v : Value, v.kind ∈ results δ p j m →
      Safe (Replay.source δ.file cells) n want
        (.live (active p (i+1) budget outer (vs.push v) saved))) :
    Safe (Replay.source δ.file cells) n want
      (finish plain (Replay.resolve δ.file) (active p i budget outer (vs.push x) saved)
        (.enter (i+1) j omitCaller)) := by
  obtain ⟨b,e,mem,hit,found,inc⟩ := selected valid arg
  let q : Proc := ⟨b,x.kind,e.results⟩
  have live : Enabled δ q := ⟨mem,e,found,rfl⟩
  cases budget with
  | zero => exact done trivial
  | succ budget =>
    simp only [finish,active,Array.back?_push,plain,id_eq,hit]
    cases omitCaller
    · simp only [Bool.false_eq_true,↓reduceIte,Array.size_push,Nat.add_sub_cancel]
      exact ih q 0 budget vs (vs.push x) _ live (initial ok live vs x rfl)
        (fun v h => keepOk rfl v (inc _ h))
    · simp only [↓reduceIte,Array.pop_push,fits.restore]
      exact ih q 0 budget outer (outer.push x) saved live (initial ok live outer x rfl)
        (fun v h => resume v (sub_mem (omitOk rfl) (inc _ h)))

private theorem local_safe {cmd : Command Value} {s : Stack} {edges : Edges}
    (ok : check δ = true) (env : Cells δ cells) (ih : Frames δ cells n want)
    (xs : Fits outer vs s)
    (resume : Continue (Replay.source δ.file cells) n want outer saved p.result)
    (verified : transfer δ p i cmd s = some edges)
    (next : ∀ j u, (j,u) ∈ edges → ∀ stack, Fits outer stack u →
      Safe (Replay.source δ.file cells) n want (.live (active p j budget outer stack saved))) :
    Safe (Replay.source δ.file cells) n want
      (finish plain (Replay.resolve δ.file) (active p i budget outer vs saved)
        (execute plain cells vs outer.size (i+1) cmd)) := by
  cases cmd with
  | pair => contradiction
  | get src =>
    obtain ⟨m,a,rfl⟩ := Option.map_eq_some_iff.mp verified
    obtain ⟨v,r,hv⟩ := readable env xs a
    rw [execute,r]
    exact next _ _ (List.mem_cons_self ..) _ (.push xs hv)
  | jump d =>
    rw [transfer] at verified
    cases verified
    exact next _ _ (List.mem_cons_self ..) _ xs
  | binary op =>
    cases xs with
    | nil => contradiction
    | @push ys tail y my rest hy =>
      cases rest with
      | nil => contradiction
      | @push base s x mx prior hx =>
        obtain ⟨checks,rfl⟩ := send_ok verified
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp checks
        simp only [execute,Array.back?_push,Array.pop_push]
        exact emit_safe (p := p) (i := i) (binary hx hy ha hb)
          (next _ _ (List.mem_cons_self ..)) prior _
  | unary op =>
    cases xs with
    | nil => cases op <;> contradiction
    | @push ys s x m prior hx =>
      simp only [execute,Array.back?_push,Array.pop_push]
      cases op with
      | cast c =>
        rw [transfer] at verified
        cases verified
        exact next _ _ (List.mem_cons_self ..) _ (.push prior
          (show (c.run x).kind ∈ m.map c.tag by rw [Fresh.Interval.UnionFlow.Cast.kind]; exact List.mem_map.mpr ⟨_,hx,rfl⟩))
      | display =>
        rw [transfer] at verified
        cases verified
        exact next _ _ (List.mem_cons_self ..) _ (.push prior (by simp [plain,Value.kind]))
      | stop =>
        obtain ⟨check,_⟩ := send_ok verified
        have str := sub_mem check hx
        cases x <;> first | contradiction | exact done trivial
  | test d =>
    cases xs with
    | nil => contradiction
    | @push ys s x m prior hx =>
      obtain ⟨check,rfl⟩ := send_ok verified
      have bit := sub_mem check hx
      cases x <;> simp [Value.kind] at bit
      rename_i condition
      simp only [execute,Array.back?_push,Array.pop_push,Option.bind_some,plain]
      cases condition
      · exact next d s (by simp) _ prior
      · exact next (i+1) s (by simp) _ prior
  | ret =>
    cases xs with
    | nil => contradiction
    | @push ys s x m prior hx =>
      obtain ⟨check,_⟩ := send_ok verified
      have h := resume x (sub_mem check hx)
      simp only [execute,Array.back?_push,finish,active,Array.pop_push,prior.restore]
      cases saved <;> exact h
  | invoke j omitCaller =>
    cases xs with
    | nil => cases omitCaller <;> contradiction
    | @push ys s x m prior hx =>
      cases omitCaller
      · obtain ⟨valid,rfl⟩ := send_ok verified
        exact call_safe ok ih prior hx resume valid (by simp)
          (fun _ v h => next _ _ (List.mem_cons_self ..) _ (.push prior h))
      · obtain ⟨valid,_⟩ := send_ok verified
        have pair := Bool.and_eq_true_iff.mp valid
        exact call_safe ok ih prior hx resume pair.1 (fun _ => pair.2) (by simp)


private theorem every_frame (ok : check δ = true) (env : Cells δ cells) (want : Mask)
    (n : Nat) : Frames δ cells n want := by
  induction n with
  | zero =>
    intro p i budget outer vs saved _ _ _ k le out eq
    have : k = 0 := by omega
    subst k
    contradiction
  | succ n ih =>
    intro p i budget outer vs saved live here resume
    obtain ⟨s,marked,xs⟩ := here
    obtain ⟨_,edges,verified,all⟩ := valid_at ok live marked
    have cont : Continue (Replay.source δ.file cells) n want outer saved p.result := by
      intro x hx k le
      exact resume x hx k (by omega)
    apply advance
    exact local_safe (i := i) (budget := budget) (cmd := (p.body δ).raw i) ok env ih
      xs cont verified
      (fun j u mem stack valid => ih p j budget outer stack saved live
        (typed (all j u mem) valid) cont)

/-- The raw machine has no invalid instruction, operand, or call
failure from such a start. Every terminating value has an admitted
representation tag; abort and depth exhaustion remain possible. -/
theorem safe (ok : check δ = true) (env : Cells δ cells) (live : Enabled δ p)
    (arg : Value) (input : arg.kind = p.input) (budget n : Nat) (out : Outcome)
    (result : steps (original (Replay.source δ.file cells)) n (start p.id budget arg) =
      .done out) : out.Safe (· ∈ p.result) := by
  have h := every_frame ok env p.result n p 0 budget #[] #[arg] [] live
    (initial ok live #[] arg input) (fun x hx => done (show (Outcome.ok x).Safe (· ∈ p.result) from hx))
  exact h n (Nat.le_refl _) _ result

end Yulang.Jump.VM.Typing
