import Fresh.UnionProgramSource

/-! Compare applying a method sequence after the producer has returned
    its suspended computation with distributing it to terminal leaves.
    The proof allows a heap of strictly initialized tagged values. -/
namespace Fresh.Interval.UnionFlow.Returns
open Tail (Choices force)
open Specialize (key)
variable {n : Nat}

theorem Heads.Raw.congr_calls {a : Heads.Raw} (b) {f g}
    (same : Heads.Same f g a.targets) : a.eval f b = a.eval g b := by
  have scalar {e : Expr} (b) (eq : Heads.Same f g e.targets) :
      Heads.sourceExpr f b e = Heads.sourceExpr g b e := by
    apply Tail.eval_congr
    intro i m
    funext v
    simp only [scalarsOf,eq i m]
  induction a generalizing b with
  | read => rfl
  | scalar | abort => rw [eval,eval,scalar _ same]
  | make _ _ _ arg =>
    cases arg with
    | none => rfl
    | some => rw [eval,eval,scalar _ same]
  | jump =>
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp same
    rw [eval,eval,scalar _ rest,hit]
  | cases _ _ _ _ ih =>
    obtain ⟨arms,input⟩ := List.forall_mem_append.mp same
    rw [eval,eval,ih _ input,dispatch_eq arms]
  | bind _ _ ia ib =>
    obtain ⟨l,r⟩ := List.forall_mem_append.mp same
    rw [eval,eval,ia _ l]
    exact congrArg (Result.bind _) (funext fun _ => ib _ r)
  | branch _ _ _ _ ia ib =>
    obtain ⟨cl,r⟩ := List.forall_mem_append.mp same
    obtain ⟨c,l⟩ := List.forall_mem_append.mp cl
    simp only [eval,scalar _ c,ia _ l,ib _ r]

namespace Program

inductive Return (n : Nat) where
  | value (v : Result)
  | pending (x : Tail.Pending n)

abbrev RawRun (n : Nat) := Nat → Value → Return n

def box (x : Outcome) := next x fun v => .ok (.scalar v)

theorem unbox_box (x : Outcome) : (box x).unbox = x := by cases x <;> rfl

variable (p : Program n) (c : Choices n) (jobs : List Nat) (h : Cells.Heap)

def consume (f : RawRun n) : Exec := fun i v =>
  match f i v with
  | .value x => x
  | .pending k =>
    let t := (p.routes.decl i).part
    box (force p.fuel (t.handlers c) (k.extend p.frames t.stack))

/-- A forwarding jump preserves the suspended term. Reads of stored
    values return immediately and never resume an old computation. -/
def forward (jobs : List Nat) (h : Cells.Heap) (f : RawRun n) : Tail.Producer n := fun i v =>
  match h.read (key i v.kind) with
  | some d => .done (Result.ok d).unbox
  | none =>
    if i ∈ jobs ∧ v.kind = .bool then .done .stuck else
      match f i v with
      | .value x => .done x.unbox
      | .pending k => k

def raw : Nat → RawRun n
  | 0 => fun _ _ => .value .timeout
  | depth+1 => fun i v =>
    let f := raw depth
    let call := Cells.fetch jobs h (p.consume c f)
    match (p.decl i).body with
    | .value x => .value (x.eval call (fun _ => .scalar v))
    | .tail t => .pending (t.expose p.frames (scalarsOf call)
        (forward jobs h f) (fun _ => v))

def reference (depth) := p.consume c (p.raw c jobs h depth)

theorem transfer (scope : p.routes.Scoped) {i} (m : i ∈ p.names)
    {e} (edge : e ∈ (p.routes.decl i).part.links) (f : RawRun n) (v : Value) :
    let t := (p.routes.decl i).part
    force p.fuel (t.handlers c) ((forward jobs h f e.1 v).extend p.frames (e.2 ++ t.stack)) =
      scalarsOf (Cells.fetch jobs h (p.consume c f)) e.1 v := by
  have link : e.1 ∈ (p.routes.decl i).part.edges := List.mem_map.mpr ⟨e,edge,rfl⟩
  simp only [scalarsOf,Cells.fetch,consume,forward,Tail.Part.handlers,scope.1 i m _ link,
    scope.2.2.1 i m _ edge]
  cases h.read (key e.1 v.kind) with
  | some => rfl
  | none =>
    simp only
    split
    · rfl
    cases f e.1 v with
    | value => rfl
    | pending => exact (unbox_box _).symm

theorem simulation (sel : p.Selected c) {s} (valid : ((p.lower c).lower s).Valid)
    (depth i) (mem : i ∈ p.names) :
    p.reference c jobs h depth i = Cells.source (p.lower c) jobs h depth i := by
  induction depth generalizing i with
  | zero => rfl
  | succ d ih =>
    funext v
    obtain ⟨closed,_,sol⟩ := valid
    obtain ⟨_,group⟩ := (sol i mem).1
    have typed := group.1 i (Scc.Program.self mem)
    have same : Heads.Same
        (Cells.fetch jobs h (p.reference c jobs h d))
        (Cells.fetch jobs h (Cells.source (p.lower c) jobs h d))
        ((p.lower c).defs i).body.targets := by
      intro j call
      have hit : j ∈ p.names :=
        closed i mem j ((Heads.Raw.targets_eq _ _ _).symm ▸ call)
      funext x
      simp only [Cells.fetch,ih j hit]
    simp only [Heads.Source.lower,lower] at typed same
    rw [reference,consume,raw,Cells.source]
    simp only [lower]
    cases eq : (p.decl i).body with
    | value x =>
      rw [eq] at same
      exact Heads.Raw.congr_calls _ (a := x) same
    | tail t =>
      rw [eq] at typed same
      simp only [Body.lower,Heads.Raw.lower,Term.Check] at typed
      simp only [Body.lower,Heads.Raw.targets,Tail.Part.targets_eq] at same
      have agree := t.evaluation ((t.check_iff ..).mp typed) p.fuel
        (scalarsOf (Cells.fetch jobs h (p.reference c jobs h d)))
        (scalarsOf (Cells.fetch jobs h (Cells.source (p.lower c) jobs h d)))
        (forward jobs h (p.raw c jobs h d)) (fun _ => v)
        (fun j m => funext fun x => congrArg Result.unbox (congrFun (same j m) x))
      have result := agree (by
        intro e edge x
        have link : e ∈ (p.routes.decl i).part.links := by
          simpa only [routes,Decl.vertex,eq] using edge
        simpa only [reference,routes,Decl.vertex,eq] using p.transfer c jobs h sel.2.1 mem link (p.raw c jobs h d) x)
      simp only [routes,Decl.vertex,eq,Body.lower,Heads.Raw.eval,Heads.sourceExpr]
      exact congrArg box result

end Program
end Fresh.Interval.UnionFlow.Returns
