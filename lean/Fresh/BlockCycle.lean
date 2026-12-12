import Fresh.BlockPass
import Fresh.Cycle
import Fresh.Components

/-!
A call or projection consumes one result constructor. Follow references
from the checked result and from arguments of recursive calls. A cycle
with a strict decrease would require an infinite Input.
-/
namespace Fresh.RecBlock.BlockCycle
open Components

structure Edge where
  src : Nat
  dst : Nat
  steps : Nat

def argument (i : Nat) := 2*i
def result (i : Nat) := 2*i+1

def callee (m : Member) : Raw → Option Nat
  | .var (i+1) => m.peers[i]?
  | _ => none

def bump (p : Nat × Nat) := (p.1,p.2+1)

/-- The minimum number of constructors consumed between a signature
    slot and the current result. A direct call starts at the output slot. -/
def origins (m : Member) : Raw → List (Nat × Nat)
  | .var 0 => [(argument m.id,0)]
  | .get e _ => (origins m e).map bump
  | .app f _ => (callee m f).toList.map (fun j => (result j,0)) ++ (origins m f).map bump
  | .branch _ a b => origins m a ++ origins m b
  | _ => []

def bounds (m : Member) (src : Nat) (e : Raw) :=
  (origins m e).map fun p => Edge.mk src p.1 p.2

def calls (m : Member) : Raw → List Edge
  | .app f a => ((callee m f).toList.flatMap fun j => bounds m (argument j) a) ++
      calls m f ++ calls m a
  | .branch c a b => calls m c ++ calls m a ++ calls m b
  | .get e _ | .record _ e => calls m e
  | _ => []

def edges (ms : List Member) :=
  ms.flatMap fun m => bounds m (result m.id) m.body ++ calls m m.body

def conflict (ms : List Member) : Bool :=
  let es := edges ms
  let g := es.map fun e => (e.src,e.dst)
  es.any fun e => e.steps > 0 && decide (e.src ∈ reachable g e.dst)

private def size : Demand → Nat
  | .field _ d | .call _ d => size d + 1
  | _ => 0

private def rank (σ : Assumptions) (i : Nat) :=
  if i%2 = 0 then size (σ (i/2)).arg.test else size (σ (i/2)).out.test

private theorem arg_eq (σ i) : rank σ (argument i) = size (σ i).arg.test := by
  simp [rank,argument,show 2*i%2 = 0 by omega,show 2*i/2 = i by omega]

private theorem out_eq (σ i) : rank σ (result i) = size (σ i).out.test := by
  simp [rank,result,show (2*i+1)/2 = i by omega]

private theorem fits {x : Input} {d} (ok : accepts x.ty d = true) : size d ≤ size x.test := by
  induction x generalizing d <;> cases d <;>
    simp [accepts,Input.ty,Input.test,size] at ok ⊢
  all_goals exact (by apply_assumption; exact ok.2)

private def context (m : Member) (σ : Assumptions) (Γ : Env) :=
  (σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ Γ)

variable {m : Member} {σ : Assumptions} {Γ Δ : Env} {e : Raw} {t : Ty}

private theorem var_le {i v} (h : Derives (fun _ => True) Γ (.var i) t)
    (mem : Γ[i]? = some v) : Below v t := by
  generalize eq : Raw.var i = e at h
  induction h <;> try contradiction
  case var hv =>
    cases eq
    rw [hv] at mem
    cases mem
    exact .refl _
  case widen le ih => exact fun d h => ih mem eq d (le d h)

private theorem call_ok {j u d} (ctx : Δ = context m σ Γ)
    (h : Derives (fun _ => True) Δ e t) (target : callee m e = some j)
    (ok : accepts t (.call u d) = true) :
    accepts u (σ j).arg.test = true ∧ accepts (σ j).out.ty d = true := by
  cases e <;> try contradiction
  rename_i i
  cases i with
  | zero => contradiction
  | succ i =>
    change m.peers[i]? = some j at target
    have mem : Δ[i+1]? = some (σ j).ty := by
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp target
      rw [ctx, context, List.getElem?_cons_succ,
        List.getElem?_append_left (by simpa using lt), List.getElem?_map, target, Option.map_some]
    simpa [Signature.ty,accepts] using var_le h mem _ ok

private theorem origins_ok (ctx : Δ = context m σ Γ) (h : Derives (fun _ => True) Δ e t)
    {d} (ok : accepts t d = true) :
    ∀ p ∈ origins m e, size d + p.2 ≤ rank σ p.1 := by
  induction h generalizing d with
  | lit | lam => simp [origins]
  | record => simp [origins]
  | @var i _ _ mem =>
    cases i with
    | zero =>
      rw [ctx] at mem
      simp [context] at mem
      subst_vars
      simpa [origins,arg_eq] using fits ok
    | succ i => simp [origins]
  | app hf _ can ih _ =>
    simp only [origins,List.forall_mem_append,List.forall_mem_map]
    constructor
    · intro j hj
      have r := call_ok ctx hf (by simpa using hj : callee m _ = some j) (can _ ok)
      simpa [out_eq] using fits r.2
    · intro p hp
      have le := ih ctx (can _ ok) p hp
      simp only [size,bump] at le ⊢
      omega
  | branch _ _ _ _ _ ia ib =>
    simp only [accepts, Bool.and_eq_true] at ok
    exact List.forall_mem_append.mpr ⟨ia ctx ok.1, ib ctx ok.2⟩
  | @get _ _ _ k _ _ sub ih =>
    simp only [origins,List.forall_mem_map]
    intro p hp
    have le := ih ctx (sub (.field k d) (by simp [accepts,ok])) p hp
    simp only [size,bump] at le ⊢
    omega
  | widen _ le ih => exact ih ctx (le _ ok)

private def Holds (σ : Assumptions) (x : Edge) :=
  rank σ x.src + x.steps ≤ rank σ x.dst

private theorem bounds_ok (ctx : Δ = context m σ Γ) (h : Derives (fun _ => True) Δ e t)
    {i d} (eq : rank σ i = size d) (ok : accepts t d = true) :
    ∀ x ∈ bounds m i e, Holds σ x := by
  simpa only [bounds,List.forall_mem_map,Holds,eq] using origins_ok ctx h ok

private theorem calls_ok (ctx : Δ = context m σ Γ) (h : Derives (fun _ => True) Δ e t) :
    ∀ x ∈ calls m e, Holds σ x := by
  induction h with
  | var | lit | lam => simp [calls]
  | get _ _ ih | record _ ih | widen _ _ ih => exact ih ctx
  | branch _ _ _ _ ic ia ib =>
    simp only [calls,List.forall_mem_append]
    exact ⟨⟨ic ctx,ia ctx⟩,ib ctx⟩
  | app hf ha can fi ai =>
    simp only [calls,List.forall_mem_append,List.forall_mem_flatMap]
    refine ⟨⟨?_,fi ctx⟩,ai ctx⟩
    intro j hj
    have r := call_ok ctx hf (by simpa using hj : callee m _ = some j) (can _ (any_ok _))
    exact bounds_ok ctx ha (arg_eq σ j) r.1

/-- A positive edge on a cycle contradicts the finite depth of the
    corresponding input. Plain mutual forwarding is allowed. -/
theorem no_conflict {Δ ms ρ σ} (typed : Typed Δ ms ρ σ) : conflict ms = false := by
  have good : ∀ x ∈ edges ms, Holds σ x := by
    intro x hx
    obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp hx
    have ctx : context m σ (Capture.concrete ρ Δ) = context m σ (Capture.concrete ρ Δ) := rfl
    rcases List.mem_append.mp h with ret | call
    · exact bounds_ok ctx (typed m hm) (out_eq σ m.id)
        ((input_exact _ _).mpr (.refl _)) x ret
    · exact calls_ok ctx (typed m hm) x call
  let g := (edges ms).map fun x => (x.src,x.dst)
  have mono {i j} (path : Path g i j) : rank σ i ≤ rank σ j := by
    induction path with
    | refl => exact Nat.le_refl _
    | next _ edge ih =>
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp edge
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (good x hx))
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [conflict,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,reach_exact] at bad
  obtain ⟨x,hx,pos,back⟩ := bad
  have hi := mono back
  have lo := good x hx
  unfold Holds at lo
  omega

/-- Keep the single-expression solver's parity test for applications
    inside each body. Give each peer a dense ID before building its graph. -/
private def symbols (b : Problem) (m : Member) :=
  let dense : Member := ⟨b.ids.idxOf m.id,m.peers.map (fun j => b.ids.idxOf j),m.body⟩
  let Δ := (Capture.concrete b.outer b.env).map Symbolic.ground
  dense.symbols (Capture.first Δ) Δ

def localConflict (b : Problem) : Bool :=
  b.members.any fun m => Cycle.conflict (Capture.prepare (symbols b m) m.body).perUse.constraints

theorem no_local_conflict {b : Problem} (sat : b.Solvable) : localConflict b = false := by
  obtain ⟨σ,typed,_⟩ := sat
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨m,mem,h⟩ := List.any_eq_true.mp bad
  let τ : Assumptions := fun i => σ (b.ids[i]?.getD 0)
  let Δ := (Capture.concrete b.outer b.env).map Symbolic.ground
  let a := bind (Capture.first Δ) b.outer τ
  have eq (j) (hj : j ∈ m.id :: m.peers) : τ (b.ids.idxOf j) = σ j := by
    have hj' : j ∈ b.ids := by
      rw [Problem.ids,List.mem_eraseDups]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨m,mem,hj⟩)
    letI : EquivBEq Nat := instEquivBEqOfLawfulBEq
    have lt := List.idxOf_lt_length_of_mem hj'
    simp [τ,List.getElem?_eq_getElem lt,List.getElem_idxOf]
  have ctx : Capture.concrete a (symbols b m) = context m σ (Capture.concrete b.outer b.env) := by
    unfold symbols a
    rw [environment_exact]
    simp only [context, eq m.id (by simp), List.map_map, Function.comp_def]
    congr 2
    · exact List.map_congr_left fun j hj => by rw [eq j (by simp [hj])]
    · simp [Capture.concrete, Δ, Function.comp_def, Symbolic.eval]
  have ht : Derives (fun _ => True) (Capture.concrete a (symbols b m)) m.body (σ m.id).out.ty :=
    by rw [ctx]; exact typed m mem
  obtain ⟨xs,t,ok,_⟩ := synth_complete ht
  rw [← Capture.one_eq] at ok
  unfold Capture.Package.runLocal Fresh.Output.run at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pass
  exact Bool.false_ne_true ((Cycle.no_conflict_of_checks pass).symm.trans h)

end Fresh.RecBlock.BlockCycle
