import Fresh.ScalarCallsRun

/-! Source node counts include one destination per expression. The
    computation below charges term and statement visits, not the
    internal cost of the solver answering the profile queries. -/
namespace Fresh.Mono.Calls
open Fresh.Effect.Branch.Regular.Nested.Args
open Source
open Link Link.Rec Fresh.Interval Defaults

def weight (e : Expr) := Local.size e.base + e.calls.length + 1

def nodes : Body → Nat
  | .result e => weight e
  | .bind _ e b => weight e + nodes b

def calls : Body → Nat
  | .result e => e.calls.length
  | .bind _ e b => e.calls.length + calls b

theorem tail_size (x k fs) :
    Local.nodes (tail x k fs) = 2*fs.length + Local.nodes k ∧
    (tail x k fs).crossings = fs.length + k.crossings := by
  induction fs with
  | nil => simp [tail]
  | cons _ _ ih =>
    simp only [tail,Local.nodes,Local.size,Uses.crossings,List.length_cons,ih.1,ih.2]
    constructor <;> omega

theorem put_size (x e k) :
    Local.nodes (putExpr x e k) ≤ 2*weight e + Local.nodes k ∧
    (putExpr x e k).crossings = e.calls.length + k.crossings := by
  obtain ⟨t,_|⟨f,fs⟩⟩ := e <;>
    simp only [putExpr,weight,Local.nodes,Uses.crossings,(tail_size ..).1,(tail_size ..).2,
      List.length_nil,List.length_cons] <;> constructor <;> omega

theorem size (b : Body) :
    Local.nodes (lower b) ≤ 2*nodes b + 1 ∧ (lower b).crossings = calls b := by
  induction b with
  | result e =>
    have h := put_size 0 e (.result 0)
    simp only [lower,nodes,calls,Local.nodes,Uses.crossings] at h ⊢
    constructor <;> omega
  | bind x e b ih =>
    have := put_size x e (lower b)
    simp only [lower,nodes,calls]
    constructor <;> omega

theorem cost {ds : Definitions} {x} (found : Scc.Online.infer ds.group = some x)
    (closed : ds.captured = []) (s : Store) (b : Body) :
    let ids := (lower b).firstPath.map Prod.fst
    let t := Independent.prepare ds.group x ids
    let w := Local.measuredPair t (Local.initial s) (lower b)
    w.result = (Local.choose ds.group s (lower b) x).map Local.Choice.answer ∧
      w.visits ≤ 4*nodes b + 2 ∧ w.signatures ≤ 12*calls b ∧
      (queries (Independent.trimmed ds.group x) ids).length ≤ 4*ids.eraseDups.length := by
  obtain ⟨eq,a,z,q⟩ := Local.fast_bound found closed s (lower b)
  rw [(size b).2] at z
  exact ⟨eq,Nat.le_trans a (by have := (size b).1; omega),z,q⟩

end Fresh.Mono.Calls
