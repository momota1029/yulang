import Fresh.ScriptAttachedRole
import Fresh.ScriptLocal

/-! §6.1–4. Check a method before substituting the receiver's parameters.
    The caller chooses the abstract result. A body may compute that result
    along many paths and may perform any subset of its declared operations. -/
namespace Fresh.Effect.ScriptRows
open Components Interval
open Impl.Program
open Named (Value)
open Fold.Report (ClosedEdges send)

structure MethodBody where
  scope : Local.Scope
  edges : Components.Graph
  result : Nat
  sent : List Key
  declared : List Key

namespace MethodBody
variable (b : MethodBody) {n : Nat} {A : Type}

def offers (keys : List Key) : Row n := fun o => ∃ k ∈ keys, o = raw k

def check : Bool :=
  b.scope.check b.edges && decide (b.scope.rigid ∈ reachable b.edges b.result) &&
  b.sent.all (fun k => decide (k ∈ b.declared))

/-- Besides solvability for every choice of the parameter, the result
    inequality must be entailed by the inclusions alone. An arbitrary
    specialization cannot justify an implementation. -/
theorem exact_check : b.check = true ↔
    (∀ (X : Type) (ty : X → Prop) (other : Nat → X → Prop),
      ∃ port, b.scope.Solution b.edges ty other port) ∧
    (∀ (X : Type) (port : Nat → X → Prop), ClosedEdges b.edges port →
      ∀ x, port b.result x → port b.scope.rigid x) ∧
    (∀ (n : Nat) (o : Mark n), offers b.sent o → offers b.declared o) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,reach_exact,
    List.all_eq_true,Local.Scope.universal]
  constructor
  · rintro ⟨⟨sol,path⟩,sub⟩
    refine ⟨sol,fun _ _ h _ => send h path,?_⟩
    rintro _ _ ⟨k,m,rfl⟩
    exact ⟨k,sub _ m,rfl⟩
  · rintro ⟨sol,flows,rows⟩
    refine ⟨⟨sol,flows Unit (fun i _ => Components.Path b.edges b.result i)
      (fun _ _ e _ p => p.next e) () .refl⟩,?_⟩
    intro k mem
    obtain ⟨j,m,e⟩ := rows 0 (raw k) ⟨k,mem,rfl⟩
    have same : k = j := congrArg Mark.key e
    exact same.symm ▸ m

/-- Check selection and the result constraint on the open call, then
    compose the actual receiver, strict key and method traces in order.
    The method semantics must realize the inferred result port. -/
theorem invoke {g : Index.Report} {p : Impl.Program} {v : Center.Declarations}
    {r k : Nat} {owner key : Value} {m : Impl.Method} {d : Where.Dictionary}
    {xs arg out : Value → Prop} {left right target : Row n}
    {typed : A → Value → Prop} {f h : Trace n A} {body : A → A → Trace n A}
    (valid : b.check = true) (graph : g.check = true)
    (mem : m ∈ (p.roles r).methods) (sig : m.ty = signature k)
    (call : g.Call p v r k owner key d xs arg out left right target)
    (exported : ∀ o, offers b.declared o → target o)
    (receiver : f.Fits left (fun x => ∃ t, xs t ∧ typed x t))
    (argument : h.Fits right (fun x => ∃ t, arg t ∧ typed x t))
    (run : ∀ x y t, typed x owner → typed y key → d.answer k = some t →
      ∃ other port, b.scope.Solution b.edges (fun a => typed a t) other port ∧
        (body x y).Fits (offers b.sent) (port b.result)) :
    (f.bind fun x => h.bind (body x)).Fits target (fun a => ∃ t, out t ∧ typed a t) := by
  obtain ⟨_,_,_,l,rk,⟨t,ans,value,_⟩,rows⟩ := (Index.Report.call_exact graph mem sig).mp call
  obtain ⟨_,flow,cover⟩ := b.exact_check.mp valid
  have step : ∀ x, (∃ u, xs u ∧ typed x u) →
      (h.bind (body x)).Fits (join (offers b.sent) right) (fun a => ∃ t, out t ∧ typed a t) := by
    rintro x ⟨u,hx,tx⟩
    obtain rfl := l _ hx
    apply argument.bind
    rintro y ⟨w,hy,ty⟩
    obtain rfl := rk _ hy
    obtain ⟨_,port,sol,ok⟩ := run x y t tx ty ans
    exact ok.mono (fun _ => id)
      (fun a ha => ⟨t,value,(sol.2.1 a).mp (flow A port sol.1 a ha)⟩)
  apply (receiver.bind step).mono _ (fun _ => id)
  rintro o ((e|e)|e)
  · exact exported o (cover n o e)
  · exact rows o (.inr e)
  · exact rows o (.inl e)

/-- An associated row is a source in the open graph. Selection substitutes
    the row of the chosen dictionary, even if this body sends fewer keys.
    The source is local to the method, so it has no callback boundary. -/
def rowCheck (g : Index.Report) (source : Nat) : Bool :=
  g.check && decide (g.partialRow ∉ reachable g.rows source ∧
    g.finalRow ∈ reachable g.rows source)

def forced (g : Index.Report) (source : Nat) (left right declared : Row n)
    (i : Nat) (o : Mark n) :=
  g.forced left right i o ∨
    ∀ m, ClosedEdges g.rows m → Index.Report.Sub declared (m source) → m i o

theorem row_exact {g : Index.Report} {source : Nat} (ok : rowCheck g source = true)
    (left right declared : Row n) :
    (∀ o, ¬forced g source left right declared g.partialRow o) ∧
    forced g source left right declared g.finalRow = join (join left right) declared := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,reach_exact] at ok
  obtain ⟨valid,no,yes⟩ := ok
  obtain ⟨partialEmpty,full⟩ := g.flow valid left right
  have upper (i o) (h : ∀ m, ClosedEdges g.rows m → Index.Report.Sub declared (m source) → m i o) :
      Components.Path g.rows source i ∧ declared o :=
    h (fun j z => Components.Path g.rows source j ∧ declared z)
      (fun _ _ e _ p => ⟨p.1.next e,p.2⟩) (fun _ mem => ⟨.refl,mem⟩)
  refine ⟨fun o h => h.elim (partialEmpty o) (fun p => no (upper _ _ p).1),?_⟩
  funext o
  apply propext
  rw [forced,full]
  exact or_congr Iff.rfl ⟨fun h => (upper _ _ h).2,fun h _ c s => send c yes (s _ h)⟩

/-- A dictionary entry is read only after resolving the inputs. The row
    label is independent of the method name. Two uses of the same label
    in that dictionary therefore share the same substitution. -/
theorem registered {g : Index.Report} {source : Nat} {p : Impl.Program}
    {v : Center.Declarations} {r k label : Nat} {owner key : Value}
    {m : Impl.Method} {d : Where.Dictionary} {xs arg out : Value → Prop}
    {left right target : Row n} (table : Nat → Nat → Option (List Key))
    (ok : rowCheck g source = true) (mem : m ∈ (p.roles r).methods)
    (sig : m.ty = signature k)
    (call : g.Call p v r k owner key d xs arg out left right target)
    (entry : table d.impl label = some b.declared) :
    (p.registry.pick (attached r owner key)).bind (fun i => table i label) = some b.declared ∧
    (Index.Report.Sub (forced g source left right (offers b.declared) g.finalRow) target ↔
      Index.Report.Sub (offers b.declared) target) := by
  have valid := (Bool.and_eq_true _ _).mp ok |>.1
  obtain ⟨_,_,sel,_,_,_,rows⟩ := (Index.Report.call_exact valid mem sig).mp call
  rw [sel,(row_exact ok ..).2]
  exact ⟨entry, fun h o e => h o (.inr e),fun h o e => e.elim (rows o) (h o)⟩

end MethodBody

/-! §5.5, §6.1. The row at an arrow argument governs capture. An
    abstract slot in a positive position is instantiated at dispatch.
    At negative positions the permission must be fixed already, even
    if all dictionaries in the current program happen to agree. -/
namespace MethodPermission

structure Site where
  negative : Bool
  fixed : List Nat
  slots : List Nat

def read (s : Site) (table : Nat → List Nat) : Permission :=
  .only (s.fixed ++ s.slots.flatMap table)

def check (sites : List Site) : Bool :=
  sites.all fun s => !s.negative || decide (s.slots = [])

private theorem bounded {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | m
    · subst p; exact Nat.le_add_right ..
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

/-- For arbitrary future dictionary entries, give a necessary and
    sufficient condition for every named capture decision to stay fixed. -/
theorem exact_check (sites : List Site) : check sites = true ↔
    ∀ s ∈ sites, s.negative = true → ∀ t u k, (read s t).allows k = (read s u).allows k := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro h s mem neg t u k
    have nil := (h _ mem).resolve_left (by simp [neg])
    simp [read,nil]
  · intro h s mem
    cases neg : s.negative with
    | false => exact .inl rfl
    | true =>
      right
      cases eq : s.slots with
      | nil => rfl
      | cons i rest =>
        have fresh : s.fixed.sum + 1 ∉ s.fixed := fun m => Nat.not_succ_le_self _ (bounded m)
        have test := h s mem neg (fun _ => []) (fun _ => [s.fixed.sum + 1]) ⟨s.fixed.sum + 1,0⟩
        simp [read,Permission.allows,eq,fresh] at test

end MethodPermission
end Fresh.Effect.ScriptRows
