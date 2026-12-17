import Yulang.StructuralReadRows

/-! §5.1. Project a routed request or handler site without confusing its
family type slots with its callback row IDs. The graph's request/arm match
tables are inputs. Starting at a signed arrow, unconsumed sends expose
their callbacks and only those callbacks expose further packets. -/
namespace Yulang.UnifiedInference.SccProjection.Structural.Family

open BoundaryCut (Rows row)
open ReachCertificate (Reaches)
open Structural.Effects (Ids)

structure Site where
  family : Nat
  arity : Nat
  key : SchemeRow.Key
  action : Option Nat
  consumed : Bool
  payload : Option Nat
  reply : Option Nat
  callbacks : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Slots in the site become part of the arrow tag. Values at the
corresponding ports become children in the structural type tree. -/
structure Exchange where
  family : Nat
  arity : Nat
  key : SchemeRow.Key
  action : Option Nat
  consumed : Bool
  payload : Option (Nat × Nat)
  reply : Option (Nat × Nat)
  callbacks : List (Nat × Nat)

def Exchange.site (e : Exchange) : Site :=
  ⟨e.family, e.arity, e.key, e.action, e.consumed, e.payload.map Prod.fst,
    e.reply.map Prod.fst, e.callbacks⟩

def Exchange.children (e : Exchange) : List (Nat × Bool) :=
  e.payload.toList.map (fun x => (x.2, e.action.isNone)) ++
  e.reply.toList.map (fun y => (y.2, e.action.isSome || e.consumed))

theorem children_iff (e : Exchange) (id : Nat) (pos : Bool) :
    (id,pos) ∈ e.children ↔
      (∃ slot, e.payload = some (slot,id) ∧ pos = e.action.isNone) ∨
      (∃ slot, e.reply = some (slot,id) ∧ pos = (e.action.isSome || e.consumed)) := by
  cases px : e.payload <;> cases rx : e.reply <;> simp [Exchange.children, px, rx, Prod.ext_iff] <;> grind

structure Routes where
  requests : List Exchange
  arms : List Exchange
  outgoing : List (Nat × List (Nat × Bool))
  incoming : Rows
  deriving Inhabited

def sends (r : Routes) (i : Nat) : List Exchange :=
  ((r.outgoing.lookup i).getD []).filterMap fun (index, consumed) =>
    r.requests[index]?.map fun q => {q with consumed}

def listeners (r : Routes) (i : Nat) : List Exchange :=
  (row r.incoming i).filterMap fun index =>
    r.arms[index]?.map fun h => {h with action := some i}

def sites (r : Routes) (d : Effects.Data) (input latent : Nat) (pos : Bool) : List Exchange :=
  let requests := if pos then sends r latent else []
  let actions := if pos then d.paths input else [latent]
  requests ++ actions.flatMap (listeners r)

variable {r : Routes} {d : Effects.Data} {input latent i j : Nat} {pos : Bool}
    {xs : List Exchange}

theorem sites_iff (e : Exchange) : e ∈ sites r d input latent pos ↔
    (pos = true ∧ ∃ n consumed q, (n,consumed) ∈ (r.outgoing.lookup latent).getD [] ∧
      r.requests[n]? = some q ∧ e = {q with consumed}) ∨
    (∃ a ∈ (if pos then d.paths input else [latent]), ∃ n ∈ row r.incoming a,
      ∃ h, r.arms[n]? = some h ∧ e = {h with action := some a}) := by
  cases pos <;>
    simp [sites, sends, listeners, List.mem_filterMap, Option.map_eq_some_iff] <;> grind

def callbacks (xs : List Exchange) :=
  xs.flatMap fun e =>
    if e.action.isNone && !e.consumed then e.callbacks.map Prod.snd else []

theorem callbacks_iff : i ∈ callbacks xs ↔
    ∃ e ∈ xs, e.action = none ∧ e.consumed = false ∧ ∃ slot, (slot,i) ∈ e.callbacks := by
  rw [callbacks, List.mem_flatMap]
  apply exists_congr
  intro e
  by_cases live : e.action = none ∧ e.consumed = false <;>
    simp [live, List.mem_map, Prod.exists] <;> grind

/-- The root is 0. Shifting all raw row IDs leaves 0 free even when a
callback refers to the original row 0 or a packet leads back to itself.
The existing traversal processes pending successors last-in first-out. -/
private def edges (r : Routes) (xs : List Exchange) : Rows :=
  (0, (callbacks xs).map Nat.succ) ::
    r.outgoing.map fun e => (e.1 + 1, (callbacks (sends r e.1)).map Nat.succ)

private def unshift (i : Nat) : Option Nat :=
  match i with
  | 0 => none
  | n+1 => some n

def packetIds (r : Routes) (xs : List Exchange) :=
  if (callbacks xs).isEmpty then []
  else ((PortProjection.visit (edges r xs) 0).filterMap unshift).eraseDups

private theorem row_map (ks : List (Nat × List (Nat × Bool))) (f : Nat → List Nat) :
    row (ks.map fun e => (e.1+1,f e.1)) (i+1) =
      if i ∈ ks.map Prod.fst then f i else [] := by
  induction ks with
  | nil => simp [row]
  | cons p ps ih =>
    by_cases same : p.1 = i
    · simp [row, same]
    · simp only [row] at ih ⊢
      have neq : i+1 ≠ p.1+1 := by omega
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr neq, Ne.symm same, ih]
      simp only [List.map_cons, List.mem_cons, Ne.symm same, false_or]

private theorem successors :
    row (edges r xs) (i+1) = (callbacks (sends r i)).map Nat.succ := by
  have atKey := row_map (i := i) r.outgoing (fun a => (callbacks (sends r a)).map Nat.succ)
  rw [edges]
  change row _ (i+1) = _
  rw [show ∀ rest : Rows, row ((0,(callbacks xs).map Nat.succ) :: rest) (i+1) =
      row rest (i+1) from fun _ => by simp [row, List.lookup_cons]]
  rw [atKey]
  split
  · rfl
  · rename_i missing
    have absent : r.outgoing.lookup i = none :=
      List.lookup_eq_none_iff.mpr (fun p m => bne_iff_ne.mpr (fun eq =>
        missing (List.mem_map.mpr ⟨p,m,eq.symm⟩)))
    simp [sends, absent, callbacks]

abbrev Pending (r : Routes) (xs : List Exchange) :=
  Reaches (fun k => callbacks (sends r k)) (callbacks xs)

private theorem shifted :
    Reaches (row (edges r xs)) [0] (i+1) ↔ Pending r xs i := by
  have down : ∀ n, Reaches (row (edges r xs)) [0] n →
      ∀ k, n = k+1 → Pending r xs k := by
    intro n path
    induction path with
    | seed mem => simp [List.mem_singleton.mp mem]
    | @step a b _ edge ih =>
      intro k eq
      subst b
      cases a with
      | zero => exact .seed (by simpa [edges, row] using edge)
      | succ n =>
        rw [successors] at edge
        exact .step (ih n rfl) (by simpa using edge)
  refine ⟨fun path => down _ path i rfl, ?_⟩
  intro path
  induction path with
  | seed mem => exact .step (.seed (.head _)) (by simpa [edges, row] using mem)
  | step _ mem ih => exact .step ih (by rw [successors]; simpa using mem)

/-- A flat worklist entry for every reachable callback row, including
cycles and repeated occurrences in different operations of the family. -/
theorem packet_iff : i ∈ packetIds r xs ↔ Pending r xs i := by
  rw [packetIds]
  split
  · rename_i empty
    refine ⟨fun h => False.elim (List.not_mem_nil h), ?_⟩
    intro h
    have impossible : ∀ a, Pending r xs a → False := by
      intro a reached
      induction reached with
      | seed mem => simp [List.isEmpty_iff.mp empty] at mem
      | step _ _ ih => exact ih
    exact False.elim (impossible _ h)
  · rw [List.mem_eraseDups, List.mem_filterMap, ← shifted, ← PortProjection.visit_exact]
    constructor
    · rintro ⟨_ | n, mem, eq⟩
      · contradiction
      · cases eq; exact mem
    · exact fun mem => ⟨_, mem, rfl⟩

private theorem distinct (ids : List Nat) : ids.eraseDups.Nodup := by
  cases ids with
  | nil => exact .nil
  | cons i rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct _⟩
termination_by ids.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem packet_nodup : (packetIds r xs).Nodup := by
  unfold packetIds
  split
  · exact .nil
  · exact distinct _

structure Packet where
  id : Nat
  atoms : Effects.Result
  sites : List Site
  deriving DecidableEq, Repr

structure Info where
  families : List Site
  packets : List Packet
  deriving DecidableEq, Repr

def children (r : Routes) (xs : List Exchange) :=
  xs.flatMap Exchange.children ++
  (packetIds r xs).flatMap (fun i => (sends r i).flatMap Exchange.children)

def packet (r : Routes) (d : Effects.Data) (ids : Ids) (i : Nat) : Option Packet :=
  (ids i).map fun vars => ⟨i, .emitted (Effects.returns d i vars) (Effects.operations d i),
    (sends r i).map Exchange.site⟩

def gather (r : Routes) (d : Effects.Data) (ids : Ids) (xs : List Exchange) : Option Info := do
  let packets ← (packetIds r xs).mapM (packet r d ids)
  return ⟨xs.map Exchange.site, packets⟩

variable {ids other : Ids} {info : Info}

private theorem mapped {ns : List Nat} {ps : List Packet}
    (h : ns.mapM (packet r d ids) = some ps) :
    ps.map Packet.id = ns ∧ ∀ p ∈ ps, packet r d ids p.id = some p := by
  induction ns generalizing ps with
  | nil => simp at h; simp [h]
  | cons i ns ih =>
    rw [List.mapM_cons] at h
    cases first : packet r d ids i with
    | none => simp [first] at h
    | some p =>
      cases rest : ns.mapM (packet r d ids) with
      | none => simp [first, rest] at h
      | some ps' =>
        simp [first, rest] at h
        subst ps
        have ident : p.id = i := by
          obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp first
          exact eq ▸ rfl
        obtain ⟨order, every⟩ := ih rest
        refine ⟨by simp [ident, order], fun x mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact ident.symm ▸ first
        · exact every _ later

theorem projected (h : gather r d ids xs = some info) :
    info.families = xs.map Exchange.site ∧
    (info.packets.map Packet.id).Nodup ∧
    (∀ k, k ∈ info.packets.map Packet.id ↔ Pending r xs k) ∧
    ∀ p ∈ info.packets, ∃ vars, ids p.id = some vars ∧
      p.atoms = .emitted (Effects.returns d p.id vars) (Effects.operations d p.id) ∧
      p.sites = (sends r p.id).map Exchange.site := by
  cases found : (packetIds r xs).mapM (packet r d ids) with
  | none => simp [gather, found] at h
  | some ps =>
    simp [gather, found] at h
    subst info
    obtain ⟨order, every⟩ := mapped found
    refine ⟨rfl, order.symm ▸ packet_nodup, fun _ => order.symm ▸ packet_iff, ?_⟩
    intro p mem
    obtain ⟨v, val, eq⟩ := Option.map_eq_some_iff.mp (every p mem)
    refine ⟨v, val, ?_, ?_⟩
    · exact (congrArg Packet.atoms eq).symm
    · exact (congrArg Packet.sites eq).symm

theorem child_iff {k : Nat × Bool} :
    k ∈ children r xs ↔ (∃ e ∈ xs, k ∈ e.children) ∨
      ∃ i, Pending r xs i ∧ ∃ e ∈ sends r i, k ∈ e.children := by
  simp only [children, List.mem_append, List.mem_flatMap, packet_iff]

theorem extend (subset : ∀ i vs, ids i = some vs → other i = some vs)
    (h : gather r d ids xs = some info) : gather r d other xs = some info := by
  have lift (ns : List Nat) (ps : List Packet) (ok : ns.mapM (packet r d ids) = some ps) :
      ns.mapM (packet r d other) = some ps := by
    induction ns generalizing ps with
    | nil => exact ok
    | cons i ns ih =>
      rw [List.mapM_cons] at ok ⊢
      cases first : ids i with
      | none => simp [packet, first] at ok
      | some vs =>
        cases rest : ns.mapM (packet r d ids) with
        | none => simp [packet, first] at rest ok; simp [rest] at ok
        | some tail =>
          rw [rest] at ok
          rw [ih tail rest]
          simpa only [packet, first, subset i vs first] using ok
  cases found : (packetIds r xs).mapM (packet r d ids) with
  | none => simp [gather, found] at h
  | some ps => simpa only [gather, found, lift _ _ found] using h

end Yulang.UnifiedInference.SccProjection.Structural.Family
