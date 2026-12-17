import Yulang.StructuralRead
import Yulang.SccMeasuredRead

/-! Replay a batch of actual Boundary::read returns, grouped by solved
port view. Each call tree sees one immutable name environment. The
scalar and row queries each refer to their original source slots. A successful
check yields the original judgment and the fast projection at every
reported signed port, including calls made while reading families. -/
namespace Yulang.UnifiedInference.SccProjection.Structural.Replay

open Region (Lower)

structure Sample where
  scalars : List (Measured.Query × Lower)
  rows : List Measured.Query
  results : List (Key × Ty)

def Sample.entries (s : Sample) := (s.scalars.head?.map fun r => r.1.entries).getD []

def Sample.keys (s : Sample) := s.results.map Prod.fst

private def Sample.leaves (s : Sample) : Lookup :=
  fun i => (s.scalars.find? (fun r => r.1.source == i)).map (fun r => (r.1.result, r.2))

private def Sample.rowIds (s : Sample) : Effects.Ids :=
  fun i => (s.rows.find? (fun r => r.source == i)).map Measured.Query.result

private def earlier (g : View) : List Key → Bool
  | [] => true
  | k :: ks =>
    match rule g k with
    | none => false
    | some r => r.children.all ks.contains && earlier g ks

private def Sample.test (base : Base) (s : Sample) : Bool :=
  let g : View := ⟨base, s.rowIds⟩
  let memo := evaluate g s.leaves s.keys
  s.scalars.all (fun r => r.1.entries == s.entries) &&
    s.rows.all (fun r => r.entries == base.effects.entries) &&
    earlier g s.keys.reverse &&
    s.results.all (fun (k,y) => decide (lookup memo k = some y))

def check (t : Trace) (a : Array Lower) (rows : Trace) (g : Base) (samples : List Sample) : Bool :=
  Measured.checkValues t a (samples.flatMap Sample.scalars) &&
    Measured.checkRows rows (samples.flatMap Sample.rows) &&
    g.ports.count == t.before.size && samples.all (Sample.test g)

variable {g : Base} {t rows : Trace} {a : Array Lower} {s : Sample}

private theorem planned {old new : Effects.Ids} (ks : List Key) (ok : earlier ⟨g,old⟩ ks)
    (subset : ∀ i ids, old i = some ids → new i = some ids) : Postorder ⟨g,new⟩ ks.reverse := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    rw [earlier] at ok
    cases shape : rule ⟨g,old⟩ k with
    | none => simp [shape] at ok
    | some r =>
      rw [shape] at ok
      obtain ⟨covered, done⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.reverse_cons]
      refine (ih done).add ?_
      intro q other c mem
      cases Option.some.inj ((rule_rows subset shape).symm.trans other)
      exact List.mem_reverse.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp covered c mem))

private theorem leaf_agrees
    (sources : ∀ r ∈ s.scalars, r.1.entries = s.entries)
    (values : ∀ r ∈ s.scalars, ∃ h : Measured.Scalar t a r.1 r.2,
      (r.1.result, r.2) = Region.original t r.1.entries a ⟨r.1.source, h.source⟩)
    (i : Nat) (answer : Answer) (found : s.leaves i = some answer) :
    original t s.entries a i = some answer ∧ fast t s.entries a i = some answer := by
  unfold Sample.leaves at found
  cases entry : s.scalars.find? (fun r => r.1.source == i) with
  | none => simp [entry] at found
  | some r =>
    rw [entry] at found
    cases Option.some.inj found
    have mem := List.mem_of_find?_eq_some entry
    have site : (r.1.source == i) = true :=
      List.find?_some (p := fun r : Measured.Query × Lower => r.1.source == i) entry
    rw [beq_iff_eq] at site
    obtain ⟨checked, old⟩ := values r mem
    rw [← sources r mem, ← site]
    simp only [original, fast, checked.source, ↓reduceDIte, ← old, ← checked.stored, true_and]

private theorem row_agrees
    (sources : ∀ r ∈ s.rows, r.entries = g.effects.entries)
    (reads : ∀ r ∈ s.rows, Measured.Read rows r ∧ r.result = Measured.originalIds rows r)
    (i : Nat) (ids : List Nat) (found : s.rowIds i = some ids) :
    Effects.original rows.before g.effects i = some ids ∧
      Effects.fast rows g.effects i = some ids := by
  unfold Sample.rowIds at found
  cases entry : s.rows.find? (fun r => r.source == i) with
  | none => simp [entry] at found
  | some r =>
    rw [entry] at found
    cases Option.some.inj found
    have mem := List.mem_of_find?_eq_some entry
    have site : (r.source == i) = true :=
      List.find?_some (p := fun r : Measured.Query => r.source == i) entry
    obtain ⟨checked, old⟩ := reads r mem
    rw [← beq_iff_eq.mp site]
    simp only [Effects.original, Effects.fast, ← sources r mem, checked.source, ↓reduceIte,
      ← checked.answer, ↓reduceDIte, and_true, Option.some.injEq]
    exact old.symm

/-- Both sides determine exactly the observed tree, including arrow
permissions and row-variable IDs. The measured traversals also check
original reachability for registrations outside either seed set. -/
structure Exact (t : Trace) (a : Array Lower) (rows : Trace) (g : Base) (s : Sample) : Prop where
  order : Postorder ⟨g, Effects.original rows.before g.effects⟩ s.keys
  reference : ∀ p ∈ s.results, ∀ y, Judgment ⟨g, Effects.original rows.before g.effects⟩
    t s.entries a p.1 y ↔ y = p.2
  projected : ∀ p ∈ s.results, lookup (evaluate ⟨g, Effects.fast rows g.effects⟩
    (fast t s.entries a) s.keys) p.1 = some p.2

theorem checked {samples : List Sample} (ok : check t a rows g samples) :
    Local.check t ∧ Local.check rows ∧ g.ports.count = t.before.size ∧
      ∀ s ∈ samples, Exact t a rows g s := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨values, queries⟩, count⟩, tests⟩ := ok
  obtain ⟨valid, _, _, evidence⟩ := Measured.values values
  obtain ⟨rok, reads⟩ := Measured.rows queries
  refine ⟨valid, rok, count, ?_⟩
  intro s m
  have sample := tests s m
  simp only [Sample.test, Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at sample
  obtain ⟨⟨⟨same, registrations⟩, order⟩, results⟩ := sample
  have leaves := leaf_agrees same (t := t) (a := a)
    (fun r hit => evidence r (List.mem_flatMap.mpr ⟨s, m, hit⟩))
  have ids := row_agrees registrations (rows := rows)
    (fun r hit => reads r (List.mem_flatMap.mpr ⟨s, m, hit⟩))
  have raw := fun i xs h => (ids i xs h).1
  have stored := fun i xs h => (ids i xs h).2
  refine ⟨by simpa using planned _ order raw, ?_, ?_⟩
  · intro p hit y
    have observed := sound s.keys (results p hit)
    have typed := (observed.withRows raw).mono (fun i b h => (leaves i b h).1)
    exact ⟨fun d => unique d typed, fun eq => eq.symm ▸ typed⟩
  · intro p hit
    have observed := sound s.keys (results p hit)
    exact complete (by simpa using planned _ order stored) (List.mem_map_of_mem hit)
      ((observed.withRows stored).mono (fun i b h => (leaves i b h).2))

section Regression

/- Two different parameters originate in the same SCC. Only 1 forwards.
The handlers at 0 and 1 intercept the operation of 4, while a separate concrete
emission reaches 2. Mistaking a representative for an original name,
ignoring a local permission or skipping an erasure must fail. -/
open Yulang.UnifiedInference.SccProjection.Structural.Effects

private def limited : Grant := (some [21], [9], [(21,1),(21,2)])
private def allowed : Data :=
  ⟨[(1,6)], [(6,[4,1])], [(4,limited),(1,(none,[],[]))], [(4,(none,[],[]))],
   [(1,[0,3])], [(2,[(21,1)])], [(2,[1])], [(4,[0,1]),(0,[2]),(1,[2,4])],
   [(0,21,1),(0,28,1),(1,21,1)], [], [1,4]⟩

private def testRead (r : Arrow) : Bool :=
  let values : Trace := ⟨#[[],[],[]], [], #[0,1,2], #[[],[],[]]⟩
  let rows : Trace := ⟨#[[4],[4],[1,0],[],[1],[],[]], [1,4], #[1,1,2,3,1,5,6],
    #[[],[],[1],[],[],[],[]]⟩
  let base : Base := ⟨⟨3, [(0,1,2,2)], [], [], [], [], [], [], [], []⟩,
    [], [], [(1,8)], [], [], [], [], [], [], [], [], allowed, ⟨[],[],[],[]⟩⟩
  let x := Ty.node (.input 8 none) []
  let y := Ty.node (.output [] Lower.empty) []
  check values (Array.replicate 3 Lower.empty) rows base
    [⟨[(⟨2, [], [2], [], [], true⟩, Lower.empty)],
      [⟨2, [(1,1,1),(4,1,4)], [2,1], [], [1,4], true⟩],
      [((1,false),x), ((2,true),y), ((0,true),.node (.arrow r ⟨[],[]⟩) [x,y])]⟩]

private def expected : Arrow := ⟨[(4,limited),(1,(none,[],[]))], true,
  .emitted [(1,true,[]),(4,false,[(21,1)])] [(21,1)]⟩

example : testRead expected = true := by decide +kernel
example : testRead {expected with arguments := [(4,(none,[],[])),(1,(none,[],[]))]} = false := by
  decide +kernel
example : testRead {expected with result := .emitted [(1,true,[])] [(21,1)]} = false := by
  decide +kernel
example : testRead {expected with result := .emitted [(1,true,[]),(4,false,[])] [(21,1)]} = false := by
  decide +kernel
example : testRead {expected with result := .emitted [(1,false,[]),(4,false,[(21,1)])] [(21,1)]} =
    false := by decide +kernel
example : testRead {expected with result := .emitted [(1,true,[]),(4,false,[(21,1)])] []} =
    false := by decide +kernel
example : arrow allowed (fun _ => none) 3 1 true false ≠
    some ⟨[],false,.imported 1 (none,[],[]) [0]⟩ := by decide +kernel

/- The same callback row is passed in two positions. The nested request
leads back to the first row. A consumed sibling contributes its value
slots, but its callback must not escape. -/
open Yulang.UnifiedInference.SccProjection.Structural.Family

private def send : Exchange :=
  ⟨1, 2, (4,0), none, false, some (0,3), some (0,4), [(1,0),(1,0)]⟩
private def nested : Exchange :=
  ⟨2, 1, (5,1), none, false, none, none, [(0,7)]⟩
private def ignored := {nested with callbacks := [(0,13)]}
private def routes : Routes :=
  ⟨[send,nested,ignored], [send], [(0,[(1,false)]),(7,[(0,false),(2,true)])], [(2,[0])]⟩
private def sendsAtSeven := sites routes allowed 1 7 true

example : packetIds routes sendsAtSeven = [0,7] := by decide +kernel
example : 13 ∉ packetIds routes sendsAtSeven := by decide +kernel
example : packetIds routes (sites routes allowed 1 2 false) = [] := by decide +kernel
example : children routes (sites routes allowed 1 2 false) = [(3,false),(4,true)] := by
  decide +kernel
example : children routes sendsAtSeven = [(3,true),(4,false),(3,true),(4,false)] := by
  decide +kernel
example : (gather routes allowed (fun i => if i = 7 then none else some []) sendsAtSeven).isSome =
    false := by decide +kernel
example : (gather routes allowed (fun _ => some []) sendsAtSeven).map
    (fun q => q.packets.map Packet.id) = some [0,7] := by decide +kernel

/- A complete signed read. Replacing an encoded packet by one with
the same shape but another row, or changing the polarity of a reply,
must fail the very checker used for Rust observations. -/
private def emptyTrace (n : Nat) : Trace :=
  ⟨Array.replicate n [], [], (List.range n).toArray, Array.replicate n []⟩

private def echoPacket (packets : List Packet) (reply : Ty) : Bool :=
  let d : Effects.Data := ⟨[],[],[],[],[],[],[],[],[],[],[]⟩
  let base : Base := ⟨⟨5, [(0,1,2,7)], [], [], [], [], [], [], [], []⟩,
    [], [], [], [], [], [], [], [], [], [], [], d, routes⟩
  let slot := Ty.node (.output [] Lower.empty) []
  let input := Ty.node (.input 1 none) []
  let expectedReply := Ty.node (.input 4 none) []
  let sites := [send.site, {ignored.site with consumed := true}]
  let ty := Ty.node (.arrow ⟨[],false,.emitted [] []⟩ ⟨sites,packets⟩)
    [input,slot,slot,reply,slot,reply]
  check (emptyTrace 5) (Array.replicate 5 Lower.empty) (emptyTrace 8) base
    [⟨[(⟨2, [], [2], [], [], true⟩, Lower.empty), (⟨3, [], [3], [], [], true⟩, Lower.empty)],
      [⟨7, [], [7], [], [], true⟩, ⟨0, [], [0], [], [], true⟩],
      [((3,true),slot), ((4,false),expectedReply), ((1,false),input), ((2,true),slot),
       ((0,true),ty)]⟩]

private def firstPacket : Packet := ⟨0, .emitted [] [], [nested.site]⟩
private def lastPacket : Packet :=
  ⟨7, .emitted [] [], [send.site, {ignored.site with consumed := true}]⟩

example : echoPacket [firstPacket,lastPacket] (.node (.input 4 none) []) = true := by
  decide +kernel
example : echoPacket [firstPacket,{lastPacket with id := 13}] (.node (.input 4 none) []) =
    false := by decide +kernel
example : echoPacket [firstPacket,lastPacket] (.node (.output [] Lower.empty) []) =
    false := by decide +kernel
example : echoPacket [firstPacket,{lastPacket with atoms := .emitted [] [(5,1)]}]
    (.node (.input 4 none) []) = false := by decide +kernel

end Regression

end Yulang.UnifiedInference.SccProjection.Structural.Replay
