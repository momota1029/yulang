import Yulang.WindowScriptWitness

/-!
# A Script offer before masks are composed

This projection begins with surviving delimiter entries. Reconstruct each
entry's grant at emission and the independent list of positioned denials.
`expose` supplies an already fixed gate without a coordinate. `suspend`
takes one positioned meet for frames installed in that scope. `window`
uses every crossing of the original callback together with the live and
installed scopes, before the remaining grants are intersected.

The base grant and each unpositioned gate are necessary. Paying a debt
cannot make a permanently disallowed parent available. For the ordinary
zero input the Boolean projection is exact, including duplicate scopes,
different grants, and multiple offers at one owner.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Offers

open WindowPermissions (Grant History Entry kept compose)
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark)
open Directed (Occurrence raw)
open Origins (Source)
open Weights (ledger)

inductive Layer where
  | expose (g : Grant)
  | suspend (step : Entry)
  | window (live : List Nat) (history : History)

structure Track where
  base : Grant
  installed : List Nat
  layers : List Layer

def Layer.act (installed : List Nat) (old : Grant) : Layer → Grant
  | .expose g => old.meet g
  | .suspend (i,g) => if installed.contains i then old.meet g else old
  | .window live hs => compose live installed hs old

def Layer.permit (g : Grant) : Layer → Grant
  | .expose h => g.meet h
  | _ => g

def Layer.crosses (installed : List Nat) : Layer → History
  | .expose _ => []
  | .suspend p => if installed.contains p.1 then [p] else []
  | .window live hs => kept live installed hs

def Track.reduced (t : Track) := t.layers.foldl (Layer.act t.installed) t.base
def Track.authority (t : Track) := t.layers.foldl Layer.permit t.base
def Track.history (t : Track) := t.layers.flatMap (Layer.crosses t.installed)

theorem composed (live installed : List Nat) (h : History) (g : Grant) (p : Nat) :
    (compose live installed h g).allows p =
      (g.allows p && (kept live installed h).all fun e => e.2.allows p) := by
  rw [WindowPermissions.compose_fold]
  generalize kept live installed h = xs
  induction xs generalizing g with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,Grant.meet_allows,List.all_cons,Bool.and_assoc]

theorem Layer.exact (installed : List Nat) (g : Grant) (layer : Layer) (p : Nat) :
    (layer.act installed g).allows p =
      ((layer.permit g).allows p && (layer.crosses installed).all fun e => e.2.allows p) := by
  cases layer with
  | expose _ => simp [act,permit,crosses]
  | suspend step =>
    obtain ⟨i,a⟩ := step
    cases h : installed.contains i <;>
      simp only [act,permit,crosses,h,↓reduceIte,List.all_cons,List.all_nil,
        Bool.false_eq_true,Grant.meet_allows,Bool.and_true]
  | window live hs => exact composed live installed hs g p

theorem Track.meet (t : Track) (p : Nat) :
    t.reduced.allows p = (t.authority.allows p && t.history.all fun e => e.2.allows p) := by
  obtain ⟨g,scopes,xs⟩ := t
  unfold Track.reduced Track.authority Track.history
  suffices all : ∀ (gs : List Layer) (a b : Grant) (flag : Bool),
      a.allows p = (b.allows p && flag) →
      (gs.foldl (Layer.act scopes) a).allows p =
        ((gs.foldl Layer.permit b).allows p && flag &&
          (gs.flatMap (Layer.crosses scopes)).all fun e => e.2.allows p) by
    simpa using all xs g g true (by simp)
  intro gs
  induction gs with
  | nil => intro a b flag h; simpa using h
  | cons x xs ih =>
    intro a b flag h
    have gate : (x.permit a).allows p = ((x.permit b).allows p && flag) := by
      cases x <;> simp only [Layer.permit,Grant.meet_allows,h,Bool.and_assoc,
        Bool.and_comm]
    simp only [List.foldl_cons,List.flatMap_cons,List.all_append]
    rw [ih _ (x.permit b) (flag && (x.crosses scopes).all fun e => e.2.allows p)]
    · simp only [Bool.and_assoc]
    · simp only [Layer.exact,gate,Bool.and_assoc]

theorem outside (xs : History) : kept [] [] xs = xs := by
  simp [kept,RustVisibility.keep,RustVisibility.Guard.eval]

variable {n : Nat} (coord : Nat → Fin n)

def Track.ready (t : Track) (o : Occurrence n Nat) : Prop :=
  WindowPermissions.eligible coord [] [] t.history t.authority o

theorem Track.raw_eq (t : Track) (p : Nat) :
    t.reduced.allows p = true ↔ t.ready coord (raw p) := by
  rw [Track.ready,← WindowPermissions.fresh,composed,t.meet,outside]

theorem Track.at_source (g : Grant) (live installed : List Nat) (hs : History)
    (o : Occurrence n Nat) :
    Track.ready coord ⟨g,installed,[.window live hs]⟩ o ↔
      WindowPermissions.eligible coord live installed hs g o := by
  simp only [Track.ready,Track.authority,Track.history,Layer.permit,Layer.crosses,
    List.flatMap_cons,List.flatMap_nil,List.foldl_cons,List.foldl_nil,List.append_nil,
    WindowPermissions.signed,WindowPermissions.denials,outside]

/-- The initial scanner can reuse the very same debt representation.
Its grant test is separate from the coordinate update. -/
def Track.enabled (owner : Nat) (t : Track) (m : Mark n Nat) : Bool :=
  let xs := ledger owner [] [] t.history m.key
  t.authority.allows m.key &&
    ((Weights.Debt.seed coord m xs).atOwner owner).visible

theorem Track.signed {m : Mark n Nat} (live : m.live) (owner : Nat) (t : Track) :
    t.enabled coord owner m = true ↔ t.ready coord m.read := by
  let xs := ledger owner [] [] t.history m.key
  have h := Weights.Debt.supplied coord live xs
  have eq : ((Weights.Debt.seed coord m xs).atOwner owner).visible =
      (Weights.seed coord m xs).openAt owner := by
    rw [h.row,Weights.Store.openAt,Weights.seed_at,Weights.seed_start,
      Weights.Debt.visible_eq (Script.arrive coord live _)]
    have key := congrArg Directed.Occurrence.key
      (Script.inwards coord m (Weights.reasons xs owner))
    exact congrArg (Script.advance coord m (Weights.reasons xs owner)).catches
      (key.trans (SignedHandler.cross_key ..))
  dsimp only [Track.enabled,Track.ready]
  rw [eq,Bool.and_eq_true,Weights.visible coord live (Weights.seeded coord m xs),
    WindowPermissions.signed]
  dsimp only [xs]
  rw [Weights.ledger_at]
  rfl

/-- A request can expose several distinct installations at the same
owner. Keep source order and duplicate entries through projection. -/
structure Before where
  offers : List (Nat × Track)
  candidates : List (Nat × Nat × Track)

def Before.project (b : Before) (src : Source) : Source :=
  { src with
    offers := b.offers.map fun e => (e.1,e.2.reduced.mask)
    slots := b.candidates.map fun e => (e.1,e.2.1,e.2.2.reduced.mask) }

def Before.enabled (b : Before) (m : Mark n Nat) (owner : Nat) :=
  b.offers.any fun e => e.1 == owner && e.2.enabled coord owner m

theorem Before.signed {m : Mark n Nat} (live : m.live) (b : Before) (i : Nat) :
    b.enabled coord m i = true ↔ ∃ t, (i,t) ∈ b.offers ∧ t.ready coord m.read := by
  simp [enabled,List.any_eq_true,Track.signed coord live]
  exact ⟨fun ⟨_,t,h,rfl,ok⟩ => ⟨t,h,ok⟩, fun ⟨t,h,ok⟩ => ⟨i,t,h,rfl,ok⟩⟩

theorem Before.allows (b : Before) (src : Source) (i : Nat) :
    (b.project src).accepts i = true ↔
      ∃ t, (i,t) ∈ b.offers ∧ t.ready coord (raw src.parent) := by
  simp [Before.project,Origins.Source.accepts,List.any_eq_true,← Track.raw_eq,Grant.allows]
  exact ⟨fun ⟨_,t,h,rfl,ok⟩ => ⟨t,h,ok⟩, fun ⟨t,h,ok⟩ => ⟨i,t,h,rfl,ok⟩⟩

theorem Before.slots (b : Before) (src : Source) (i j p : Nat) :
    (i,j,p) ∈ (b.project src).selected ↔
      p = src.parent ∧ ∃ t, (i,j,t) ∈ b.candidates ∧ t.ready coord (raw src.parent) := by
  rw [Origins.selected_iff]
  simp [Before.project,← Track.raw_eq,Grant.allows]
  intro _
  exact ⟨fun ⟨_,⟨_,_,t,mem,rfl,rfl,rfl⟩,ok⟩ => ⟨t,mem,ok⟩,
    fun ⟨t,mem,ok⟩ => ⟨_,⟨i,j,t,mem,rfl,rfl,rfl⟩,ok⟩⟩

/-- Three *surviving* entries reduce to the identical Only [] grant.
Paying one lexical debt opens precisely the first. Unlike Hidden, the
empty parent list survives the frame filter. -/
theorem indistinguishable (i key : Nat) :
    let one : Track := ⟨.glob,[],[.window [] [(i,.only [])]]⟩
    let two : Track := ⟨.glob,[],[.window [] [(i,.only []),(i,.only [])]]⟩
    let no : Track := ⟨.only [],[],[]⟩
    let o := Directed.release (coord i) Directed.allowNone (raw key)
    one.reduced = .only [] ∧ one.reduced = two.reduced ∧ one.reduced = no.reduced ∧
      one.ready coord o ∧ ¬two.ready coord o ∧ ¬no.ready coord o := by
  intro one two no o
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · change true = true ∧ Directed.Capturable [key]
      (Directed.protect (coord i) Directed.allowNone o)
    rw [show Directed.protect (coord i) Directed.allowNone o = raw key by simp [o]]
    exact ⟨rfl,List.mem_singleton_self _,fun _ => rfl⟩
  · intro h
    have bad := h.2.2 (coord i)
    change (Directed.protect (coord i) Directed.allowNone
      (Directed.protect (coord i) Directed.allowNone o)).weights (coord i) = 0 at bad
    rw [show Directed.protect (coord i) Directed.allowNone o = raw key by simp [o]] at bad
    simp [Directed.protect,Directed.shift,Directed.allowNone,raw] at bad
  · exact fun h => Bool.false_ne_true h.1

/-- Even with the whole Source, its actual owner address and the
*exact* incoming debt, the original facts cannot be recovered. -/
theorem inadequate (src : Source) (i owner : Nat) :
    ¬∃ classify : Source → Occurrence n Nat → Prop, ∀ (t : Track) (o : Occurrence n Nat),
      o.key = src.parent → t.reduced ≠ .hidden →
      (classify (Before.project ⟨[(owner,t)],[]⟩ src) o ↔ t.ready coord o) := by
  rintro ⟨classify,correct⟩
  let one : Track := ⟨.glob,[],[.window [] [(i,.only [])]]⟩
  let two : Track := ⟨.glob,[],[.window [] [(i,.only []),(i,.only [])]]⟩
  let o := Directed.release (coord i) Directed.allowNone (raw src.parent)
  obtain ⟨_,_,_,yes,no,_⟩ := indistinguishable coord i src.parent
  have survives : Grant.only [] ≠ .hidden := by decide
  exact no ((correct two o rfl survives).mp ((correct one o rfl survives).mpr yes))

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Offers
