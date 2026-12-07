import Yulang.I143DiscardContinuation689

/-! A third authored arm shape at the same resolved family boundary.
A pure latent export is issued only for the actual nonresuming arm and
matched references. Old symbolic and literal-bound paths are delegated
unchanged. -/
namespace Yulang.I143.C689.PureArmEntry
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Sites)
open Common (Ty rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

def author (s : Sites) : Resolved 1 :=
  .lam (.handler .all s.handler (.request s.request (.lit .unit)) (.var 0) (.var 0))

def read : Resolved 1 → Option Sites
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.var 0)) => some ⟨r,h⟩
  | _ => none

theorem read_exact (t : Resolved 1) (a : Sites) : read t = some a ↔ t = author a := by
  constructor
  · intro h
    unfold read at h
    split at h
    · obtain rfl := Option.some.inj h
      rfl
    · contradiction
  · rintro rfl
    cases a
    rfl

structure Export (n : Nat) where
  active : SymbolicCenter.Ref n
  sites : Sites
  original : Resolved 1

def Export.numeric (a : Export n) (v : Fin n → Ty) : Computation :=
  DiscardContinuation.displayedPure (v a.active.center)

def inspect (i : Input n) : Option (Export n) :=
  match read i.ast with
  | none => none
  | some a => match i.table[a.request]?,i.table[a.handler]? with
    | some x,some y => if x = y then some ⟨x,a,i.ast⟩ else none
    | _,_ => none

def Authenticated (i : Input n) (a : Export n) : Prop :=
  i.ast = author a.sites ∧ a.original = i.ast ∧
  i.table[a.sites.request]? = some a.active ∧ i.table[a.sites.handler]? = some a.active

theorem inspect_exact (i : Input n) (a : Export n) :
    inspect i = some a ↔ Authenticated i a := by
  constructor
  · intro ok
    cases f : read i.ast with
    | none => simp [inspect,f] at ok
    | some site =>
      cases req : i.table[site.request]? with
      | none => simp [inspect,f,req] at ok
      | some x =>
        cases hand : i.table[site.handler]? with
        | none => simp [inspect,f,req,hand] at ok
        | some y =>
          by_cases eq : x = y
          · simp [inspect,f,req,hand,eq] at ok
            subst a
            exact ⟨(read_exact _ _).mp f,rfl,by simpa only [eq] using req,hand⟩
          · simp [inspect,f,req,hand,eq] at ok
  · intro ⟨form,origin,req,hand⟩
    have h := (read_exact _ _).mpr form
    simp only [inspect,h,req,hand]
    cases a
    simp_all

theorem row_really_empty (k : Nat) : DiscardContinuation.residual k k = rowEmpty := by
  funext p
  exact propext ⟨C680.FreeAxisFamily.residual_empty k p,False.elim⟩

theorem minimum_exact (k : Nat) (A : Ty) :
    DiscardContinuation.minimum k k A = DiscardContinuation.displayedPure A := by
  unfold DiscardContinuation.minimum DiscardContinuation.bodyMinimum DiscardContinuation.displayedPure
  change C679.LetEta.pure (Common.arrow _ _ _ (DiscardContinuation.residual k k)) = _
  rw [row_really_empty]

theorem exact_typing (i : Input n) (a : Export n) (found : inspect i = some a)
    (v : Fin n → Ty) (c : Computation) :
    Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed c ↔ Comp.le Common.model (a.numeric v) c := by
  obtain ⟨form,_,rq,hd⟩ := (inspect_exact i a).mp found
  rw [form,Export.numeric,← minimum_exact a.active.declaration]
  exact DiscardContinuation.lambda_exact _ _ _ _ _ _ _
    (SymbolicTyping.declarations_found i.table v _ _ rq)
    (SymbolicTyping.declarations_found i.table v _ _ hd) _

inductive Response (s n : Nat) where
  | pureArm : Export n → Response s n
  | prior : PendingInterval.Response s n → Response s n

def infer (i : Input n) : Response s n :=
  match inspect i with
  | some a => .pureArm a
  | none => .prior (PendingInterval.infer i)

theorem returned_exact (i : Input n) (a : Export n) :
    infer (s := s) i = .pureArm a ↔ inspect i = some a := by
  cases h : inspect i <;> simp only [infer,h,reduceCtorEq,Response.pureArm.injEq,Option.some.injEq]

theorem returned_scheme_exact (i : Input n) (a : Export n)
    (ret : infer (s := s) i = .pureArm a) (v : Fin n → Ty) (c : Computation) :
    Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed c ↔ Comp.le Common.model (a.numeric v) c :=
  exact_typing i a ((returned_exact i a).mp ret) v c

end Yulang.I143.C689.PureArmEntry
