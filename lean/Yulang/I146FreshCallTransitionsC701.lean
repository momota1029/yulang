import Yulang.I146FreshLedgerBasicsC701

namespace Yulang.I146.C701.Fresh

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call Build)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C698.Shared.Assembly.Higher (demand reserve declaredApply emitCall)
open Yulang.I146.C699.Local (Demand localKey finMeet localArrow owned withheld withheld_iff owned_iff)
open Yulang.I146.C699.Local.Higher (State Val newFormal allocate Well Ext addCall ClosePolicy closeFormal)
open Yulang.I146.C699.Local.GroundScope (CV TV Below Safe safe_mono safe_var exact_nil code_pure
  arrow_bound joined_bound code_mono take_left take_right)
open Yulang.I146.C701.Walk (CallPolicy retainedCall)
open Yulang.I146.C700.SelfDemand (classify)
open Yulang.I145.C696.Readback (typeSlots rowSlots)

def RootLedger (st : Build n) : Prop := ∀ q ∈ st.calls, CallBound st.next q

theorem root_step_ledger (st : Build n) (arg : Code n) (x : CV st.next arg)
    (history : RootLedger st) :
    RootLedger {st with next := st.next+1, calls := st.calls ++ [⟨arg,st.next⟩]} := by
  intro q seen
  rcases List.mem_append.mp seen with before|after
  · exact call_bound_mono (Nat.le_succ _) (history q before)
  · obtain rfl := List.mem_singleton.mp after
    exact ⟨Nat.lt_succ_self _,code_mono (Nat.le_succ _) x⟩

theorem local_step_ledger (st : State n) (arg : Code n) (j : Nat) (x : CV st.internal.next arg)
    (history : Ledger st) :
    Ledger ⟨{st.internal with next := st.internal.next+1},st.serial,st.pending,st.active,
      st.localDemands ++ [⟨.formal j,⟨arg,st.internal.next⟩⟩]⟩ := by
  constructor
  · intro q seen
    exact call_bound_mono (Nat.le_succ _) (history.1 q seen)
  · intro q seen
    rcases List.mem_append.mp seen with before|after
    · exact call_bound_mono (Nat.le_succ _) (history.2 q before)
    · obtain rfl := List.mem_singleton.mp after
      exact ⟨Nat.lt_succ_self _,code_mono (Nat.le_succ _) x⟩

theorem allocated_result_bound (k : Nat) (f : Code n) (prior : CV k f) :
    CV (k+1) (⟨.var (localKey k),joined f.row (.var (localKey k))⟩ : Code n) :=
  ⟨safe_var _ _ (Nat.lt_succ_self _),
    joined_bound (safe_mono (Nat.le_succ _) prior.2) (safe_var _ _ (Nat.lt_succ_self _))⟩

theorem declared_result_bound {k : Nat} (f x q : Code n) (good : CV k f)
    (ran : declaredApply f x = some q) : CV k q := by
  unfold declaredApply at ran
  split at ran
  · rename_i a ar b br eq
    split at ran
    · obtain rfl := Option.some.inj ran.symm
      have slots := good.1
      rw [eq] at slots
      have all : Safe k ((typeSlots a ++ rowSlots ar ++ typeSlots b) ++ rowSlots br) := slots
      have codomain : TV k b := take_right (take_left all)
      have brOnly := take_right all
      exact ⟨codomain,joined_bound good.2 brOnly⟩
    · cases ran
  · cases ran

theorem emit_call_scope (f x out : Code n) (a b : Build n)
    (F : CV a.next f) (X : CV a.next x) (L : RootLedger a)
    (ran : emitCall f x a = some (out,b)) :
    a.next ≤ b.next ∧ RootLedger b ∧ CV b.next out := by
  unfold emitCall at ran
  split at ran
  · simp only [reserve] at ran
    split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨Nat.le_succ _,root_step_ledger _ _ X L,allocated_result_bound _ _ F⟩
    · cases ran
  · cases q : declaredApply f x with
    | none => simp [q] at ran
    | some returned =>
      simp [q] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨Nat.le_refl _,L,declared_result_bound _ _ _ F q⟩

def ScopedCall (call : CallPolicy n) : Prop :=
  ∀ f x a b out, CV a.internal.next f → CV a.internal.next x → Ledger a →
    call f x a = some (out,b) → Ledger b ∧ CV b.internal.next out

theorem old_call_scope : ScopedCall (addCall (n := n)) := by
  intro f x a b out F X L ran
  unfold addCall at ran
  split at ran
  · split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨local_step_ledger _ _ _ X L,allocated_result_bound _ _ F⟩
    · cases ran
  · cases did : emitCall f x a.internal with
    | none => simp [did] at ran
    | some result =>
      obtain ⟨g,st⟩ := result
      simp [did] at ran
      obtain ⟨rfl,rfl⟩ := ran
      obtain ⟨size,root,returned⟩ := emit_call_scope _ _ _ _ _ F X L.1 did
      exact ⟨⟨root,fun d seen => call_bound_mono size (L.2 d seen)⟩,returned⟩

theorem retained_call_scope : ScopedCall (retainedCall (n := n)) := by
  intro f x a b out F X L ran
  unfold retainedCall at ran
  split at ran
  · cases fit : classify x with
    | none => simp [fit,bind] at ran
    | some kind =>
      simp only [fit,bind,Option.bind_some,Option.pure_def] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨⟨root_step_ledger _ _ X L.1,fun q m => call_bound_mono (Nat.le_succ _) (L.2 q m)⟩,
        allocated_result_bound _ _ F⟩
  · exact old_call_scope _ _ _ _ _ F X L ran

theorem material_type_stays_scoped (slot k : Nat) (here : List (Call n)) (body code : Code n)
    (fresh : slot < k) (h : ∀ q ∈ here, CallBound k q) (B : CV k body)
    (ran : localArrow slot here body = some code) : CV k code := by
  unfold localArrow at ran
  split at ran
  · obtain rfl := Option.some.inj ran.symm
    exact code_pure (arrow_bound (safe_var _ _ fresh) (safe_var _ _ fresh) B.1 B.2)
  · simp only at ran
    split at ran
    · obtain rfl := Option.some.inj ran.symm
      exact code_pure (arrow_bound (meet_bounded _ _ h) (safe_var _ _ fresh) B.1 B.2)
    · cases ran

def ScopedClose (policy : ClosePolicy n) : Prop :=
  ∀ slot k here body code, slot < k → (∀ q ∈ here, CallBound k q) →
    CV k body → policy slot here body = some code → CV k code

theorem local_arrow_scoped : ScopedClose (localArrow (n := n)) := material_type_stays_scoped

theorem formal_closing_scoped (policy : ClosePolicy n) (bounded : ScopedClose policy)
    (slot ticket : Nat) (body code : Code n) (a b : State n) (inScope : CV a.internal.next body)
    (ledger : Ledger a) (well : Well a) (ran : closeFormal policy slot ticket body a = some (code,b)) :
    Ledger b ∧ CV b.internal.next code := by
  cases active : a.active with
  | nil => simp [closeFormal,active] at ran
  | cons j js =>
    by_cases eq : j = slot
    · subst j
      cases h : policy slot (owned slot a.localDemands) body with
      | none => simp [closeFormal,active,h] at ran
      | some q =>
        simp [closeFormal,active,h] at ran
        obtain ⟨_,rfl,rfl⟩ := ran
        have mark : slot ∈ a.active := by rw [active]; exact List.mem_cons_self
        exact ⟨⟨ledger.1,fun d m => ledger.2 d ((withheld_iff _ _ _).mp m).1⟩,
          bounded slot _ _ _ _ (well.1 _ mark) (fun c m => by
            obtain ⟨d,old,_,rfl⟩ := (owned_iff _ _ _).mp m
            exact ledger.2 d old) inScope h⟩
    · simp [closeFormal,active,eq] at ran

end Yulang.I146.C701.Fresh
