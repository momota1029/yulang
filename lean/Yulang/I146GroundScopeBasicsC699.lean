import Yulang.I146HigherLedgerConservationC699

/-! Name support for symbolic ground-handler scopes. Operation names and
family centers are not private operation-local eigenvariables. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Declaration)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R)
open Yulang.I146.C698.Shared.Assembly.Ground
open Yulang.I146.C698.Shared.IR
open Yulang.I145.C696.Readback (typeSlots rowSlots codeSlots)
open Yulang.I145.C698.Alloc (ty_rename_names)
open Yulang.I145.C697.Emitter (eqTy_sound eqRow_sound)

def Below (num : Nat) : Name (Port n) → Prop
  | .param (.site j) => j < num
  | _ => True

def Safe (num : Nat) (xs : List (Name (Port n))) : Prop := ∀ j ∈ xs, Below num j
abbrev TV (num : Nat) (t : Value n) := Safe num (typeSlots t)
abbrev RV (num : Nat) (t : R n) := Safe num (rowSlots t)
abbrev CV (num : Nat) (t : Code n) := TV num t.ty ∧ RV num t.row
abbrev Env (num : Nat) (Γ : List (Code n)) := ∀ x ∈ Γ, CV num x

theorem safe_mono {a b : Nat} {xs : List (Name (Port n))} (incr : a ≤ b) (h : Safe a xs) :
    Safe b xs := by
  intro j hmem
  obtain p := h j hmem
  cases j with
  | operation _ | visible _ => trivial
  | param j =>
    cases j with
    | center _ | tail | argument => trivial
    | site j => exact Nat.lt_of_lt_of_le p incr

theorem code_mono {a b : Nat} {t : Code n} (incr : a ≤ b) (w : CV a t) : CV b t :=
  ⟨safe_mono incr w.1,safe_mono incr w.2⟩

theorem env_mono {a b : Nat} {Γ : List (Code n)} (incr : a ≤ b) (h : Env a Γ) : Env b Γ :=
  fun x m => code_mono incr (h x m)

theorem both_safe {a b : List (Name (Port n))} (l : Safe k a) (r : Safe k b) :
    Safe k (a++b) := fun j mem => (List.mem_append.mp mem).elim (l j) (r j)

theorem take_left {a b : List (Name (Port n))} (ls : Safe k (a++b)) : Safe k a :=
  fun x h => ls x (List.mem_append_left _ h)

theorem take_right {a b : List (Name (Port n))} (ls : Safe k (a++b)) : Safe k b :=
  fun x h => ls x (List.mem_append_right _ h)

theorem exact_nil (k : Nat) : Safe (n := n) k [] := fun _ h => by cases h

theorem safe_var (k : Nat) (j : Name (Port n)) (b : Below k j) : Safe k [j] :=
  fun _ h => (List.mem_singleton.mp h).symm ▸ b

theorem code_pure (h : TV k t) : CV k (CompTerm.pure t) := ⟨h,exact_nil _⟩

theorem env_cons {c : Code n} {xs : List (Code n)} (h : CV k c) (r : Env k xs) :
    Env k (c::xs) := fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ h) (r y)

theorem rows_bound (ar : Nat) (ks : List Nat) : RV ar (rows (n := n) ks) := by
  induction ks with
  | nil => exact exact_nil _
  | cons k ks ih => exact both_safe (safe_var _ _ trivial) ih

theorem joined_bound {a b : R n} (l : RV k a) (r : RV k b) : RV k (joined a b) := by
  unfold joined
  split
  · exact l
  · split
    · exact r
    · exact l
    · exact both_safe l r

theorem merged_bound {a b : Value n} (l : TV k a) (r : TV k b) : TV k (merged a b) := by
  unfold merged
  split
  · exact l
  · exact both_safe l r

theorem arrow_bound {a b : Value n} {r s : R n}
    (ah : TV k a) (rh : RV k r) (bh : TV k b) (sh : RV k s) :
    TV k (.arrow a r b s) := both_safe (both_safe (both_safe ah rh) bh) sh

theorem closed_renamed (k : Nat) (t : TyTerm α) (rename : α → Name (Port n))
    (all : ∀ a, Below k (rename a)) : TV k (t.rename rename) := by
  intro j m
  rw [ty_rename_names] at m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact all a

theorem external_bound (k : Nat) (entry : Yulang.I142.C677.External) : CV k (external (n := n) entry) :=
  ⟨closed_renamed k _ _ (fun a => a.elim),rows_bound k _⟩

theorem lifted_bound (k : Nat) {decl : Declaration Empty} (h : decl.locals = 0)
    (x : TyTerm (Empty ⊕ Fin decl.locals)) : TV k (liftType (n := n) h x) :=
  closed_renamed _ _ _ fun q => Sum.elim (fun a : Empty => a.elim)
    (fun i : Fin decl.locals => (Fin.elim0 (h ▸ i) : False).elim) q

theorem field_bounded (key : Nat) {t v : Value n} (l : TV k t)
    (h : Yulang.I146.C698.Shared.Assembly.findField key t = some v) : TV k v := by
  induction t generalizing v with
  | record tag val rest _ ih =>
    by_cases eq : key = tag
    · simp [Yulang.I146.C698.Shared.Assembly.findField,eq] at h
      subst v
      exact take_left l
    · simp [Yulang.I146.C698.Shared.Assembly.findField,eq] at h
      exact ih (take_right l) h
  | _ => cases h

theorem request_bound (d : Declaration Empty) {x q : Code n} (input : CV k x)
    (r : requestCode d x = some q) : CV k q := by
  unfold requestCode at r
  split at r
  · rename_i zero
    split at r
    · obtain rfl := Option.some.inj r.symm
      exact ⟨lifted_bound k zero _,joined_bound input.2 (rows_bound _ _)⟩
    · cases r
  · split at r
    · obtain rfl := Option.some.inj r.symm
      exact ⟨input.1,joined_bound input.2 (rows_bound _ _)⟩
    · cases r

theorem handler_bounds (d : Declaration Empty) {x v w : Code n} (input : CV k x)
    (r : handlerPorts d x k = some (v,w)) : CV (k+1) v ∧ CV (k+1) w := by
  have x' := code_mono (Nat.le_succ k) input
  by_cases zero : d.locals = 0
  · simp [handlerPorts,zero] at r
    obtain ⟨rfl,rfl⟩ := r
    exact ⟨code_pure (lifted_bound _ zero _),code_pure
      (arrow_bound (lifted_bound _ zero _) (exact_nil _) x'.1 x'.2)⟩
  · by_cases relay : Yulang.I146.C698.Shared.Assembly.Ground.relay d = true
    · simp [handlerPorts,zero,relay] at r
      obtain ⟨rfl,rfl⟩ := r
      have known : TV (k+1) (.var (.param (.site k)) : Value n) :=
        safe_var _ _ (Nat.lt_succ_self _)
      exact ⟨code_pure known,code_pure (arrow_bound known (exact_nil _) x'.1 x'.2)⟩
    · simp [handlerPorts,zero,relay] at r

theorem piece_subset (p : Piece α) (r : RowTerm (Name α))
    (h : p.read = some r) (a : Name α) (m : a ∈ rowSlots r) : a = p.atom := by
  cases p with
  | mk symbol masked =>
    cases symbol with
    | operation key =>
      by_cases mem : key ∈ masked
      · simp [Piece.read,mem] at h
        subst r
        cases m
      · simp [Piece.read,mem] at h
        subst r
        exact List.mem_singleton.mp m
    | visible key =>
      by_cases mem : key ∈ masked
      · simp [Piece.read,mem] at h
        subst r
        cases m
      · simp [Piece.read,mem] at h
        subst r
        exact List.mem_singleton.mp m
    | param key =>
      cases masked with
      | nil =>
        simp [Piece.read] at h
        subst r
        exact List.mem_singleton.mp m
      | cons _ _ => simp [Piece.read] at h

theorem render_pieces_subset (ps : List (Piece α)) (r : RowTerm (Name α)) (h : renderPieces ps = some r) :
    ∀ a ∈ rowSlots r, ∃ p ∈ ps, a = p.atom := by
  induction ps generalizing r with
  | nil =>
    cases h
    intro _ no
    cases no
  | cons p ps ih =>
    simp only [renderPieces,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,r₁,b,r₂,rfl⟩ := h
    intro j m
    rcases List.mem_append.mp m with l|r
    · exact ⟨p,List.mem_cons_self,piece_subset p a r₁ j l⟩
    · obtain ⟨q,h,eq⟩ := ih b r₂ j r
      exact ⟨q,List.mem_cons_of_mem _ h,eq⟩

theorem flat_roles_for_plain (r : RowTerm (Name α)) (p : Piece α)
    (m : p ∈ flatten (fromRowTerm r)) : p.atom ∈ rowSlots r := by
  induction r with
  | empty => cases m
  | var j =>
    obtain rfl := List.mem_singleton.mp m
    exact List.mem_cons_self
  | join a b ia ib =>
    exact (List.mem_append.mp m).elim (fun known => List.mem_append_left _ (ia known))
      (fun known => List.mem_append_right _ (ib known))

theorem residual_name_support (ks : List Nat) (a b : RowTerm (Name α))
    (r : render (.minus ks (fromRowTerm a)) = some b) (name : Name α) (mem : name ∈ rowSlots b) :
    name ∈ rowSlots a := by
  obtain ⟨p,wherep,rfl⟩ := render_pieces_subset _ _ r name mem
  obtain ⟨before,m,rfl⟩ := List.mem_map.mp wherep
  exact flat_roles_for_plain a before m

theorem subtract_bound (ks : List Nat) {a b : R n} (h : RV k a)
    (r : render (.minus ks (fromRowTerm a)) = some b) : RV k b :=
  fun p mem => h p (residual_name_support ks a b r p mem)

end Yulang.I146.C699.Local.GroundScope
