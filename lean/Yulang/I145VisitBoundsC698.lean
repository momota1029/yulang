import Yulang.I145ConstructorBoundsC698

/-! Every successful result of the actual C697 traversal satisfies lexical
allocation, including a captured let's stored frame and all constraints.
Success here does not imply that any remaining type obligation is solved. -/
namespace Yulang.I145.C698.Alloc

open Core.PresenceGeneration
open Yulang.I145.C697.Emitter
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Named (minus)

theorem public_minus_bounded {k : Nat} (handled : List Nat) (r out : Row n)
    (bounds : WR k r) (ran : minus handled r = some out) : WR k out := by
  induction r generalizing out with
  | empty => cases ran; exact names_nil _
  | var name =>
    cases name with
    | parameter _ => cases ran
    | operation key =>
      simp only [minus] at ran
      obtain rfl := Option.some.inj ran.symm
      by_cases h : key ∈ handled
      · simp only [ite_eq_left h]
        exact names_nil k
      · simp only [ite_eq_right h]
        exact bounds
  | join x y hx hy =>
    cases l : minus handled x with
    | none => simp [minus,l] at ran
    | some a =>
      cases m : minus handled y with
      | none => simp [minus,l,m] at ran
      | some b =>
        simp [minus,l,m] at ran
        obtain rfl := ran
        have parts := (names_append _ (rowSlots x) (rowSlots y)).mp bounds
        exact (names_append _ _ _).mpr ⟨hx _ parts.1 l,hy _ parts.2 m⟩

theorem handler_bounds {k : Nat} {table : Table n} {perm : CommonEffectRequestGeneration.Permission}
    {op : Nat} {x : Step n} {env : List (Saved n)} {rest : Row n}
    (before : WS k x) (ran : handler table perm op x = some (env,rest)) :
    SafeEnv k env ∧ WR k rest := by
  cases lookupHit : table[op]? with
  | none => simp [handler,lookup,lookupHit] at ran
  | some dec =>
    by_cases allowed : perm.allows dec.declaration = true
    · cases reduced : minus [dec.declaration] x.code.row with
      | none => simp [handler,lookup,lookupHit,allowed,reduced] at ran
      | some r =>
        have eq : some ([Saved.mono (.pure (.base .unit)),
            .mono (.pure (.arrow (.var (centerName dec.center)) .empty x.code.ty x.code.row))],r) =
              some (env,rest) := by
          simpa [handler,lookup,lookupHit,allowed,reduced] using ran
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
        refine ⟨consEnv (pureBounds (names_nil k)) (consEnv ?_ (fun _ m => by cases m)),
          public_minus_bounded _ _ _ before.1.2 reduced⟩
        exact pureBounds (arrow_bounds (pureBounds ((names_single k (centerName dec.center)).mpr trivial)) before.1)
    · simp [handler,lookup,lookupHit,allowed] at ran

theorem appendEnv {k : Nat} {a b : List (Saved n)} (ha : SafeEnv k a) (hb : SafeEnv k b) :
    SafeEnv k (a++b) := fun x mem => (List.mem_append.mp mem).elim (ha x) (hb x)

theorem visited_bound (table : Table n) (t : Resolved s)
    (env : List (Saved n)) (next last : Nat) (result : Step n)
    (safe : SafeEnv next env) (ran : visit table env t next = some (result,last)) :
    next ≤ last ∧ WS last result := by
  induction t generalizing env next last result with
  | var j =>
    cases hit : env[j]? with
    | none => simp [visit,hit] at ran
    | some saved =>
      have eq : some (use saved next) = some (result,last) := by simpa [visit,hit] using ran
      have e := Option.some.inj eq
      simpa only [e] using use_consistent next saved (safe saved (List.mem_of_getElem? hit))
  | lit b =>
    simp [visit] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨Nat.le_refl _,step_pure (names_nil _)⟩
  | emptyRecord =>
    simp [visit] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨Nat.le_refl _,step_pure (names_nil _)⟩
  | boundary b a ha => cases ran
  | lam b hb =>
    cases p : visit table (.mono (.var (localName next)) :: env) b (next+1) with
    | none => simp [visit,p] at ran
    | some found =>
      obtain ⟨bp,j⟩ := found
      have cc : Below (next+1) (localName (n := n) next) := Nat.lt_succ_self _
      have handled := hb _ _ _ _ (consEnv (p := .mono (.var (localName next))) (varBounds cc) (env_mono (Nat.le_succ _) safe)) p
      cases out : makeLambda (localName next) bp with
      | none => simp [visit,p,out] at ran
      | some after =>
        simp [visit,p,out] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨Nat.le_trans (Nat.le_succ _) handled.1,
          lambda_bounds (each_name handled.1 cc) handled.2 out⟩
  | app a b ha hb =>
    cases arr : visit table env a next with
    | none => simp [visit,arr] at ran
    | some fa =>
      obtain ⟨f,i⟩ := fa
      have hi := ha _ _ _ _ safe arr
      cases arg : visit table env b i with
      | none => simp [visit,arr,arg] at ran
      | some xb =>
        obtain ⟨x,j⟩ := xb
        have hj := hb _ _ _ _ (env_mono hi.1 safe) arg
        cases goes : apply f x with
        | none => simp [visit,arr,arg,goes] at ran
        | some after =>
          simp [visit,arr,arg,goes] at ran
          obtain ⟨rfl,rfl⟩ := ran
          exact ⟨Nat.le_trans hi.1 hj.1,apply_bounds (step_mono hj.1 hi.2) hj.2 goes⟩
  | letE a b ha hb =>
    cases front : visit table env a next with
    | none => simp [visit,front] at ran
    | some outA =>
      obtain ⟨x,i⟩ := outA
      have useA := ha _ _ _ _ safe front
      by_cases poly : Yulang.I144.C693.GenericFamily.pureValue a = true
      · cases body : visit table (.poly x next i :: env) b i with
        | none => simp [visit,front,poly,body] at ran
        | some outB =>
          obtain ⟨y,j⟩ := outB
          have useB := hb _ _ _ _
            (consEnv (p := .poly x next i) ⟨useA.1,Nat.le_refl _,useA.2⟩ (env_mono useA.1 safe)) body
          simp [visit,front,poly,body] at ran
          obtain ⟨rfl,rfl⟩ := ran
          exact ⟨Nat.le_trans useA.1 useB.1,useB.2.1,
            needAppend (needFilter (needs_mono useB.1 useA.2.2.1)) useB.2.2.1,useB.2.2.2⟩
      · by_cases value : a.embed.isValue = true
        · simp [visit,front,poly,value] at ran
        · cases body : visit table (.mono (.pure x.code.ty) :: env) b i with
          | none => simp [visit,front,poly,value,body] at ran
          | some outB =>
            obtain ⟨y,j⟩ := outB
            have useB := hb _ _ _ _ (consEnv (p := .mono (.pure x.code.ty)) (pureBounds useA.2.1.1) (env_mono useA.1 safe)) body
            simp [visit,front,poly,value,body] at ran
            obtain ⟨rfl,rfl⟩ := ran
            exact ⟨Nat.le_trans useA.1 useB.1,
              no_frame ⟨useB.2.1.1,joinBounds (each_rel useB.1 useA.2.1.2) useB.2.1.2⟩
               (needAppend (needs_mono useB.1 useA.2.2.1) useB.2.2.1)⟩
  | pair a b ha hb =>
    cases first : visit table env a next with
    | none => simp [visit,first] at ran
    | some v =>
      obtain ⟨x,i⟩ := v
      have useA := ha _ _ _ _ safe first
      cases second : visit table env b i with
      | none => simp [visit,first,second] at ran
      | some v =>
        obtain ⟨y,j⟩ := v
        have useB := hb _ _ _ _ (env_mono useA.1 safe) second
        simp [visit,first,second] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨Nat.le_trans useA.1 useB.1,step_combine .pair
          (fun a b => (names_append _ _ _).mpr ⟨a,b⟩)
          (step_mono useB.1 useA.2) useB.2⟩
  | record tag a b ha hb =>
    cases first : visit table env a next with
    | none => simp [visit,first] at ran
    | some v =>
      obtain ⟨x,i⟩ := v
      have useA := ha _ _ _ _ safe first
      cases second : visit table env b i with
      | none => simp [visit,first,second] at ran
      | some v =>
        obtain ⟨y,j⟩ := v
        have useB := hb _ _ _ _ (env_mono useA.1 safe) second
        simp [visit,first,second] at ran
        obtain ⟨rfl,rfl⟩ := ran
        have combined := step_combine (.record tag) (fun a b => (names_append _ _ _).mpr ⟨a,b⟩)
          (step_mono useB.1 useA.2) useB.2
        exact ⟨Nat.le_trans useA.1 useB.1,combined.1,
          needAppend combined.2.1 (needOne (valBounds useB.2.1.1 (names_nil _))),combined.2.2⟩
  | fst a ha =>
    cases before : visit table env a next with
    | none => simp [visit,before] at ran
    | some p =>
      obtain ⟨x,j⟩ := p
      have hx := ha _ _ _ _ safe before
      cases view : pairPart false x with
      | none => simp [visit,before,view] at ran
      | some v =>
        simp [visit,before,view] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨hx.1,projection_bounds false hx.2 view⟩
  | snd a ha =>
    cases before : visit table env a next with
    | none => simp [visit,before] at ran
    | some p =>
      obtain ⟨x,j⟩ := p
      have hx := ha _ _ _ _ safe before
      cases view : pairPart true x with
      | none => simp [visit,before,view] at ran
      | some v =>
        simp [visit,before,view] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨hx.1,projection_bounds true hx.2 view⟩
  | field tag a ha =>
    cases p : visit table env a next with
    | none => simp [visit,p] at ran
    | some v =>
      obtain ⟨x,j⟩ := v
      have hx := ha _ _ _ _ safe p
      cases read : recordField tag x.code.ty with
      | none => simp [visit,p,read] at ran
      | some value =>
        simp [visit,p,read] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨hx.1,no_frame ⟨field_bounds tag hx.2.1.1 read,hx.2.1.2⟩ hx.2.2.1⟩
  | variant tag a ha =>
    cases p : visit table env a next with
    | none => simp [visit,p] at ran
    | some v =>
      obtain ⟨x,j⟩ := v
      have hx := ha _ _ _ _ safe p
      simp [visit,p] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨hx.1,no_frame ⟨hx.2.1.1,hx.2.1.2⟩ hx.2.2.1⟩
  | branch g a b hg ha hb =>
    cases front : visit table env g next with
    | none => simp [visit,front] at ran
    | some v =>
      obtain ⟨guard,i⟩ := v
      have hg1 := hg _ _ _ _ safe front
      cases left : visit table env a i with
      | none => simp [visit,front,left] at ran
      | some w =>
        obtain ⟨x,j⟩ := w
        have ha1 := ha _ _ _ _ (env_mono hg1.1 safe) left
        cases right : visit table env b j with
        | none => simp [visit,front,left,right] at ran
        | some w =>
          obtain ⟨y,k⟩ := w
          have hb1 := hb _ _ _ _ (env_mono (Nat.le_trans hg1.1 ha1.1) safe) right
          simp [visit,front,left,right] at ran
          obtain ⟨rfl,rfl⟩ := ran
          have arms := step_combine merge (fun a b => mergeBounds a b) (step_mono hb1.1 ha1.2) hb1.2
          have gg := step_mono (Nat.le_trans ha1.1 hb1.1) hg1.2
          exact ⟨Nat.le_trans hg1.1 (Nat.le_trans ha1.1 hb1.1),no_frame
            ⟨arms.1.1,joinBounds gg.1.2 arms.1.2⟩
            (needAppend gg.2.1 (needAppend (needOne (valBounds gg.1.1 (names_nil _))) arms.2.1))⟩
  | request op a ha =>
    cases arg : visit table env a next with
    | none => simp [visit,arg] at ran
    | some w =>
      obtain ⟨x,j⟩ := w
      have hx := ha _ _ _ _ safe arg
      cases operation : request table op x with
      | none => simp [visit,arg,operation] at ran
      | some into =>
        simp [visit,arg,operation] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨hx.1,request_bounds op hx.2 operation⟩
  | handler p op a b c ha hb hc =>
    cases input : visit table env a next with
    | none => simp [visit,input] at ran
    | some w =>
      obtain ⟨x,i⟩ := w
      have xa := ha _ _ _ _ safe input
      cases handles : handler table p op x with
      | none => simp [visit,input,handles] at ran
      | some m =>
        obtain ⟨bindings,rest⟩ := m
        have res := handler_bounds xa.2 handles
        cases returnHit : visit table (.mono (.pure x.code.ty)::env) b i with
        | none => simp [visit,input,handles,returnHit] at ran
        | some m =>
          obtain ⟨y,j⟩ := m
          have ret := hb _ _ _ _ (consEnv (p := .mono (.pure x.code.ty)) (pureBounds xa.2.1.1) (env_mono xa.1 safe)) returnHit
          cases armHit : visit table (bindings++env) c j with
          | none => simp [visit,input,handles,returnHit,armHit] at ran
          | some m =>
            obtain ⟨z,k⟩ := m
            have arm := hc _ _ _ _ (appendEnv (env_mono ret.1 res.1)
              (env_mono (Nat.le_trans xa.1 ret.1) safe)) armHit
            simp [visit,input,handles,returnHit,armHit] at ran
            obtain ⟨rfl,rfl⟩ := ran
            have wr := step_mono arm.1 ret.2
            exact ⟨Nat.le_trans xa.1 (Nat.le_trans ret.1 arm.1),no_frame
              ⟨mergeBounds wr.1.1 arm.2.1.1,
                joinBounds (each_rel (Nat.le_trans ret.1 arm.1) res.2)
                  (joinBounds wr.1.2 arm.2.1.2)⟩
              (needAppend (needs_mono (Nat.le_trans ret.1 arm.1) xa.2.2.1) (needAppend wr.2.1 arm.2.2.1))⟩

theorem closed_visited_bound (table : Table n) (t : Resolved s) (last : Nat) (result : Step n)
    (ran : visit table [] t 0 = some (result,last)) : WS last result :=
  (visited_bound table t [] 0 last result (fun _ absence => by cases absence) ran).2

end Yulang.I145.C698.Alloc
