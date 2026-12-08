import Yulang.I145LexicalBoundsC698

namespace Yulang.I145.C698.Alloc

open Core.PresenceGeneration
open Yulang.I145.C697.Emitter
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots)
open Yulang.I145.C698.Alloc

def WBound (k : Nat) (b : Bounds n) : Prop := WB k b.up ∧ WN k b.pass

theorem choose_bounds {cut : Nat} {a b : Bounds n} {g : Need n} {key : Name n}
    (before : WBound cut a) (gBound : Within cut g.names) (ran : collect key a g = some b) :
    WBound cut b := by
  unfold collect at ran
  split at ran
  · cases ran
    exact before
  · split at ran
    · cases ran
      exact ⟨before.1,needAppend before.2 (needOne gBound)⟩
    · split at ran
      · split at ran
        · cases ran
          refine ⟨fun t mem => ?_,before.2⟩
          rcases List.mem_append.mp mem with old | new
          · exact before.1 _ old
          · obtain rfl := List.mem_singleton.mp new
            exact valBounds_right gBound
        · cases ran
      · split at ran
        · cases ran
          exact before
        · cases ran
      · cases ran

theorem collect_bounds {cut : Nat} {a b : Bounds n} {ls : List (Need n)} {key : Name n}
    (before : WBound cut a) (names : WN cut ls) (ran : ls.foldlM (collect key) a = some b) :
    WBound cut b := by
  induction ls generalizing a with
  | nil => cases ran; exact before
  | cons x xs ih =>
    cases h : collect key a x with
    | none => simp [List.foldlM_cons,h] at ran
    | some next =>
      simp only [List.foldlM_cons,h] at ran
      exact ih (choose_bounds before (names _ List.mem_cons_self) h)
        (fun g mem => names g (List.mem_cons_of_mem _ mem)) ran

theorem fold_meet_bounds {cut : Nat} (rs : List (Ty n)) (t : Ty n)
    (start : WT cut t) (more : WB cut rs) : WT cut (rs.foldl meet t) := by
  induction rs generalizing t with
  | nil => exact start
  | cons r rs ih =>
    exact ih _ (meetBounds start (more _ List.mem_cons_self))
      (fun x mem => more x (List.mem_cons_of_mem _ mem))

theorem lambda_bounds {cut : Nat} {key : Name n} {before after : Step n}
    (scope : Below cut key) (bound : WS cut before)
    (ran : makeLambda key before = some after) : WS cut after := by
  cases subset : before.needs.foldlM (collect key) {} with
  | none => simp [makeLambda,subset] at ran
  | some out =>
    let x : Code n := ⟨out.up.foldl meet (.var key),if out.pureArg then .empty else .var key⟩
    let y := before.code.subst (select key x)
    have rebuilt : some ⟨CompTerm.pure (CompTerm.arrow x y),out.pass,
      some ⟨key,out.up,out.pureArg,before.code⟩⟩ = some after := by
      change makeLambda key before = some after at ran
      simpa [makeLambda,subset,x,y,CompTerm.arrow] using ran
    obtain rfl := Option.some.inj rebuilt.symm
    have available := collect_bounds (a := {}) (⟨fun _ m => (by cases m),needNil cut⟩ : WBound cut {})
      bound.2.1 subset
    have wx : WC cut x :=
      ⟨fold_meet_bounds out.up _ (varBounds scope).1 available.1,
        by dsimp [x]; cases out.pureArg <;> first | exact (varBounds scope).2 | exact names_nil _⟩
    have wy := code_bound_subst before.code (select key x) bound.1 (selectBounds key x wx)
    refine ⟨pureBounds (arrow_bounds wx wy),available.2,?_⟩
    intro f h
    obtain rfl := Option.some.inj h.symm
    exact ⟨scope,available.1,bound.1⟩

theorem applyFrame_bounds {cut : Nat} {frame : Frame n} {f x into : Step n}
    (fNames : WS cut f) (xNames : WS cut x) (ex : WF cut frame)
    (ran : applyFrame frame f x = some into) : WS cut into := by
  simp only [applyFrame] at ran
  split at ran
  · obtain rfl := Option.some.inj ran.symm
    have spec := code_bound_subst frame.body (select frame.argName x.code) ex.2.2
      (selectBounds frame.argName x.code xNames.1)
    have vals : WN cut (frame.valBounds.map (Need.val x.code.ty)) := by
      intro g mem
      obtain ⟨u,h,rfl⟩ := List.mem_map.mp mem
      exact valBounds xNames.1.1 (ex.2.1 u h)
    have rows : WN cut (if frame.pureArg then [Need.eff x.code.row .empty] else []) := by
      cases frame.pureArg <;> first | exact needNil _ | exact needOne (effBounds xNames.1.2 (names_nil _))
    exact no_frame ⟨spec.1,joinBounds fNames.1.2 spec.2⟩
      (needAppend (needAppend (needAppend fNames.2.1 xNames.2.1) vals) rows)
  · cases ran

theorem apply_bounds {cut : Nat} {f x into : Step n} (fNames : WS cut f) (xNames : WS cut x)
    (ran : apply f x = some into) : WS cut into := by
  unfold apply at ran
  split at ran
  · rename_i r h
    exact applyFrame_bounds fNames xNames (fNames.2.2 r h) ran
  · split at ran
    · rename_i a e b r h
      obtain rfl := Option.some.inj ran.symm
      have wf : WT cut (TyTerm.arrow a e b r) := h ▸ fNames.1.1
      simp only [WT,typeSlots,names_append] at wf
      have goes : Within cut (Need.val x.code.ty a).names := valBounds xNames.1.1 wf.1.1.1
      have eff : Within cut (Need.eff x.code.row e).names := effBounds xNames.1.2 wf.1.1.2
      exact no_frame ⟨wf.1.2,joinBounds fNames.1.2 wf.2⟩
        (needAppend (needAppend fNames.2.1 xNames.2.1)
          (needAppend (needOne goes) (needOne eff)))
    · cases ran

theorem projection_bounds {cut : Nat} {a b : Step n} (right : Bool)
    (before : WS cut a) (ran : pairPart right a = some b) : WS cut b := by
  unfold pairPart at ran
  split at ran
  · rename_i x y e
    obtain rfl := Option.some.inj ran.symm
    have v : WT cut (.pair x y) := e ▸ before.1.1
    have w := (names_append _ (typeSlots x) (typeSlots y)).mp v
    exact no_frame ⟨by cases right <;> first | exact w.1 | exact w.2,before.1.2⟩ before.2.1
  · cases ran

theorem field_bounds {cut : Nat} {a b : Ty n} (tag : Nat) (before : WT cut a)
    (ran : recordField tag a = some b) : WT cut b := by
  induction a with
  | record i v t _ ht =>
    have w := (names_append _ (typeSlots v) (typeSlots t)).mp before
    by_cases h : i = tag
    · have e : v = b := by simpa [recordField,h] using ran
      exact e ▸ w.1
    · exact ht w.2 (by simpa [recordField,h] using ran)
  | _ => cases ran

theorem request_bounds {cut : Nat} {table : Table n} {a b : Step n} (op : Nat)
    (before : WS cut a) (ran : request table op a = some b) : WS cut b := by
  cases h : table[op]? with
  | none => simp [request,lookup,h] at ran
  | some dec =>
    have eq : some ⟨⟨TyTerm.var (centerName dec.center),join a.code.row (.var (.operation dec.declaration))⟩,
        a.needs ++ [.val a.code.ty (.base .unit)],none⟩ = some b := by
      simpa [request,lookup,h] using ran
    obtain rfl := Option.some.inj eq.symm
    exact no_frame ⟨(names_single _ _).mpr trivial,joinBounds before.1.2 ((names_single _ _).mpr trivial)⟩
      (needAppend before.2.1 (needOne (valBounds before.1.1 (names_nil _))))

end Yulang.I145.C698.Alloc
