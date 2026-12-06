import StaticGate668

namespace Dots.I137.C668
open Dots.I137.C667.Mask

structure Gaps where
  lead : Nat
  inner : Nat
  final : Nat
  deriving DecidableEq, Repr

def beforeIfElse : List UInt8 → Option Gaps
  | 40::body =>
    let g1 := body.takeWhile horizontalByte
    match body.dropWhile horizontalByte with
    | 105::102::rest =>
      let g2 := rest.takeWhile horizontalByte
      if g2.isEmpty then none else
      match rest.dropWhile horizontalByte with
      | 101::108::115::101::endBody =>
        let g3 := endBody.takeWhile horizontalByte
        if endBody.dropWhile horizontalByte = [41] then
          some ⟨g1.length,g2.length,g3.length⟩
        else none
      | _ => none
    | _ => none
  | _ => none

def horizontalOnly (xs : List UInt8) : Prop :=
  ∀ x ∈ xs, horizontalByte x = true

def IfElseWritten (arg : List UInt8) (g : Gaps) : Prop :=
  ∃ a b c, horizontalOnly a ∧ horizontalOnly b ∧ horizontalOnly c ∧ b ≠ [] ∧
    arg = [40] ++ a ++ [105,102] ++ b ++ [101,108,115,101] ++ c ++ [41] ∧
    g = ⟨a.length,b.length,c.length⟩

theorem take_is_horizontal (raw : List UInt8) :
    horizontalOnly (raw.takeWhile horizontalByte) := by
  induction raw with
  | nil => simp [horizontalOnly]
  | cons a r ih =>
    intro x h
    by_cases e : horizontalByte a = true
    · rcases List.mem_cons.mp (by simpa [e] using h) with rfl|m
      · exact e
      · exact ih x m
    · have no : horizontalByte a = false := Bool.eq_false_iff.mpr e
      simp [no] at h

theorem split_horizontal (pre tail : List UInt8) (all : horizontalOnly pre)
    (next : ∃ x xs, tail = x::xs ∧ horizontalByte x = false) :
    (pre++tail).takeWhile horizontalByte = pre ∧ (pre++tail).dropWhile horizontalByte = tail := by
  induction pre with
  | nil =>
    obtain ⟨x,xs,rfl,h⟩ := next
    simp [h]
  | cons x xs ih =>
    have h := all x (by simp)
    have r := ih (fun y hy => all y (by simp [hy]))
    simp [h,r.1,r.2]

theorem if_else_tape_exact (arg : List UInt8) (g : Gaps) :
    beforeIfElse arg = some g ↔ IfElseWritten arg g := by
  constructor
  · intro h
    unfold beforeIfElse at h
    split at h
    · rename_i body
      split at h
      · rename_i rest one
        by_cases empty : (rest.takeWhile horizontalByte).isEmpty = true
        · simp [empty] at h
        · rw [ite_eq_right empty] at h
          split at h
          · rename_i last two
            split at h
            · rename_i close
              have a := List.takeWhile_append_dropWhile (l:=body) (p:=horizontalByte)
              have b := List.takeWhile_append_dropWhile (l:=rest) (p:=horizontalByte)
              have c := List.takeWhile_append_dropWhile (l:=last) (p:=horizontalByte)
              rw [one] at a
              rw [two] at b
              rw [close] at c
              have nonempty : rest.takeWhile horizontalByte ≠ [] := by
                intro eq
                simp [eq] at empty
              refine ⟨body.takeWhile horizontalByte,rest.takeWhile horizontalByte,
                last.takeWhile horizontalByte,take_is_horizontal _,take_is_horizontal _,
                take_is_horizontal _,nonempty,?_,(Option.some.inj h).symm⟩
              calc
                40::body = 40::(body.takeWhile horizontalByte ++ (105::102::rest)) := congrArg _ a.symm
                _ = _ := by
                  have re := congrArg (fun z => 40::(body.takeWhile horizontalByte ++ (105::102::z))) b.symm
                  rw [re]
                  have le := congrArg
                    (fun z => 40::(body.takeWhile horizontalByte ++
                      (105::102::(rest.takeWhile horizontalByte ++ (101::108::115::101::z))))) c.symm
                  rw [le]
                  simp [List.append_assoc]
            · contradiction
          · contradiction
      · contradiction
    · contradiction
  · rintro ⟨a,b,c,ha,hb,hc,non,rfl,rfl⟩
    have y := split_horizontal c [41] hc ⟨41,[],rfl,rfl⟩
    have x := split_horizontal b (101::108::115::101::(c++[41])) hb
      ⟨101,_,rfl,rfl⟩
    have w := split_horizontal a (105::102::(b++(101::108::115::101::(c++[41])))) ha
      ⟨105,_,rfl,rfl⟩
    have ne : b.isEmpty = false := by cases b with
      | nil => contradiction
      | cons _ _ => rfl
    simp [beforeIfElse,List.append_assoc,w.1,w.2,x.1,x.2,y.1,y.2,ne]

inductive ConditionalSlot where
  | condition | elseBody
  deriving DecidableEq, Repr

structure MissingPoint where
  slot : ConditionalSlot
  offset : Nat
  deriving DecidableEq, Repr

def predictSlots (base : Nat) (arg : List UInt8) : Option (MissingPoint × MissingPoint) :=
  (beforeIfElse arg).map fun g =>
    let elseWord := base+1+g.lead+2+g.inner
    (⟨.condition,elseWord⟩,⟨.elseBody,elseWord+4+g.final⟩)

theorem slot_prediction_exact (base : Nat) (arg : List UInt8) (cond body : MissingPoint) :
    predictSlots base arg = some (cond,body) ↔
    ∃ g, IfElseWritten arg g ∧ cond = ⟨.condition,base+1+g.lead+2+g.inner⟩ ∧
      body = ⟨.elseBody,base+1+g.lead+2+g.inner+4+g.final⟩ := by
  constructor
  · intro h
    obtain ⟨g,b,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨g,(if_else_tape_exact _ _).mp b,
      (congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨g,b,rfl,rfl⟩
    simp [predictSlots,(if_else_tape_exact _ _).mpr b]

theorem distinct_predicted_slots (base : Nat) (arg : List UInt8) (c e : MissingPoint)
    (h : predictSlots base arg = some (c,e)) :
    c.slot ≠ e.slot ∧ base < c.offset ∧ c.offset < e.offset ∧
    e.offset+1 = base+arg.length := by
  obtain ⟨g,w,rfl,rfl⟩ := (slot_prediction_exact _ _ _ _).mp h
  obtain ⟨a,b,this,_,_,_,_,rfl,rfl⟩ := w
  refine ⟨by intro h; contradiction,?_,?_,?_⟩
  all_goals simp only [List.length_append,List.length_cons,List.length_nil]
  all_goals omega

def argumentPrediction (raw : List UInt8) (p : PhysicalPlan) : Option (MissingPoint × MissingPoint) :=
  let a := p.spans.argument
  predictSlots a.lo ((raw.drop a.lo).take (a.hi-a.lo))

#print axioms take_is_horizontal
#print axioms split_horizontal
#print axioms if_else_tape_exact
#print axioms slot_prediction_exact
#print axioms distinct_predicted_slots


def sourcePrediction (raw : List UInt8) : Option (MissingPoint × MissingPoint) := do
  let p ← tapePlan raw
  argumentPrediction raw p

theorem source_prediction_exact_coordinates (raw : List UInt8) (c e : MissingPoint)
    (h : sourcePrediction raw = some (c,e)) :
    ∃ p, tapePlan raw = some p ∧ c.slot ≠ e.slot ∧
      p.spans.argument.lo < c.offset ∧ c.offset < e.offset ∧
      e.offset+1 = p.spans.argument.hi ∧ e.offset < raw.length := by
  unfold sourcePrediction at h
  obtain ⟨p,valid,slots⟩ := Option.bind_eq_some_iff.mp h
  have geom := (tape_plan_avoids_every_opaque_zone _ _ valid)
  obtain ⟨zs,_,g,_⟩ := geom
  have written := (tape_plan_exact _ _).mp valid
  have win := written.2.1
  obtain ⟨pre,line,shape,_,hi⟩ := (Dots.I137.C666.TerminalWindow.window_has_exact_raw_line raw
    p.window.lo p.window.hi).mp win
  have rawlen : p.window.hi+1 = raw.length := by
    rw [shape.1,hi]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have bounds : p.spans.argument.lo < p.spans.argument.hi ∧
      p.spans.argument.hi = p.window.hi := g.2.2.2.2.2
  have r := distinct_predicted_slots _ _ _ _ slots
  have e' := r.2.2.2
  simp [List.length_take,List.length_drop,Nat.min_eq_left (show
    p.spans.argument.hi-p.spans.argument.lo ≤ raw.length-p.spans.argument.lo by omega)] at e'
  exact ⟨p,valid,r.1,r.2.1,r.2.2.1,by omega,by omega⟩

#print axioms source_prediction_exact_coordinates

end Dots.I137.C668
