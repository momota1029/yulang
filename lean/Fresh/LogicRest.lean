import Fresh.LogicSplit

/-! The remaining computation returned by msplit. 'append left right'
    performs a fresh pick. Only the selected thunk runs, in tail position.
    Zero is the first answer in the search trace convention. -/
namespace Fresh.Effect.Logic
variable {n : Nat} {α : Type} (s : Search n)

def alternative (left right : Unit → Trace n α) : Unit → Trace n α :=
  fun _ => .ask s.pick 0 fun i => if i = 0 then left () else right ()

theorem alternative_collect (l r : Unit → Trace n α) :
    collect s (alternative s l r ()) =
      append (collect s (l ())) fun _ => collect s (r ()) := by
  simp [alternative,collect]

theorem all_concat (xs ys : Tasks n α) :
    all s (xs ++ ys) = append (all s xs) (fun _ => all s ys) := by
  induction xs with
  | nil => simp [all,append,Trace.bind,Trace.bind_ret]
  | cons x xs ih => simp only [List.cons_append,all,ih,append_assoc]

/-- Empty takes the right subtree now. Success postpones the right
    subtree. An external operation retains it behind every continuation. -/
def extend (right : Unit → Trace n α) : Split n α → Split n α
  | .endOfSearch => msplit s [right]
  | .yield x rest => .yield x (rest ++ [right])
  | .request o p k => .request o p fun i => k i ++ [right]

theorem extend_restore (right : Unit → Trace n α) (v : Split n α) :
    restore s (extend s right v) = append (restore s v) (fun _ => all s [right]) := by
  cases v with
  | endOfSearch =>
    rw [extend,msplit_exact]
    simp [restore,append,Trace.bind,Trace.bind_ret]
  | yield x rest =>
    simp only [extend,restore,all_concat,append,Trace.assoc,Trace.bind,List.cons_append]
  | request o p k => simp only [extend,restore,all_concat,append,Trace.bind]

theorem split_alternative (l r : Unit → Trace n α) :
    restore s (extend s r (msplit s [l])) =
      restore s (msplit s [alternative s l r]) := by
  rw [extend_restore,msplit_exact,msplit_exact,← all_concat]
  simp only [List.cons_append,List.nil_append,all,alternative_collect,append_assoc]

end Fresh.Effect.Logic
