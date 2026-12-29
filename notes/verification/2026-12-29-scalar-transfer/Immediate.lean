import Yulang.RegisterCalls

namespace Immediate
open Yulang.RegisterCalls
variable {W V : Type}

-- The existing single-consumer cut leaves the installer below the
-- suspended suffix. A scalar reply may stay in that suffix as a word.
theorem response (box : W → V) (outer old new : List V) (words : List W)
    (reply : W) (width : new.length = old.length) :
    let saved := (outer ++ old ++ words.map box).drop (outer.length + old.length)
    outer ++ new ++ saved ++ [box reply] =
      outer ++ new ++ (words ++ [reply]).map box := by
  have h := linear_transfer outer old new (words.map box) (box reply) width
  simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using h.1

theorem read_after (box : W → V) (outer new : List V) (words : List W)
    (reply : W) (i : Nat) :
    (outer ++ new ++ (words ++ [reply]).map box)[(outer ++ new).length + i]? =
      (words ++ [reply])[i]?.map box :=
  expand_window box (outer ++ new) (words ++ [reply]) i

-- If a transfer or a later operation is declined, the next interpreter
-- receives precisely the committed prefix and no speculative event.
theorem retry {S E : Type} (step : S → E → S) (s : S) (done rest : List E)
    (small : W) (unpack : W → S) (ok : unpack small = done.foldl step s) :
    rest.foldl step (unpack small) = (done ++ rest).foldl step s := by
  rw [ok, List.foldl_append]

#print axioms response
#print axioms read_after
#print axioms retry
#print axioms Yulang.RegisterCalls.refresh
end Immediate
