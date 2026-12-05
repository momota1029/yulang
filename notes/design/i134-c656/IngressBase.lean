import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C656Ingress

def inputs (entry child : String) : List OriginalFile :=
  [⟨"e.yu",entry.toUTF8⟩,⟨"h.yu",child.toUTF8⟩]
def effectText := include_str "fixtures/ingress-effect.yu"
def pureText := include_str "fixtures/ingress-pure.yu"
def visibleText := include_str "fixtures/ingress-public.yu"
def hiddenText := include_str "fixtures/ingress-private.yu"
def occurrence : OriginalOccurrence := ⟨"e.yu",7⟩

def observed (want : List String) (visibleCount argLo binderLo : Nat) (p : InputRead) : Bool :=
  p.argument.body.lower == want && p.argument.nominal == "A" &&
    p.argument.call.receiver == .record "n" "j" "a" &&
    p.argument.argumentSite == ⟨"e.yu",7,argLo,argLo+1⟩ &&
    p.visible.length == visibleCount &&
    match p.loaded with
    | [h] => h.head.role == "V" && h.head.binder == "r" &&
        h.binderSite == ⟨"h.yu",0,binderLo,binderLo+2⟩
    | _ => false

theorem ingress_witness_from_run {files : List OriginalFile} {test : InputRead → Bool}
    (ok : (guardedInput files occurrence).any test = true) :
    ∃ p, SourceIngress files occurrence p ∧ test p = true := by
  cases rd : guardedInput files occurrence with
  | none => simp [rd] at ok
  | some p =>
    exact ⟨p,(source_ingress_exact _ _ _).mp rd,by simpa [rd] using ok⟩

end C656Ingress
