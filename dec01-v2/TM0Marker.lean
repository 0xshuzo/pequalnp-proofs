import Mathlib

namespace TM0Marker
open Turing

/-- This machine always writes the single tape symbol and remains in its only state. -/
def spin : TM0.Machine Unit Unit := fun _ _ => some ((), .write ())

theorem enabled (c : TM0.Cfg Unit Unit) : TM0.step spin c ≠ none := by
  cases c
  simp [TM0.step, spin]

/-- At time zero every initialized input already has its unique state marked.
The literal predicate P=true therefore accepts although the transition is enabled. -/
theorem initial_counterexample (l : List Unit) :
    (fun _ : Unit => True) ((TM0.init l : TM0.Cfg Unit Unit).q) ∧
    TM0.step spin (TM0.init l) ≠ none :=
  ⟨True.intro, enabled _⟩

end TM0Marker
