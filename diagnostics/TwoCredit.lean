import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743_aux

/-- An unused physical gate can pay the second side of a productive split.
The evidence carried by each of the two new gate labels may be arbitrary. -/
theorem twoCredits {E A W : Type*} [DecidableEq A] (paid : A → Prop)
    (owner : E→A) (info : A→W) (works : E→W→Prop)
    (special reserve : A) (different : special≠reserve)
    (canPay : ∀e, paid (owner e)) (unused : ∀e,owner e≠reserve) (also : paid reserve)
    (usual : ∀e, owner e≠special → works e (info (owner e)))
    (fst snd : W) (split : ∀e, owner e=special → works e fst ∨ works e snd) :
    ∃ assign : E→A, ∃ supplies : A→W, (∀e,paid (assign e)) ∧ ∀e,works e (supplies (assign e)) := by
  classical
  let assign (e : E) := if owner e=special ∧ ¬works e fst then reserve else owner e
  let supplies (a : A) := if a=special then fst else if a=reserve then snd else info a
  refine ⟨assign,supplies,?_,?_⟩
  · intro e
    dsimp [assign]
    split
    · exact also
    · exact canPay e
  · intro e
    by_cases h : owner e=special
    · by_cases left : works e fst
      · simpa [assign,supplies,h,left] using left
      · have right := (split e h).resolve_left left
        simpa [assign,supplies,h,left,Ne.symm different] using right
    · simpa [assign,supplies,h,unused e] using usual e h

end PEqualNP.Outside.L_meta_9743_aux
