import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_153034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485818471765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by

  refine ⟨⟨[⟨.and, [2, 3]⟩,
             ⟨.or, [0, 5]⟩,
             ⟨.not, [7]⟩,
             ⟨.or, [6, 8]⟩,
             ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo] <;> decide
  · decide
  · first
    | decide
    | intro x
      have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
        funext i
        fin_cases i <;> rfl
      rw [hx]
      generalize x 0 = a
      generalize x 1 = b
      generalize x 2 = c
      generalize x 3 = d
      generalize x 4 = e
      generalize x 5 = f
      cases a <;> cases b <;> cases c <;> cases d <;>
        cases e <;> cases f <;> decide
