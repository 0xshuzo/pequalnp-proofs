import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164810 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710309566509296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [11, 2]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
