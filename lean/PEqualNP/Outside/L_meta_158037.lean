import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (36170084263133184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [2, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
