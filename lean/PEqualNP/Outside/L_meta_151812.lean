import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537906892471533567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
