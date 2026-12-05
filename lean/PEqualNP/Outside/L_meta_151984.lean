import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892640462831615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
