import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14902075604610239694 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
