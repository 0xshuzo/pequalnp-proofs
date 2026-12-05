import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169937 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993375150667204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
