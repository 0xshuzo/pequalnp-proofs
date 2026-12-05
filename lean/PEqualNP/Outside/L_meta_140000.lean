import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932789364261119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
