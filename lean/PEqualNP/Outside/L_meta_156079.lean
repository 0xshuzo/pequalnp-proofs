import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156079 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446474328288504490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
