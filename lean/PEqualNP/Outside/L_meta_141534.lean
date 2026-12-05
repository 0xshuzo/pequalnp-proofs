import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141534 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144035793070718976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
