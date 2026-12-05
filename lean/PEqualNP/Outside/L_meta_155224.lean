import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155224 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134322494207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
