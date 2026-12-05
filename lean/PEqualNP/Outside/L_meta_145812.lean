import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (366503875925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
