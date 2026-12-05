import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151428 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149101606781583360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
