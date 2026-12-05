import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070256721920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
