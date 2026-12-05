import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (186921254955520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
