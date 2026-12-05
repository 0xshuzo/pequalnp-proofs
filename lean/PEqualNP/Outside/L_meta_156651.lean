import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156651 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925740961508095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
