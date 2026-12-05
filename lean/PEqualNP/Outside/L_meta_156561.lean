import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903399861503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [4, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
