import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096083215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
