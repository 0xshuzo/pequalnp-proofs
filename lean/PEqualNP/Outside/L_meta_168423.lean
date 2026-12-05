import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168423 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71793706957868895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
