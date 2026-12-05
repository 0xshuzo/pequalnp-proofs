import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520605483008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
