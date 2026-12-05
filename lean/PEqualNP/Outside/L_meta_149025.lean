import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149025 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125176600259526400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
