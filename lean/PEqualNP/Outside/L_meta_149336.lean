import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445618178097610752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [4, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
