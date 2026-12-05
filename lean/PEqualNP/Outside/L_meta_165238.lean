import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165238 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107449893519104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
