import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216925813651197132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
