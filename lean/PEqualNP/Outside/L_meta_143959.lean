import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143959 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077628895949221119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [11, 12]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
