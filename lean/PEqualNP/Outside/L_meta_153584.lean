import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433513654584409856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [3, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
