import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167616 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93827838836480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
