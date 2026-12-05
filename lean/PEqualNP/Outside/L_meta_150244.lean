import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884633334000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 6]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
