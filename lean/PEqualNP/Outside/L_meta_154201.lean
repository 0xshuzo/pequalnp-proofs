import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154201 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302049378547658992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
