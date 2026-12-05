import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413116614372788224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
