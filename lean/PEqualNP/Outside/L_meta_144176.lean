import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879589711616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
