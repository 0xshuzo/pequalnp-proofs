import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768438411680808960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
