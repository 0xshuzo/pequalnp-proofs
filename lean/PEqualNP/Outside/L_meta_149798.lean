import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149798 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967735588290496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
