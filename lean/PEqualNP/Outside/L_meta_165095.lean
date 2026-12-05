import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746713415867905023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
