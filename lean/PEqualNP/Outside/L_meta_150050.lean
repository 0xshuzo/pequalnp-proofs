import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150050 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248998295225761792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
