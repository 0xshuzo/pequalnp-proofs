import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157517 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1166450101833433088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
