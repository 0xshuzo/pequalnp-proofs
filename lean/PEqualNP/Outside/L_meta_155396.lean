import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723905338232010239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
