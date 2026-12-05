import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164678 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446467877247583436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
