import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301760831332512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
