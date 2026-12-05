import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167621

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167621

theorem PEqualNP.Outside.L_meta_167621 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686480242049024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
