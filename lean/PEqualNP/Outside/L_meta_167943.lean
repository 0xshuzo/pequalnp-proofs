import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167943

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167943

theorem PEqualNP.Outside.L_meta_167943 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14482390010474252539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
