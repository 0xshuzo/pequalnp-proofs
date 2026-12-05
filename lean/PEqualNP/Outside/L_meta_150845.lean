import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150845

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150845

theorem PEqualNP.Outside.L_meta_150845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844643973660927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
