import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151143_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_151143_aux

theorem PEqualNP.Outside.L_meta_151143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321744058161561600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151143_aux.ckt, PEqualNP.Outside.L_meta_151143_aux.basisC, by decide, by decide +kernel⟩
