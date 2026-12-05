import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164618_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_164618_aux

theorem PEqualNP.Outside.L_meta_164618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14106333700191093507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164618_aux.ckt, PEqualNP.Outside.L_meta_164618_aux.basisC, by decide, by decide +kernel⟩
