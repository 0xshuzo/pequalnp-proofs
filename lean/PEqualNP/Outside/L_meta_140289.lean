import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140289_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_140289_aux

theorem PEqualNP.Outside.L_meta_140289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252793383336017920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_140289_aux.ckt, PEqualNP.Outside.L_meta_140289_aux.basisC, by decide, by decide +kernel⟩
