import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139908_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩], 8⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_139908_aux

theorem PEqualNP.Outside.L_meta_139908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601168184907899135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_139908_aux.ckt, PEqualNP.Outside.L_meta_139908_aux.basisC, by decide, by decide +kernel⟩
