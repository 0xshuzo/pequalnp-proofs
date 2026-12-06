import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160425_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160425_aux

theorem PEqualNP.Outside.L_meta_160425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967409170775808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160425_aux.ckt, PEqualNP.Outside.L_meta_160425_aux.basisC, by decide, by decide +kernel⟩
