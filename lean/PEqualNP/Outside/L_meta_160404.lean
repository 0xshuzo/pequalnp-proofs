import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160404_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160404_aux

theorem PEqualNP.Outside.L_meta_160404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176545412164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160404_aux.ckt, PEqualNP.Outside.L_meta_160404_aux.basisC, by decide, by decide +kernel⟩
