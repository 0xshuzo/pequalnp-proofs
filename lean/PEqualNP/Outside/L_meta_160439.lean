import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160439_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160439_aux

theorem PEqualNP.Outside.L_meta_160439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685375881740543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160439_aux.ckt, PEqualNP.Outside.L_meta_160439_aux.basisC, by decide, by decide +kernel⟩
