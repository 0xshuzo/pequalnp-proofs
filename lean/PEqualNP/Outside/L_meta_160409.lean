import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160409_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160409_aux

theorem PEqualNP.Outside.L_meta_160409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463800224379305983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160409_aux.ckt, PEqualNP.Outside.L_meta_160409_aux.basisC, by decide, by decide +kernel⟩
