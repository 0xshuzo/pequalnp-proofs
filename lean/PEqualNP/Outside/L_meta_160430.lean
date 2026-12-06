import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160430_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160430_aux

theorem PEqualNP.Outside.L_meta_160430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4679311413463761136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160430_aux.ckt, PEqualNP.Outside.L_meta_160430_aux.basisC, by decide, by decide +kernel⟩
