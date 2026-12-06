import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160442_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160442_aux

theorem PEqualNP.Outside.L_meta_160442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394967768858623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160442_aux.ckt, PEqualNP.Outside.L_meta_160442_aux.basisC, by decide, by decide +kernel⟩
