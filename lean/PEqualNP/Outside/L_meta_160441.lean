import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160441_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160441_aux

theorem PEqualNP.Outside.L_meta_160441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863640149782776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160441_aux.ckt, PEqualNP.Outside.L_meta_160441_aux.basisC, by decide, by decide +kernel⟩
