import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160405_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160405_aux

theorem PEqualNP.Outside.L_meta_160405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063197810126268416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160405_aux.ckt, PEqualNP.Outside.L_meta_160405_aux.basisC, by decide, by decide +kernel⟩
