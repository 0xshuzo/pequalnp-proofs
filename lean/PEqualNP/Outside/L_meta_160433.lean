import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160433_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160433_aux

theorem PEqualNP.Outside.L_meta_160433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692708590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160433_aux.ckt, PEqualNP.Outside.L_meta_160433_aux.basisC, by decide, by decide +kernel⟩
