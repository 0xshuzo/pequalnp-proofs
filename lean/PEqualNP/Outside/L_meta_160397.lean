import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160397_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160397_aux

theorem PEqualNP.Outside.L_meta_160397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336634395918240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160397_aux.ckt, PEqualNP.Outside.L_meta_160397_aux.basisC, by decide, by decide +kernel⟩
