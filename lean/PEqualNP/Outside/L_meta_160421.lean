import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160421_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160421_aux

theorem PEqualNP.Outside.L_meta_160421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597513136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160421_aux.ckt, PEqualNP.Outside.L_meta_160421_aux.basisC, by decide, by decide +kernel⟩
