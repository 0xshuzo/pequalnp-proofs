import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152186_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_152186_aux

theorem PEqualNP.Outside.L_meta_152186 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829683120745200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_152186_aux.ckt, PEqualNP.Outside.L_meta_152186_aux.basisC, by decide, by decide +kernel⟩
