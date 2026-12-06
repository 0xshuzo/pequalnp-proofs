import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160401_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160401_aux

theorem PEqualNP.Outside.L_meta_160401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215048920596480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160401_aux.ckt, PEqualNP.Outside.L_meta_160401_aux.basisC, by decide, by decide +kernel⟩
