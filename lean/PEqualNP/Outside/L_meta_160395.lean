import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160395_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160395_aux

theorem PEqualNP.Outside.L_meta_160395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602775162880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160395_aux.ckt, PEqualNP.Outside.L_meta_160395_aux.basisC, by decide, by decide +kernel⟩
