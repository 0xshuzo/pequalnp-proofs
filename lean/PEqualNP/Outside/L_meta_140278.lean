import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140278_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_140278_aux

theorem PEqualNP.Outside.L_meta_140278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838254675525664896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140278_aux.ckt, PEqualNP.Outside.L_meta_140278_aux.basisC, by decide, by decide +kernel⟩
