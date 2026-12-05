import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140707_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩], 9⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_140707_aux

theorem PEqualNP.Outside.L_meta_140707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2314885530279477248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140707_aux.ckt, PEqualNP.Outside.L_meta_140707_aux.basisC, by decide, by decide +kernel⟩
