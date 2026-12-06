import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160451_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160451_aux

theorem PEqualNP.Outside.L_meta_160451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1103806608179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160451_aux.ckt, PEqualNP.Outside.L_meta_160451_aux.basisC, by decide, by decide +kernel⟩
