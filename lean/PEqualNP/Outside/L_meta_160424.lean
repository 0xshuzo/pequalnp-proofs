import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160424_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160424_aux

theorem PEqualNP.Outside.L_meta_160424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073387376640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160424_aux.ckt, PEqualNP.Outside.L_meta_160424_aux.basisC, by decide, by decide +kernel⟩
