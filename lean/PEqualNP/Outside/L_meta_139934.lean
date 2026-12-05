import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139934_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_139934_aux

theorem PEqualNP.Outside.L_meta_139934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462525718331374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_139934_aux.ckt, PEqualNP.Outside.L_meta_139934_aux.basisC, by decide, by decide +kernel⟩
