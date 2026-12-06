import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160423_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160423_aux

theorem PEqualNP.Outside.L_meta_160423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445883091677085696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160423_aux.ckt, PEqualNP.Outside.L_meta_160423_aux.basisC, by decide, by decide +kernel⟩
