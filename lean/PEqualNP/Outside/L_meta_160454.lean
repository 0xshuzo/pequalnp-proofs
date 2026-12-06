import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160454_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160454_aux

theorem PEqualNP.Outside.L_meta_160454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502463420104703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160454_aux.ckt, PEqualNP.Outside.L_meta_160454_aux.basisC, by decide, by decide +kernel⟩
