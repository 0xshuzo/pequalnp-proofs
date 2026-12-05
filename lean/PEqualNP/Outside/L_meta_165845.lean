import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165845_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165845_aux

theorem PEqualNP.Outside.L_meta_165845 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510262536618901504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_165845_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165845_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
