import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170173_aux

theorem PEqualNP.Outside.L_meta_170173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414595114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170173_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170173_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
