import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166725_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166725_aux

theorem PEqualNP.Outside.L_meta_166725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348810446942770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166725_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166725_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
