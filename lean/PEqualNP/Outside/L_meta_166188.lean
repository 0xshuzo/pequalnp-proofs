import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166188_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166188_aux

theorem PEqualNP.Outside.L_meta_166188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727447891140832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166188_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166188_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
