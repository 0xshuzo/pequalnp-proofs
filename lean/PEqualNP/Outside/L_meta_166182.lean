import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166182_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166182_aux

theorem PEqualNP.Outside.L_meta_166182 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361696448964002049 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166182_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166182_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
