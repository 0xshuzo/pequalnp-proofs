import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165965_aux

theorem PEqualNP.Outside.L_meta_165965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107620934305058570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165965_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165965_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
