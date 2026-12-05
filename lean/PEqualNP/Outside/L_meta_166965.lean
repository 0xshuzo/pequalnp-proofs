import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166965_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_166965_aux

theorem PEqualNP.Outside.L_meta_166965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3422604424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_166965_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166965_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
