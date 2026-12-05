import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153087_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153087_aux

theorem PEqualNP.Outside.L_meta_153087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455272078893296298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153087_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153087_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
