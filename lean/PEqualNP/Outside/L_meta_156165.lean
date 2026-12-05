import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156165_aux

theorem PEqualNP.Outside.L_meta_156165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377597005496560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156165_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156165_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
