import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153046_aux

theorem PEqualNP.Outside.L_meta_153046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472344853326610239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153046_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153046_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
