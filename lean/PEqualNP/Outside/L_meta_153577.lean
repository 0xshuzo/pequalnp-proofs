import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153577_aux

theorem PEqualNP.Outside.L_meta_153577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857821122560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153577_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153577_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
