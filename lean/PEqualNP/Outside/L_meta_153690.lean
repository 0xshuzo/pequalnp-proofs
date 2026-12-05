import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153690_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153690_aux

theorem PEqualNP.Outside.L_meta_153690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910783466242048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153690_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153690_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
