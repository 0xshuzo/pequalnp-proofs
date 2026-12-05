import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153082_aux

theorem PEqualNP.Outside.L_meta_153082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072648458176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153082_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153082_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
