import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153067_aux

theorem PEqualNP.Outside.L_meta_153067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398893324805428565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153067_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153067_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
