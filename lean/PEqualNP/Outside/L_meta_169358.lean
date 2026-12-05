import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169358_aux

theorem PEqualNP.Outside.L_meta_169358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654092234784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169358_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169358_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
