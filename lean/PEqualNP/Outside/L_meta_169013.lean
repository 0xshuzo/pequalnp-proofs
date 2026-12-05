import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169013_aux

theorem PEqualNP.Outside.L_meta_169013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738164192324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169013_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169013_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
