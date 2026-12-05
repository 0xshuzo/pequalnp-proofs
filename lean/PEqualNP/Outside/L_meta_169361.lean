import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169361_aux

theorem PEqualNP.Outside.L_meta_169361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365019180858929392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169361_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169361_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
