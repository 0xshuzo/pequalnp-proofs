import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155616_aux

theorem PEqualNP.Outside.L_meta_155616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246664466367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155616_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155616_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
