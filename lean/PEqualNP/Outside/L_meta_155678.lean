import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155678_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155678_aux

theorem PEqualNP.Outside.L_meta_155678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216199304257794048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155678_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155678_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
