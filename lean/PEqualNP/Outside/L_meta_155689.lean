import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155689_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155689_aux

theorem PEqualNP.Outside.L_meta_155689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335611354794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155689_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155689_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
