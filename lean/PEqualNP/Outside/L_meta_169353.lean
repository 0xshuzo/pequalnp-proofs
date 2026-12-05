import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169353_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169353_aux

theorem PEqualNP.Outside.L_meta_169353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073541121520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169353_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169353_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
