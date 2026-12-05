import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165392_aux

theorem PEqualNP.Outside.L_meta_165392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782709883820331008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165392_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165392_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
