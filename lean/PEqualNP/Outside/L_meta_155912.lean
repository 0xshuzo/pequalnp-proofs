import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155912_aux

theorem PEqualNP.Outside.L_meta_155912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017207296560911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155912_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155912_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
