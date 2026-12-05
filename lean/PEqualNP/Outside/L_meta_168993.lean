import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168993_aux

theorem PEqualNP.Outside.L_meta_168993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867947632156455859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168993_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168993_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
