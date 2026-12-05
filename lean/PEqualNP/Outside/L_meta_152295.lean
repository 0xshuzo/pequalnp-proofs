import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152295_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152295_aux

theorem PEqualNP.Outside.L_meta_152295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277896107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152295_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152295_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
