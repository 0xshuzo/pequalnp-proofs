import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152289_aux

theorem PEqualNP.Outside.L_meta_152289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281062659891360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152289_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152289_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
