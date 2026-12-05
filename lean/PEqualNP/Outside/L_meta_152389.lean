import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152389_aux

theorem PEqualNP.Outside.L_meta_152389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427341069319082257 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152389_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152389_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
