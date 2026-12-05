import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156175_aux

theorem PEqualNP.Outside.L_meta_156175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640791248752720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156175_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156175_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
