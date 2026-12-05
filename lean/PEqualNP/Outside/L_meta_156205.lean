import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156205_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156205_aux

theorem PEqualNP.Outside.L_meta_156205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123136169259040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156205_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156205_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
