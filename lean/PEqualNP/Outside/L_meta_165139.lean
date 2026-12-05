import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165139_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165139_aux

theorem PEqualNP.Outside.L_meta_165139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710373940687103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165139_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165139_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
