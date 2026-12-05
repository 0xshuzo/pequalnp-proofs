import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171092_aux

theorem PEqualNP.Outside.L_meta_171092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (307445733488084036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171092_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171092_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
