import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165144_aux

theorem PEqualNP.Outside.L_meta_165144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038251937388169738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165144_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165144_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
