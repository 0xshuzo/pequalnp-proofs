import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156180_aux

theorem PEqualNP.Outside.L_meta_156180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156180_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156180_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
