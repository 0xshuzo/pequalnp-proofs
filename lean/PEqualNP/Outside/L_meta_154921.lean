import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154921_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154921_aux

theorem PEqualNP.Outside.L_meta_154921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225223266986688511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154921_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154921_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
