import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154258_aux

theorem PEqualNP.Outside.L_meta_154258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481390260211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154258_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154258_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
