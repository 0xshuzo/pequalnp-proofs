import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152760_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152760_aux

theorem PEqualNP.Outside.L_meta_152760 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17329851366121668608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152760_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152760_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
