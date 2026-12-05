import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154852_aux

theorem PEqualNP.Outside.L_meta_154852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273453090294988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154852_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154852_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
