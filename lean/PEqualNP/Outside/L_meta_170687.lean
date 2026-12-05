import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170687_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170687_aux

theorem PEqualNP.Outside.L_meta_170687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587260718525378286 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170687_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170687_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
