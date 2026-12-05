import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152156_aux

theorem PEqualNP.Outside.L_meta_152156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248998299520729087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152156_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152156_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
