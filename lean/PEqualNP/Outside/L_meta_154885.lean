import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154885_aux

theorem PEqualNP.Outside.L_meta_154885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081952508187508735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154885_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154885_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
