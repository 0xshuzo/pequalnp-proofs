import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154925_aux

theorem PEqualNP.Outside.L_meta_154925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443912766590873840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154925_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154925_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
