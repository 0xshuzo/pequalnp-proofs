import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170853_aux

theorem PEqualNP.Outside.L_meta_170853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922862436253615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170853_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170853_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
