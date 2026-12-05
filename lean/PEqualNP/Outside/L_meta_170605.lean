import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170605_aux

theorem PEqualNP.Outside.L_meta_170605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817605181688832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170605_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170605_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
