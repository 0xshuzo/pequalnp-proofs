import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170644_aux

theorem PEqualNP.Outside.L_meta_170644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940274557428992136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170644_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170644_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
