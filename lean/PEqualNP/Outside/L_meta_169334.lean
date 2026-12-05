import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169334_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169334_aux

theorem PEqualNP.Outside.L_meta_169334 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726159337069475839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169334_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169334_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
