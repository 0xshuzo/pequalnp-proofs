import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155541_aux

theorem PEqualNP.Outside.L_meta_155541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5353172789849243712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155541_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155541_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
