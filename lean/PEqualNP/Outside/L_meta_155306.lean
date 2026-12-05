import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155306_aux

theorem PEqualNP.Outside.L_meta_155306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463646704795891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155306_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155306_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
