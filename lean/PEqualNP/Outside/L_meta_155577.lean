import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155577_aux

theorem PEqualNP.Outside.L_meta_155577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556349278978048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155577_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155577_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
