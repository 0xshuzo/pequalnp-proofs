import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_163885_aux

theorem PEqualNP.Outside.L_meta_163885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462525701684992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_163885_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163885_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
