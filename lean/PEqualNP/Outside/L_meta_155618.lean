import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155618_aux

theorem PEqualNP.Outside.L_meta_155618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155618_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155618_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
