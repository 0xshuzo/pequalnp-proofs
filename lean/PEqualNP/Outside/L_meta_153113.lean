import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153113_aux

theorem PEqualNP.Outside.L_meta_153113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710684622271479808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153113_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153113_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
