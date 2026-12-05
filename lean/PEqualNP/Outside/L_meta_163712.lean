import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163712_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_163712_aux

theorem PEqualNP.Outside.L_meta_163712 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727537832816880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_163712_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163712_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
