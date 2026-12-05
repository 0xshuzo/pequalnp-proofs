import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166205_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.or, [1, 4]⟩,
  ⟨.and, [6, 2]⟩,
  ⟨.or, [7, 0]⟩,
  ⟨.or, [2, 8]⟩,
  ⟨.and, [9, 3]⟩,
  ⟨.or, [10, 7]⟩], 11⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166205_aux

open PEqualNP.Outside.L_meta_166205_aux in
theorem PEqualNP.Outside.L_meta_166205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228210643303104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
