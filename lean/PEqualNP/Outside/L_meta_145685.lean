import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145685_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.or, [1, 3]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.and, [0, 2]⟩,
  ⟨.or, [7, 8]⟩], 9⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145685_aux

open PEqualNP.Outside.L_meta_145685_aux in
theorem PEqualNP.Outside.L_meta_145685 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708306412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
