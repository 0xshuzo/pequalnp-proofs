import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145976_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.not, [6]⟩,
  ⟨.and, [4, 7]⟩,
  ⟨.or, [5, 8]⟩], 9⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145976_aux

open PEqualNP.Outside.L_meta_145976_aux in
theorem PEqualNP.Outside.L_meta_145976 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069700911104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
