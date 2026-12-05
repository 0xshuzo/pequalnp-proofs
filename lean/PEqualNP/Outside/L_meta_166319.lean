import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166319_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.not, [0]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.and, [7, 1]⟩,
  ⟨.or, [8, 3]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [10, 2]⟩,
  ⟨.or, [11, 7]⟩], 12⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166319_aux

open PEqualNP.Outside.L_meta_166319_aux in
theorem PEqualNP.Outside.L_meta_166319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070856726005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
