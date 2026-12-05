import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166283_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [1, 3]⟩,
  ⟨.or, [6, 4]⟩,
  ⟨.or, [4, 7]⟩,
  ⟨.and, [8, 6]⟩,
  ⟨.or, [8, 3]⟩,
  ⟨.and, [4, 9]⟩,
  ⟨.not, [10]⟩,
  ⟨.or, [12, 11]⟩], 13⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166283_aux

open PEqualNP.Outside.L_meta_166283_aux in
theorem PEqualNP.Outside.L_meta_166283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699750282376511743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
