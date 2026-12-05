import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146166_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.or, [1, 4]⟩,
  ⟨.and, [3, 0]⟩,
  ⟨.not, [2]⟩,
  ⟨.and, [8, 7]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [6, 10]⟩], 11⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146166_aux

open PEqualNP.Outside.L_meta_146166_aux in
theorem PEqualNP.Outside.L_meta_146166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726103042933114060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
