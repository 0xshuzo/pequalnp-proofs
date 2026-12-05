import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155412_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [1, 4]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.not, [7]⟩,
  ⟨.or, [8, 9]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155412_aux

open PEqualNP.Outside.L_meta_155412_aux in
theorem PEqualNP.Outside.L_meta_155412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11067971385377248597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
