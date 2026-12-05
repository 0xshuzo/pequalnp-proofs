import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155435_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [2, 5]⟩,
  ⟨.not, [3]⟩,
  ⟨.or, [4, 1]⟩,
  ⟨.or, [7, 6]⟩,
  ⟨.and, [9, 8]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155435_aux

open PEqualNP.Outside.L_meta_155435_aux in
theorem PEqualNP.Outside.L_meta_155435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365810670586495180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
