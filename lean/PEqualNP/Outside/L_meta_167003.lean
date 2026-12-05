import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167003_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.not, [0]⟩,
  ⟨.not, [1]⟩,
  ⟨.and, [5, 7]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.and, [9, 4]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167003_aux

open PEqualNP.Outside.L_meta_167003_aux in
theorem PEqualNP.Outside.L_meta_167003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608349214173626368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
