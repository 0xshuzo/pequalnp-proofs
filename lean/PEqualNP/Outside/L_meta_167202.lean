import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167202_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [0, 1]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.and, [3, 7]⟩,
  ⟨.not, [8]⟩,
  ⟨.and, [6, 9]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167202_aux

open PEqualNP.Outside.L_meta_167202_aux in
theorem PEqualNP.Outside.L_meta_167202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38289977050138760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
