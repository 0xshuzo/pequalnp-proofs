import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146216_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [0, 3]⟩,
  ⟨.or, [2, 6]⟩,
  ⟨.and, [7, 2]⟩,
  ⟨.and, [0, 8]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [10, 7]⟩], 11⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146216_aux

open PEqualNP.Outside.L_meta_146216_aux in
theorem PEqualNP.Outside.L_meta_146216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6507800762709465680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
