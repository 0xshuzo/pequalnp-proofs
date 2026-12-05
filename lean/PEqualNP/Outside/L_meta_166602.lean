import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166602_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.or, [4, 2]⟩,
  ⟨.and, [6, 5]⟩,
  ⟨.not, [7]⟩,
  ⟨.and, [8, 0]⟩,
  ⟨.or, [9, 3]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166602_aux

open PEqualNP.Outside.L_meta_166602_aux in
theorem PEqualNP.Outside.L_meta_166602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966902375776170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
