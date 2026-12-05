import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155480_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.not, [1]⟩,
  ⟨.and, [6, 0]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.and, [4, 8]⟩,
  ⟨.or, [9, 2]⟩], 10⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155480_aux

open PEqualNP.Outside.L_meta_155480_aux in
theorem PEqualNP.Outside.L_meta_155480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516391665904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
