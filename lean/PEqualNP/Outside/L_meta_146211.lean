import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146211_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit := ⟨[
  ⟨.and, [1, 3]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.and, [4, 7]⟩,
  ⟨.not, [8]⟩,
  ⟨.and, [0, 9]⟩,
  ⟨.or, [10, 6]⟩], 11⟩

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate belongs
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146211_aux

open PEqualNP.Outside.L_meta_146211_aux in
theorem PEqualNP.Outside.L_meta_146211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700011601653329578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨circuit, fanIn, by decide +kernel, ?_⟩
  decide +kernel
