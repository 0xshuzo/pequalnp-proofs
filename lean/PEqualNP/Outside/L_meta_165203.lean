import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165203_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165203_aux

theorem PEqualNP.Outside.L_meta_165203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020505831444224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165203_aux.C0, PEqualNP.Outside.L_meta_165203_aux.fan, by decide, by decide +kernel⟩

