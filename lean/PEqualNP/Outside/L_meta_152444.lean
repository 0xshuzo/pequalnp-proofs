import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152444_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152444_aux

theorem PEqualNP.Outside.L_meta_152444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433700174689005824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152444_aux.C0, PEqualNP.Outside.L_meta_152444_aux.fan, by decide, by decide +kernel⟩
