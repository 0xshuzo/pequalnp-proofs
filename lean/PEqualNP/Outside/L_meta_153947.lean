import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153947_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153947_aux

theorem PEqualNP.Outside.L_meta_153947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973624112990977996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153947_aux.C0, PEqualNP.Outside.L_meta_153947_aux.fan, by decide, by decide +kernel⟩
