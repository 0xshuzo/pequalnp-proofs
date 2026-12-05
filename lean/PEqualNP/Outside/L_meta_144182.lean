import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144182_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [13, 5]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144182_aux

theorem PEqualNP.Outside.L_meta_144182 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149988851708592128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_144182_aux.C0, PEqualNP.Outside.L_meta_144182_aux.fan, by decide, by decide +kernel⟩
