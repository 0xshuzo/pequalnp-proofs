import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167123_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167123_aux

theorem PEqualNP.Outside.L_meta_167123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442428421851054080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167123_aux.C0, PEqualNP.Outside.L_meta_167123_aux.fan, by decide, by decide +kernel⟩
