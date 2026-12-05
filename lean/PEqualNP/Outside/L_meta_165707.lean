import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165707_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165707_aux

theorem PEqualNP.Outside.L_meta_165707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602775429120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165707_aux.C0, PEqualNP.Outside.L_meta_165707_aux.fan, by decide, by decide +kernel⟩

