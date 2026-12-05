import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165359_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165359_aux

theorem PEqualNP.Outside.L_meta_165359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727173013241855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165359_aux.C0, PEqualNP.Outside.L_meta_165359_aux.fan, by decide, by decide +kernel⟩
