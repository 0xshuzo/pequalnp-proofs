import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171178_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171178_aux

theorem PEqualNP.Outside.L_meta_171178 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446559355756042239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_171178_aux.C0, PEqualNP.Outside.L_meta_171178_aux.fan, by decide, by decide +kernel⟩
