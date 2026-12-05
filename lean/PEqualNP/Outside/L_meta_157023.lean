import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157023_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157023_aux

theorem PEqualNP.Outside.L_meta_157023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940097950125391872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157023_aux.C0, PEqualNP.Outside.L_meta_157023_aux.fan, by decide, by decide +kernel⟩
