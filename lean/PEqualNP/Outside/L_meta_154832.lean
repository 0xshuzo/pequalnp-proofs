import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154832_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154832_aux

theorem PEqualNP.Outside.L_meta_154832 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216883868427878400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154832_aux.C0, PEqualNP.Outside.L_meta_154832_aux.fan, by decide, by decide +kernel⟩
