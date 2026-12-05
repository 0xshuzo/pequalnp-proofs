import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167464_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167464_aux

theorem PEqualNP.Outside.L_meta_167464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361587674040762367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167464_aux.C0, PEqualNP.Outside.L_meta_167464_aux.fan, by decide, by decide +kernel⟩
