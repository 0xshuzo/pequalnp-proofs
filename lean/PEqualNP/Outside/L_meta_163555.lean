import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163555_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163555_aux

theorem PEqualNP.Outside.L_meta_163555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641524088074480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_163555_aux.C0, PEqualNP.Outside.L_meta_163555_aux.fan, by decide, by decide +kernel⟩
