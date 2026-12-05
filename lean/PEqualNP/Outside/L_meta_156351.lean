import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156351_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156351_aux

theorem PEqualNP.Outside.L_meta_156351 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743781651775418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156351_aux.C0, PEqualNP.Outside.L_meta_156351_aux.fan, by decide, by decide +kernel⟩
