import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165624_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165624_aux

theorem PEqualNP.Outside.L_meta_165624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1442805759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165624_aux.C0, PEqualNP.Outside.L_meta_165624_aux.fan, by decide, by decide +kernel⟩
