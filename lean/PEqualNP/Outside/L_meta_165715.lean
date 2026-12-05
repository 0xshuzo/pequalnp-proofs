import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165715_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165715_aux

theorem PEqualNP.Outside.L_meta_165715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394966909812736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165715_aux.C0, PEqualNP.Outside.L_meta_165715_aux.fan, by decide, by decide +kernel⟩

