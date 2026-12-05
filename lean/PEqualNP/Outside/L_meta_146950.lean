import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146950_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146950_aux

theorem PEqualNP.Outside.L_meta_146950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269066998566024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146950_aux.C0, PEqualNP.Outside.L_meta_146950_aux.fan, by decide, by decide +kernel⟩
