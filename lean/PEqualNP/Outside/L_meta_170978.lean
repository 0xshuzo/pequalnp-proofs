import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170978_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170978_aux

theorem PEqualNP.Outside.L_meta_170978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274877906944000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170978_aux.C0, PEqualNP.Outside.L_meta_170978_aux.fan, by decide, by decide +kernel⟩
