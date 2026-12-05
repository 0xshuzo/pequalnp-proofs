import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170181_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170181_aux

theorem PEqualNP.Outside.L_meta_170181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158513696416989183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170181_aux.C0, PEqualNP.Outside.L_meta_170181_aux.fan, by decide, by decide +kernel⟩
