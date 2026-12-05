import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149187_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149187_aux

theorem PEqualNP.Outside.L_meta_149187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689295831216882435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149187_aux.C0, PEqualNP.Outside.L_meta_149187_aux.fan, by decide, by decide +kernel⟩
