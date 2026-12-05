import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145187_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145187_aux

theorem PEqualNP.Outside.L_meta_145187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719105609201904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_145187_aux.C0, PEqualNP.Outside.L_meta_145187_aux.fan, by decide, by decide +kernel⟩
