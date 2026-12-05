import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147317_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147317_aux

theorem PEqualNP.Outside.L_meta_147317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071562067968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147317_aux.C0, PEqualNP.Outside.L_meta_147317_aux.fan, by decide, by decide +kernel⟩
