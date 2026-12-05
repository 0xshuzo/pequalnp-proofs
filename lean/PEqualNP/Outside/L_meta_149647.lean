import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149647_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149647_aux

theorem PEqualNP.Outside.L_meta_149647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495520274481356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149647_aux.C0, PEqualNP.Outside.L_meta_149647_aux.fan, by decide, by decide +kernel⟩
