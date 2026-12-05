import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148453_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148453_aux

theorem PEqualNP.Outside.L_meta_148453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073651420296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148453_aux.C0, PEqualNP.Outside.L_meta_148453_aux.fan, by decide, by decide +kernel⟩
