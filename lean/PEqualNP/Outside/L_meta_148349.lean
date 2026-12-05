import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148349_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148349_aux

theorem PEqualNP.Outside.L_meta_148349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189047685795599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148349_aux.C0, PEqualNP.Outside.L_meta_148349_aux.fan, by decide, by decide +kernel⟩
