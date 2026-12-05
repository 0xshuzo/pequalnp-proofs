import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148093_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148093_aux

theorem PEqualNP.Outside.L_meta_148093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345297163694080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148093_aux.C0, PEqualNP.Outside.L_meta_148093_aux.fan, by decide, by decide +kernel⟩
