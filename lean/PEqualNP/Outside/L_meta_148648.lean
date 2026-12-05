import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148648_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148648_aux

theorem PEqualNP.Outside.L_meta_148648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355224671236915 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148648_aux.C0, PEqualNP.Outside.L_meta_148648_aux.fan, by decide, by decide +kernel⟩
