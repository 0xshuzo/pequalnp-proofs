import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157122_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157122_aux

theorem PEqualNP.Outside.L_meta_157122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (55190329762338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157122_aux.C0, PEqualNP.Outside.L_meta_157122_aux.fan, by decide, by decide +kernel⟩
