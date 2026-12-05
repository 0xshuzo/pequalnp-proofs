import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170427_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170427_aux

theorem PEqualNP.Outside.L_meta_170427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854666157824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170427_aux.C0, PEqualNP.Outside.L_meta_170427_aux.fan, by decide, by decide +kernel⟩
