import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157899_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157899_aux

theorem PEqualNP.Outside.L_meta_157899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669014861056136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157899_aux.C0, PEqualNP.Outside.L_meta_157899_aux.fan, by decide, by decide +kernel⟩
