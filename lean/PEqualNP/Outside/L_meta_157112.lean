import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157112_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157112_aux

theorem PEqualNP.Outside.L_meta_157112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157112_aux.C0, PEqualNP.Outside.L_meta_157112_aux.fan, by decide, by decide +kernel⟩
