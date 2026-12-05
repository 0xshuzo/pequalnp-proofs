import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145699_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145699_aux

theorem PEqualNP.Outside.L_meta_145699 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084855562397962320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145699_aux.C0, PEqualNP.Outside.L_meta_145699_aux.fan, by decide, by decide +kernel⟩
