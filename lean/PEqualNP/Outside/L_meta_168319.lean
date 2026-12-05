import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168319_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168319_aux

theorem PEqualNP.Outside.L_meta_168319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859415158579 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_168319_aux.C0, PEqualNP.Outside.L_meta_168319_aux.fan, by decide, by decide +kernel⟩
