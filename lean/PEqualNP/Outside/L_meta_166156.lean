import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166156_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166156_aux

theorem PEqualNP.Outside.L_meta_166156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714295463772364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166156_aux.C0, PEqualNP.Outside.L_meta_166156_aux.fan, by decide, by decide +kernel⟩

