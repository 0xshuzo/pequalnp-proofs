import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147985_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147985_aux

theorem PEqualNP.Outside.L_meta_147985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888546185264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147985_aux.C0, PEqualNP.Outside.L_meta_147985_aux.fan, by decide, by decide +kernel⟩
