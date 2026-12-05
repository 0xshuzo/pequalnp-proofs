import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156986_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156986_aux

theorem PEqualNP.Outside.L_meta_156986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521897266639859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156986_aux.C0, PEqualNP.Outside.L_meta_156986_aux.fan, by decide, by decide +kernel⟩
