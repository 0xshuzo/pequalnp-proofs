import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152023_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152023_aux

theorem PEqualNP.Outside.L_meta_152023 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362657684584648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152023_aux.C0, PEqualNP.Outside.L_meta_152023_aux.fan, by decide, by decide +kernel⟩
