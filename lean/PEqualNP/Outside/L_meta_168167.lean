import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168167_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168167_aux

theorem PEqualNP.Outside.L_meta_168167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162939305983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168167_aux.C0, PEqualNP.Outside.L_meta_168167_aux.fan, by decide, by decide +kernel⟩
