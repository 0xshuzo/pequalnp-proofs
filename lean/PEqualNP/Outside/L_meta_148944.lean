import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148944_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [3, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148944_aux

theorem PEqualNP.Outside.L_meta_148944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5476601448529710080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148944_aux.C0, PEqualNP.Outside.L_meta_148944_aux.fan, by decide, by decide +kernel⟩
