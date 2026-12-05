import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147334_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147334_aux

theorem PEqualNP.Outside.L_meta_147334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459574709238016682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147334_aux.C0, PEqualNP.Outside.L_meta_147334_aux.fan, by decide, by decide +kernel⟩
