import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156915_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156915_aux

theorem PEqualNP.Outside.L_meta_156915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249966911171502080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_156915_aux.C0, PEqualNP.Outside.L_meta_156915_aux.fan, by decide, by decide +kernel⟩
