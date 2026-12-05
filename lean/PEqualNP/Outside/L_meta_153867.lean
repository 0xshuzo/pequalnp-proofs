import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153867_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153867_aux

theorem PEqualNP.Outside.L_meta_153867 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993590070673459 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153867_aux.C0, PEqualNP.Outside.L_meta_153867_aux.fan, by decide, by decide +kernel⟩
