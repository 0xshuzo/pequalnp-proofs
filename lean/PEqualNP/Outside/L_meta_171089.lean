import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171089_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171089_aux

theorem PEqualNP.Outside.L_meta_171089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884381724864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171089_aux.C0, PEqualNP.Outside.L_meta_171089_aux.fan, by decide, by decide +kernel⟩
