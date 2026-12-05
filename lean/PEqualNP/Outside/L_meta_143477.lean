import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143477_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143477_aux

theorem PEqualNP.Outside.L_meta_143477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857253684407173120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143477_aux.C0, PEqualNP.Outside.L_meta_143477_aux.fan, by decide, by decide +kernel⟩
