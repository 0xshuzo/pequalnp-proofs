import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142115_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142115_aux

theorem PEqualNP.Outside.L_meta_142115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250071361912832000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_142115_aux.C0, PEqualNP.Outside.L_meta_142115_aux.fan, by decide, by decide +kernel⟩
