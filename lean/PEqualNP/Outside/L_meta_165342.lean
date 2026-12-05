import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165342_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165342_aux

theorem PEqualNP.Outside.L_meta_165342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425492941824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165342_aux.C0, PEqualNP.Outside.L_meta_165342_aux.fan, by decide, by decide +kernel⟩
