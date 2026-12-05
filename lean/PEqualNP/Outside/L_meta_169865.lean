import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169865_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [4, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169865_aux

theorem PEqualNP.Outside.L_meta_169865 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519189221867520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169865_aux.C0, PEqualNP.Outside.L_meta_169865_aux.fan, by decide, by decide +kernel⟩
