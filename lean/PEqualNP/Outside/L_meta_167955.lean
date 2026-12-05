import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167955_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167955_aux

theorem PEqualNP.Outside.L_meta_167955 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12286007252489373824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_167955_aux.C0, PEqualNP.Outside.L_meta_167955_aux.fan, by decide, by decide +kernel⟩
