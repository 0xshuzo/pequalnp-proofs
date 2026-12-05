import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165536_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165536_aux

theorem PEqualNP.Outside.L_meta_165536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5834502343340589056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165536_aux.C0, PEqualNP.Outside.L_meta_165536_aux.fan, by decide, by decide +kernel⟩
