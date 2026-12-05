import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165679_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165679_aux

theorem PEqualNP.Outside.L_meta_165679 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755898088346413192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_165679_aux.C0, PEqualNP.Outside.L_meta_165679_aux.fan, by decide, by decide +kernel⟩
