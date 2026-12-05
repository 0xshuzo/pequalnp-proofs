import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168600_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168600_aux

theorem PEqualNP.Outside.L_meta_168600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57434965561835520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168600_aux.C0, PEqualNP.Outside.L_meta_168600_aux.fan, by decide, by decide +kernel⟩
