import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155000_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155000_aux

theorem PEqualNP.Outside.L_meta_155000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844437816279059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155000_aux.C0, PEqualNP.Outside.L_meta_155000_aux.fan, by decide, by decide +kernel⟩
