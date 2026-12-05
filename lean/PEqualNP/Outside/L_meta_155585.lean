import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155585_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155585_aux

theorem PEqualNP.Outside.L_meta_155585 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432369939139587584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155585_aux.C0, PEqualNP.Outside.L_meta_155585_aux.fan, by decide, by decide +kernel⟩
