import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164829_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164829_aux

theorem PEqualNP.Outside.L_meta_164829 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14123499540954791936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_164829_aux.C0, PEqualNP.Outside.L_meta_164829_aux.fan, by decide, by decide +kernel⟩
