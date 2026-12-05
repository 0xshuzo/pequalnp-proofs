import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167751_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167751_aux

theorem PEqualNP.Outside.L_meta_167751 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376170396159311871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_167751_aux.C0, PEqualNP.Outside.L_meta_167751_aux.fan, by decide, by decide +kernel⟩
