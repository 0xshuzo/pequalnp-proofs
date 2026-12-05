import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154876_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154876_aux

theorem PEqualNP.Outside.L_meta_154876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756194296776359936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154876_aux.C0, PEqualNP.Outside.L_meta_154876_aux.fan, by decide, by decide +kernel⟩
