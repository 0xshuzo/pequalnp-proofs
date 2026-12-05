import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153003_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153003_aux

theorem PEqualNP.Outside.L_meta_153003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743992105172896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153003_aux.C0, PEqualNP.Outside.L_meta_153003_aux.fan, by decide, by decide +kernel⟩
