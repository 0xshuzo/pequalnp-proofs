import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170556_aux

theorem PEqualNP.Outside.L_meta_170556 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230550400824503551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170556_aux.C0, PEqualNP.Outside.L_meta_170556_aux.fan, by decide, by decide +kernel⟩
