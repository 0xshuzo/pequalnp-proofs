import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168507_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168507_aux

theorem PEqualNP.Outside.L_meta_168507 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555122706600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168507_aux.C0, PEqualNP.Outside.L_meta_168507_aux.fan, by decide, by decide +kernel⟩
