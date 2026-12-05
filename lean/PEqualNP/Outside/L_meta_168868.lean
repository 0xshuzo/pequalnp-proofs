import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168868_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168868_aux

theorem PEqualNP.Outside.L_meta_168868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446682505353332736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168868_aux.C0, PEqualNP.Outside.L_meta_168868_aux.fan, by decide, by decide +kernel⟩
