import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154383_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154383_aux

theorem PEqualNP.Outside.L_meta_154383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148909172197969920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154383_aux.C0, PEqualNP.Outside.L_meta_154383_aux.fan, by decide, by decide +kernel⟩
