import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155093_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155093_aux

theorem PEqualNP.Outside.L_meta_155093 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14761898923883757648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155093_aux.C0, PEqualNP.Outside.L_meta_155093_aux.fan, by decide, by decide +kernel⟩
