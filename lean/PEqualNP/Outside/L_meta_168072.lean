import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168072_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168072_aux

theorem PEqualNP.Outside.L_meta_168072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046756087758901488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168072_aux.C0, PEqualNP.Outside.L_meta_168072_aux.fan, by decide, by decide +kernel⟩
