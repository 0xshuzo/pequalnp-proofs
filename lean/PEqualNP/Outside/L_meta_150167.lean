import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150167_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150167_aux

theorem PEqualNP.Outside.L_meta_150167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408451295477354704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150167_aux.C0, PEqualNP.Outside.L_meta_150167_aux.fan, by decide, by decide +kernel⟩
