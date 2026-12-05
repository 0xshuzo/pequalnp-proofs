import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152310_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152310_aux

theorem PEqualNP.Outside.L_meta_152310 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957421730039352524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152310_aux.C0, PEqualNP.Outside.L_meta_152310_aux.fan, by decide, by decide +kernel⟩
