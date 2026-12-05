import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168133_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168133_aux

theorem PEqualNP.Outside.L_meta_168133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757399673991909584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168133_aux.C0, PEqualNP.Outside.L_meta_168133_aux.fan, by decide, by decide +kernel⟩
