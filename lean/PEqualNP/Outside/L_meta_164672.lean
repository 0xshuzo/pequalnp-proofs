import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164672_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164672_aux

theorem PEqualNP.Outside.L_meta_164672 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (154532923346060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_164672_aux.C0, PEqualNP.Outside.L_meta_164672_aux.fan, by decide, by decide +kernel⟩
