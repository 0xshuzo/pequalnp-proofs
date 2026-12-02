import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.ArmThirtyNine

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem envelope : ∀ (m n : Fin 7) (p q : Fin 25),
    m.val+n.val ≤ 6 → p.val ≤ 4*(6-n.val) → q.val ≤ 4*(6-m.val) →
    (m.val+p.val)*(n.val+q.val) ≤ 60 → m.val*q.val+n.val*p.val ≤ 39 := by
  intro m
  fin_cases m <;> decide +kernel

theorem free_slots {k m f : ℕ} (count : k ≤ 17) (split : m+f=k)
    (arms : 240 ≤ f*39) : m ≤ 10 := by omega

end PEqualNP.Outside.L_meta_10008.ArmThirtyNine
