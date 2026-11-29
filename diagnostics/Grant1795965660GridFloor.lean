import PEqualNP.Defs

namespace GridFloor18818

def floorCost (r : Nat) : Nat :=
  match r with
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 7
  | 5 => 10
  | 6 => 12
  | r => 2 * r + 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem small : ∀ r c t : Fin 14, 2 ≤ r.val → 2 ≤ c.val →
    t.val ≤ r.val * c.val →
    45 + t.val + r.val + c.val ≤ 53 + floorCost r.val + floorCost c.val ∧
    (53 + floorCost r.val + floorCost c.val ≤ 45 + t.val + r.val + c.val →
      t.val = 12 ∧ ((r.val = 3 ∧ c.val = 4) ∨ (r.val = 4 ∧ c.val = 3))) := by
  decide +kernel

theorem paid_grid (r c t a b s : Nat) (hr : 2 ≤ r) (hc : 2 ≤ c)
    (hrt : r ≤ t) (hct : c ≤ t) (ht : t ≤ 13) (cells : t ≤ r*c)
    (ha : floorCost r ≤ a) (hb : floorCost c ≤ b)
    (budget : 13 + 3*(13-t) + (t-r) + (t-c) + a + b + 1 ≤ s) :
    45 ≤ s ∧ (s = 45 → t = 12 ∧ ((r = 3 ∧ c = 4) ∨ (r = 4 ∧ c = 3))) := by
  have h := small ⟨r, by omega⟩ ⟨c, by omega⟩ ⟨t, by omega⟩ hr hc cells
  change 45+t+r+c ≤ 53+floorCost r+floorCost c ∧
    (53+floorCost r+floorCost c ≤ 45+t+r+c →
      t = 12 ∧ ((r = 3 ∧ c = 4) ∨ (r = 4 ∧ c = 3))) at h
  exact ⟨by omega, fun e => h.2 (by omega)⟩

end GridFloor18818
