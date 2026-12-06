import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28116

private def actual (s x : Nat) : Nat := if x = 0 then s else x - 1
private def advance (s z : Nat) : Nat := if z = s then 0 else z + 1

private theorem actual_advance (s z : Nat) : actual s (advance s z) = z := by
  by_cases h : z = s
  · simp [actual, advance, h]
  · simp [actual, advance, h]

private abbrev Table := List (List (Nat × Bool))
private def row (R : Table) (x : Nat) := R.getD x []
private def cell (R : Table) (x y : Nat) := (row R x).getD y (0, false)
private def smaller (R : Table) (k x y : Nat) : Bool :=
  let r := (cell R x y).1
  decide (0 < r ∧ r < k)

private def checkCell (N : List (List Nat)) (s t : Nat) (R : Table) (x y : Nat) : Bool :=
  let (k, turnP) := cell R x y
  if k = 0 then true else
    if turnP then (N.getD (actual s x) []).all
      (fun z => (z == t) || (z == actual t y) || smaller R k (advance s z) y)
    else (N.getD (actual t y) []).all
      (fun z => (z == s) || (z == actual s x) || smaller R k x (advance t z))

private def checkRow (N : List (List Nat)) (s t : Nat) (R : Table) (x : Nat) : Bool :=
  (List.range (row R x).length).all (checkCell N s t R x)

private theorem getD_oob {α : Type} (L : List α) (i : Nat) (d : α) (h : ¬ i < L.length) :
    L.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private theorem cell_bounds (R : Table) (x y : Nat) (h : 0 < (cell R x y).1) :
    x < R.length ∧ y < (row R x).length := by
  have hy : y < (row R x).length := by
    by_contra ho
    unfold cell at h
    rw [getD_oob _ _ _ ho] at h
    exact Nat.not_lt_zero _ h
  refine ⟨?_, hy⟩
  by_contra ho
  unfold row at hy
  rw [getD_oob _ _ _ ho] at hy
  exact Nat.not_lt_zero _ hy

private theorem cert_sound (N : List (List Nat)) (s t : Nat) (R : Table)
    (checked : ∀ x, x < R.length → checkRow N s t R x = true)
    (initial : 0 < (cell R (s + 1) (t + 1)).1)
    (p q : Nat → Nat) (hp : p 0 = s) (hq : q 0 = t)
    (steps : ∀ i : Nat, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) [])
    (disjoint : ∀ i j, p i ≠ q j) : False := by
  have descend : ∀ k x y i j, 0 < (cell R x y).1 → (cell R x y).1 = k →
      actual s x = p i → actual t y = q j → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y i j hk he hpx hqy
      obtain ⟨hx, hy⟩ := cell_bounds R x y hk
      have valid := List.all_eq_true.mp (checked x hx) y (List.mem_range.mpr hy)
      cases hc : (cell R x y).2 with
      | false =>
        have hpq : q (j+1) ≠ actual s x := fun h => disjoint i (j+1) (hpx.symm.trans h.symm)
        have adj : q (j+1) ∈ N.getD (actual t y) [] := hqy.symm ▸ (steps j).2
        have allQ : (N.getD (actual t y) []).all
            (fun z => (z == s) || (z == actual s x) || smaller R k x (advance t z)) = true := by
          unfold checkCell at valid
          have hcell : cell R x y = (k, false) := Prod.ext he hc
          simpa [hcell, show k ≠ 0 by omega] using valid
        have hr := List.all_eq_true.mp allQ _ adj
        have hstart : q (j+1) ≠ s := fun h => disjoint 0 (j+1) (hp.trans h.symm)
        simp [hpq, hstart, smaller] at hr
        exact ih _ hr.2 x (advance t (q (j+1))) i (j+1) hr.1 rfl hpx (actual_advance _ _)
      | true =>
        have hpq : p (i+1) ≠ actual t y := fun h => disjoint (i+1) j (h.trans hqy)
        have adj : p (i+1) ∈ N.getD (actual s x) [] := hpx.symm ▸ (steps i).1
        have allP : (N.getD (actual s x) []).all
            (fun z => (z == t) || (z == actual t y) || smaller R k (advance s z) y) = true := by
          unfold checkCell at valid
          have hcell : cell R x y = (k, true) := Prod.ext he hc
          simpa [hcell, show k ≠ 0 by omega] using valid
        have hr := List.all_eq_true.mp allP _ adj
        have hstart : p (i+1) ≠ t := fun h => disjoint (i+1) 0 (h.trans hq.symm)
        simp [hpq, hstart, smaller] at hr
        exact ih _ hr.2 (advance s (p (i+1))) y (i+1) j hr.1 rfl (actual_advance _ _) hqy
  exact descend _ (s+1) (t+1) 0 0 initial rfl (by simp [actual, hp]) (by simp [actual, hq])


private def adj : List (List Nat) := [[3, 9, 10], [0, 16], [3, 4, 5, 7], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [1, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [1, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [1, 2]]
private def ranks : Table := [[],
    [(0,false),(0,false),(0,false),(16,false),(15,true),(14,true),(13,true),(0,false),(11,true)],
    [(0,false),(0,false),(0,false),(17,true)],
    [],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(13,true),(12,true),(0,false),(10,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(11,true),(0,false),(9,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(8,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(7,true)],
    [],
    [],
    [(0,false),(0,false),(0,false),(0,false),(14,false),(13,true),(12,true),(0,false),(10,true),(0,false),(0,false),(13,true),(12,true)],
    [(0,false),(0,false),(0,false),(0,false),(13,false),(12,false),(11,true),(0,false),(9,true),(0,false),(0,false),(0,false),(11,true),(10,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(11,false),(10,false),(9,true),(8,true),(0,false),(0,false),(0,false),(0,false),(9,true),(8,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(9,false),(8,false),(7,true),(0,false),(0,false),(0,false),(0,false),(0,false),(7,true),(6,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(6,false),(5,true),(0,false),(0,false),(0,false),(0,false),(0,false),(5,true),(4,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(5,false),(4,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(3,true)],
    [],
    [(0,false),(0,false),(0,false),(14,false),(13,false),(12,false),(11,true),(0,false),(9,true),(0,false),(0,false),(12,false),(11,true),(10,true),(0,false),(0,false),(0,false),(0,false),(1,true),(2,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(11,false),(10,false),(9,true),(8,true),(0,false),(0,false),(11,false),(10,false),(9,true),(8,true),(0,false),(0,false),(0,false),(0,false),(1,true),(2,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(9,false),(8,false),(7,true),(0,false),(0,false),(0,false),(9,false),(8,false),(7,true),(6,true),(0,false),(0,false),(0,false),(0,false),(1,true),(2,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(7,false),(6,false),(5,true),(0,false),(0,false),(0,false),(7,false),(6,false),(5,true),(4,true),(0,false),(0,false),(0,false),(0,false),(1,true),(2,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(5,false),(4,false),(0,false),(0,false),(0,false),(0,false),(5,false),(4,false),(3,true),(0,false),(0,false),(0,false),(0,false),(0,false),(1,true),(2,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(3,false),(0,false),(0,false),(0,false),(0,false),(0,false),(3,false),(2,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(1,true)],
    [(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(1,false)]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ x, x < ranks.length → checkRow adj 1 2 ranks x = true := by
  intro x hx
  change x < 24 at hx
  interval_cases x <;> decide

end PEqualNP.Outside.L_lib_28116

theorem PEqualNP.Outside.L_lib_28116 :
  let N : List (List ℕ) := [[3, 9, 10], [0, 16], [3, 4, 5, 7], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [1, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [1, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [1, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, step, disjoint⟩
  exact PEqualNP.Outside.L_lib_28116.cert_sound PEqualNP.Outside.L_lib_28116.adj 1 2 PEqualNP.Outside.L_lib_28116.ranks PEqualNP.Outside.L_lib_28116.checked
    (by decide) p q hp0 hq0 step disjoint
