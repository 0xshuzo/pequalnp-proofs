import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28783

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[5, 6], [2, 7], [8, 9], [4, 10], [0, 11], [1, 2, 6], [1, 2], [2, 3],
   [3, 4, 9], [3, 4], [0, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (s : Nat) : Bool :=
  (List.range 12).all fun v => !s.testBit v ||
    (g v).any fun w => decide (w < 12) && s.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    {s x : Nat} (hc : closed g s = true) (hx : x < 12) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 12 ∧ s.testBit (p i) = true := by
  let V := {v : Nat // v < 12 ∧ s.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 12).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 12) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 12) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (Nat × List Nat) := [
    (7, [1, 102, 0, 0, 102, 103, 102, 0, 104, 102, 26, 102]),
    (1, [2, 0, 0, 10, 80, 81, 80, 0, 82, 80, 18, 80]),
    (9, [52, 3, 61, 0, 0, 62, 63, 64, 65, 0, 66, 5]),
    (6, [53, 0, 0, 53, 53, 53, 0, 53, 53, 4, 53, 53]),
    (10, [0, 54, 55, 55, 0, 56, 57, 58, 55, 59, 0, 60]),
    (4, [0, 67, 6, 75, 0, 76, 67, 75, 77, 78, 75, 0]),
    (6, [68, 0, 0, 68, 68, 68, 0, 68, 68, 7, 68, 8]),
    (10, [0, 54, 55, 55, 0, 56, 57, 58, 55, 59, 0, 60]),
    (10, [0, 54, 55, 55, 0, 56, 57, 58, 55, 59, 0, 9]),
    (11, [0, 0, 69, 70, 71, 72, 71, 73, 74, 71, 70, 0]),
    (9, [52, 11, 61, 0, 0, 62, 63, 64, 65, 0, 66, 13]),
    (6, [53, 0, 0, 53, 53, 53, 0, 53, 53, 12, 53, 53]),
    (10, [0, 54, 55, 55, 0, 56, 57, 79, 55, 59, 0, 60]),
    (4, [0, 67, 14, 75, 0, 76, 67, 75, 77, 78, 75, 0]),
    (6, [68, 0, 0, 68, 68, 68, 0, 68, 68, 15, 68, 16]),
    (10, [0, 54, 55, 55, 0, 56, 57, 79, 55, 59, 0, 60]),
    (10, [0, 54, 55, 55, 0, 56, 57, 79, 55, 59, 0, 17]),
    (11, [0, 0, 69, 70, 71, 72, 71, 73, 74, 71, 70, 0]),
    (3, [83, 19, 86, 0, 0, 87, 88, 89, 86, 90, 0, 21]),
    (6, [84, 0, 0, 20, 84, 84, 0, 84, 85, 84, 84, 84]),
    (9, [52, 53, 61, 0, 0, 62, 63, 64, 65, 0, 66, 68]),
    (11, [0, 0, 91, 91, 92, 93, 94, 95, 96, 92, 22, 0]),
    (9, [52, 97, 61, 0, 0, 62, 63, 64, 65, 0, 66, 23]),
    (4, [0, 98, 24, 75, 0, 100, 98, 75, 77, 78, 101, 0]),
    (6, [99, 0, 0, 68, 99, 99, 0, 99, 68, 99, 99, 25]),
    (10, [0, 54, 55, 55, 0, 56, 57, 79, 55, 59, 0, 70]),
    (1, [27, 0, 0, 35, 80, 81, 80, 0, 82, 80, 44, 80]),
    (3, [105, 28, 86, 0, 0, 87, 88, 89, 86, 90, 0, 30]),
    (6, [84, 0, 0, 29, 84, 84, 0, 84, 85, 84, 84, 84]),
    (9, [52, 53, 61, 0, 0, 62, 63, 64, 65, 0, 66, 68]),
    (11, [0, 0, 91, 91, 92, 93, 94, 95, 96, 92, 31, 0]),
    (9, [52, 97, 61, 0, 0, 62, 63, 64, 65, 0, 66, 32]),
    (4, [0, 106, 33, 75, 0, 113, 106, 114, 77, 78, 114, 0]),
    (6, [99, 0, 0, 68, 99, 99, 0, 99, 68, 99, 99, 34]),
    (10, [0, 107, 108, 108, 0, 109, 110, 58, 108, 111, 0, 112]),
    (9, [52, 36, 61, 0, 0, 62, 63, 64, 65, 0, 66, 38]),
    (6, [53, 0, 0, 53, 53, 53, 0, 53, 53, 37, 53, 53]),
    (3, [105, 84, 86, 0, 0, 87, 88, 115, 86, 90, 0, 99]),
    (4, [0, 67, 39, 75, 0, 76, 67, 75, 77, 78, 75, 0]),
    (6, [68, 0, 0, 68, 68, 68, 0, 68, 68, 40, 68, 41]),
    (3, [105, 84, 86, 0, 0, 87, 88, 115, 86, 90, 0, 99]),
    (3, [105, 84, 86, 0, 0, 87, 88, 115, 86, 90, 0, 42]),
    (11, [0, 0, 91, 91, 71, 93, 71, 73, 74, 71, 43, 0]),
    (10, [0, 107, 116, 116, 0, 117, 118, 79, 116, 119, 0, 120]),
    (3, [105, 45, 86, 0, 0, 87, 88, 89, 86, 90, 0, 47]),
    (6, [84, 0, 0, 46, 84, 84, 0, 84, 85, 84, 84, 84]),
    (9, [52, 53, 61, 0, 0, 62, 63, 64, 65, 0, 66, 68]),
    (11, [0, 0, 91, 91, 92, 93, 94, 95, 96, 92, 48, 0]),
    (9, [52, 97, 61, 0, 0, 62, 63, 64, 65, 0, 66, 49]),
    (4, [0, 106, 50, 75, 0, 113, 106, 114, 77, 78, 114, 0]),
    (6, [99, 0, 0, 68, 99, 99, 0, 99, 68, 99, 99, 51]),
    (10, [0, 107, 116, 116, 0, 117, 118, 79, 116, 119, 0, 120])]

def leaves : List (Nat × Nat) := [
  (549, 3546), (518, 3577), (1294, 2801), (1292, 2803), (1324, 2771), (1356, 2739),
  (1420, 2675), (1548, 2547), (3342, 753), (516, 3579), (548, 3547), (580, 3515),
  (644, 3451), (772, 3323), (1573, 2522), (2597, 1498), (2566, 1529), (2564, 1531),
  (3340, 755), (1325, 2640), (2596, 1499), (2692, 1403), (1581, 2384), (2566, 1432),
  (2629, 1466), (1581, 272), (1325, 528), (1420, 2673), (1325, 2642), (1357, 2610),
  (1581, 2386), (301, 3666), (270, 3825), (526, 3569), (268, 3827), (300, 3795),
  (332, 3763), (396, 3699), (524, 3571), (2316, 1779), (1325, 2576), (2348, 1747),
  (2380, 1715), (2444, 1651), (1581, 2320), (518, 3480), (2349, 1618), (2318, 1777),
  (2381, 1586), (2318, 1552), (1325, 2770), (1357, 2738), (1581, 2514), (301, 3794),
  (2349, 1746), (1294, 2673), (1292, 2675), (1324, 2643), (1356, 2611), (1548, 2419),
  (3340, 627), (2381, 1714), (2318, 1680), (396, 3697), (1292, 2673), (1324, 2641),
  (3652, 443), (1548, 2417), (3588, 507)]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, n, g =>
    if n < 52 then
      let (v, row) := branches.getD n (12, [])
      decide (v < 12 ∧ (g v).length < 3) && (List.range 12).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let (a, b) := leaves.getD (n-52) (0, 0)
      good g a b

private theorem sound {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d n : Nat) (g : Graph) (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    (hc : check d n g = true) : Apart m := by
  induction d generalizing n g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize branches.getD n (12, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      have ex : ∃ w ∈ m v, w ∉ g v := by
        by_contra! h
        have hs : (m v).toFinset ⊆ (g v).toFinset := by
          intro z hz
          exact List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
        have := Finset.card_le_card hs
        have := List.toFinset_card_le (l := g v)
        have := (deg v hv).2
        omega
      obtain ⟨w, hw, hn⟩ := ex
      obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      apply ih _ _ _ h
      intro u hu z hz
      by_cases he : u = v
      · subst u
        rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
        · exact hw
        · exact sub _ hv _ hz
      · exact sub _ hu _ (by simpa [extend, he] using hz)
    · exact good_sound sub hc

private theorem certified : check 12 0 (fun v => base.getD v []) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28783

open PEqualNP.Outside.L_lib_28783 in
theorem PEqualNP.Outside.L_lib_28783 : (let N : List (List ℕ) := [[5, 6], [2, 7], [8, 9], [4, 10], [0, 11], [1, 2, 6], [1, 2], [2, 3], [3, 4, 9], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  exact sound (m := fun v => M.getD v []) (fun v hv => (h v hv).2)
    12 0 _ (fun v hv => (h v hv).1) certified
