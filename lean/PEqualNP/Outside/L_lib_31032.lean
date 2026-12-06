import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31032

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 16], [5, 17], [6, 18], [0, 21], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [4, 13], [3, 14], [4, 15, 22], [3, 4], [4, 5], [5, 6], [6, 19], [0, 20], [0, 6], [0, 1], [3, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 19 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [7, 1, 8, 2, 9, 0, 0, 10, 11, 3, 4, 12, 13, 14, 9, 15, 5, 0, 16, 17, 17, 6, 18]), (21, [0, 0, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 21, 31, 32, 21, 33, 23, 23, 0, 34]), (10, [35, 35, 0, 0, 36, 37, 35, 35, 35, 35, 0, 38, 39, 40, 36, 41, 42, 36, 43, 35, 35, 35, 44]), (1, [45, 0, 0, 46, 47, 48, 47, 45, 45, 0, 49, 50, 51, 52, 47, 53, 54, 47, 55, 45, 56, 47, 57]), (9, [58, 59, 0, 60, 59, 61, 59, 58, 58, 0, 0, 62, 63, 64, 59, 65, 66, 59, 67, 58, 68, 59, 69]), (3, [70, 70, 70, 0, 0, 71, 70, 70, 70, 70, 70, 70, 70, 70, 72, 73, 0, 74, 75, 70, 70, 70, 76]), (6, [0, 77, 78, 79, 80, 81, 0, 82, 83, 84, 85, 86, 87, 88, 80, 89, 90, 80, 91, 92, 93, 0, 94])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(154005, 3999338), (153620, 3999723), (147472, 4014063), (154004, 3999339), (153876, 3999467), (153616, 3999727), (151568, 4001775), (155664, 4001775), (180240, 4014063), (2213482, 1972629), (2213482, 1710485), (4341776, 4014063), (2250836, 1902507), (153622, 3997800), (2244688, 1916847), (147486, 3932256), (147486, 3670080), (2251220, 1902123), (2251092, 1902251), (153622, 3999336), (153622, 3998824), (2250832, 1902511), (2248784, 1904559), (153622, 4005992), (153622, 4030568), (147486, 3997792), (147486, 3932224), (153622, 8192104), (147480, 3672003), (2246226, 1915309), (147480, 3934179), (2252370, 1900973)]
private def lf_1 : List (Nat × Nat) := [(2250322, 1903021), (2254418, 1903021), (2278994, 1915309), (147480, 3999715), (147480, 3934147), (6440530, 1915309), (147996, 3670467), (154132, 3998187), (2244690, 1915309), (147996, 3932643), (154132, 3999211), (2250834, 1900973), (2248786, 1903021), (2252882, 1903021), (2277458, 1915309), (147996, 3998179), (147996, 3932611), (3293266, 866733), (6438994, 1915309), (148504, 3670979), (2245202, 1915309), (154644, 3998699), (148504, 3933155), (2251346, 1900973), (2249298, 1903021), (2253394, 1903021), (2277970, 1915309), (148504, 3998691), (148504, 3933123), (3293778, 866733), (6439506, 1915309), (213008, 3686351)]
private def lf_2 : List (Nat × Nat) := [(213008, 3948527), (49160, 4136951), (213008, 3719119), (2278986, 1841589), (213008, 3948495), (213008, 7880655), (2251157, 1902186), (153684, 1902507), (2250775, 1900648), (147536, 1916847), (2244639, 1835104), (154068, 1902123), (153940, 1902251), (2250775, 1902184), (2250775, 1901672), (153680, 1902511), (151632, 1904559), (155728, 1904559), (180304, 1916847), (2244639, 1900640), (2244639, 1835072), (2244639, 1572928), (1196112, 868271), (4341840, 1916847)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31032

theorem PEqualNP.Outside.L_lib_31032 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 16], [5, 17], [6, 18], [0, 21], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [4, 13], [3, 14], [4, 15, 22], [3, 4], [4, 5], [5, 6], [6, 19], [0, 20], [0, 6], [0, 1], [3, 4]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31032.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
