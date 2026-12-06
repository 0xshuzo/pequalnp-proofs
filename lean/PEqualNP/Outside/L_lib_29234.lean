import Mathlib

namespace PEqualNP.Outside.L_lib_29234

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 4], [4, 12], [5, 13], [6, 14], [7, 8], [8, 15], [0, 16], [1, 2, 10], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(8, [0, 89, 1, 109, 109, 110, 109, 111, 0, 112, 113, 114, 115, 109, 116, 117, 0]), (11, [90, 90, 0, 0, 91, 92, 93, 94, 2, 90, 103, 0, 104, 105, 106, 107, 108]), (15, [0, 59, 95, 96, 97, 96, 98, 96, 0, 99, 100, 101, 96, 102, 96, 0, 68]), (4, [77, 78, 77, 79, 0, 0, 80, 81, 82, 77, 83, 84, 85, 0, 86, 87, 88]), (1, [5, 0, 0, 69, 69, 70, 69, 71, 69, 72, 73, 0, 74, 69, 75, 76, 69]), (15, [0, 59, 60, 61, 61, 61, 61, 61, 0, 62, 63, 64, 65, 66, 67, 0, 68]), (6, [49, 50, 49, 51, 49, 52, 0, 0, 0, 49, 53, 54, 55, 51, 56, 57, 58]), (13, [37, 38, 37, 39, 39, 0, 0, 40, 41, 42, 43, 44, 45, 0, 46, 47, 48]), (10, [30, 0, 0, 31, 31, 31, 31, 31, 31, 30, 0, 32, 33, 34, 35, 36, 31]), (11, [23, 23, 0, 0, 12, 24, 14, 25, 16, 23, 26, 0, 27, 19, 28, 29, 22]), (11, [11, 11, 0, 0, 12, 13, 14, 15, 16, 11, 17, 0, 18, 19, 20, 21, 22])]]

def leaves : List (List (Nat × Nat)) := [
  [(2563, 66044), (11091, 53420), (51875, 74076), (2883, 49340), (35459, 65916), (2819, 33020), (3587, 66044), (55971, 74076), (11075, 49340), (51843, 65916), (35331, 66044), (68099, 33020), (2563, 33020), (52387, 74588), (35971, 66428), (3587, 33020), (56483, 74588), (52355, 66428), (35843, 66556), (1537, 76122), (519, 67064), (519, 69112), (519, 71160), (519, 75256), (519, 83448), (519, 99832), (8725, 72042), (965, 10266), (967, 8216), (41621, 72042), (33477, 76058), (1477, 10778)],
  [(965, 11290), (967, 10264), (967, 12312), (58005, 72042), (41493, 72042), (965, 75802), (8789, 88490), (773, 10330), (775, 8280), (775, 120), (773, 11354), (775, 10328), (775, 12376), (775, 16504), (41557, 88490), (773, 75866), (9045, 55466), (515, 33020), (515, 33016), (1027, 33532), (515, 34044), (515, 35064), (515, 37112), (515, 41208), (515, 49400), (9045, 121002), (2565, 74074), (2565, 65914), (2565, 66042), (3077, 74586), (2565, 75098), (2565, 78170)],
  [(2565, 90458), (2565, 106842), (533, 72170), (9189, 2074), (9191, 24), (58021, 67930), (33429, 72042), (41701, 67866), (9189, 3098), (9191, 2072), (9191, 4120), (49813, 72042), (33301, 72042), (9189, 67610), (66053, 10586), (2563, 8540), (76371, 20908), (51875, 8540), (68163, 20908), (35459, 8540), (2819, 53420), (9047, 53416), (66055, 49336), (66055, 33016), (9557, 55978), (9045, 56490), (9047, 55464), (66055, 57528), (3587, 8540), (55971, 8540), (76355, 20908), (51843, 8540)],
  [(35331, 8540), (68099, 8540), (66055, 8536), (66055, 376), (74327, 20904), (66565, 11098), (66053, 11610), (66055, 10584), (66055, 12632), (66055, 16760), (74327, 53672)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 15 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 10 (extend g_s2 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 9 (extend g_s2 16 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_s2 16 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 10 _ sub' cert_0
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact good_sound (a := 519) (b := 66040) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_1
  · exact sound deg 2 8 _ sub' cert_2
  · exact good_sound (a := 519) (b := 68088) sub' (by decide)
  · exact good_sound (a := 519) (b := 70136) sub' (by decide)
  · exact good_sound (a := 519) (b := 74232) sub' (by decide)
  · exact good_sound (a := 519) (b := 82424) sub' (by decide)
  · exact good_sound (a := 519) (b := 98808) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9045) (b := 55466) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 519) (b := 33016) sub' (by decide)
  · exact good_sound (a := 519) (b := 33016) sub' (by decide)
  · exact good_sound (a := 519) (b := 33016) sub' (by decide)
  · exact good_sound (a := 519) (b := 33016) sub' (by decide)
  · exact good_sound (a := 519) (b := 33016) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 55978) sub' (by decide)
  · exact good_sound (a := 9045) (b := 56490) sub' (by decide)
  · exact good_sound (a := 519) (b := 35064) sub' (by decide)
  · exact good_sound (a := 519) (b := 37112) sub' (by decide)
  · exact good_sound (a := 519) (b := 41208) sub' (by decide)
  · exact good_sound (a := 519) (b := 49400) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9045) (b := 121002) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 7 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 6 (extend g_0 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 4 (extend g_0 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 3 (extend g_0 2 13) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 2 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 0 (extend g_s3 6 16) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8789) (b := 88490) sub' (by decide)
  · exact good_sound (a := 66053) (b := 10330) sub' (by decide)
  · exact good_sound (a := 8789) (b := 88490) sub' (by decide)
  · exact good_sound (a := 66055) (b := 8280) sub' (by decide)
  · exact good_sound (a := 8789) (b := 88490) sub' (by decide)
  · exact good_sound (a := 66055) (b := 120) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8789) (b := 88490) sub' (by decide)
  · exact good_sound (a := 66053) (b := 11354) sub' (by decide)
  · exact good_sound (a := 66055) (b := 10328) sub' (by decide)
  · exact good_sound (a := 66055) (b := 12376) sub' (by decide)
  · exact good_sound (a := 66055) (b := 8280) sub' (by decide)
  · exact good_sound (a := 66055) (b := 16504) sub' (by decide)
  · exact good_sound (a := 41557) (b := 88490) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_7

private theorem node_0 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 517) (b := 68090) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49829) (b := 76122) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_3
  · exact good_sound (a := 33413) (b := 76122) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_4
  · exact good_sound (a := 517) (b := 68090) sub' (by decide)
  · exact good_sound (a := 1541) (b := 76122) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_5
  · exact good_sound (a := 53925) (b := 76122) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_6
  · exact good_sound (a := 49797) (b := 76122) sub' (by decide)
  · exact good_sound (a := 33285) (b := 76122) sub' (by decide)
  · exact node_3 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29234

theorem PEqualNP.Outside.L_lib_29234 :
  let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 12], [5, 13], [6, 14], [7, 8], [8, 15], [0, 16], [1, 2, 10], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 17 →
    (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29234.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
