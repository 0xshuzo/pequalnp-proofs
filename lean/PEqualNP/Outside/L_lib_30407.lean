import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30407

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [4, 12], [3, 4], [1, 4], [6, 7], [0, 8], [7, 8], [8, 13], [0, 14], [2, 10], [3, 11], [2, 3], [4, 6], [5, 8], [0, 15], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 28, 0, 29, 1, 2, 28, 12, 28, 30, 31, 32, 28, 18, 28, 0]), (2, [33, 34, 0, 0, 0, 33, 34, 35, 34, 33, 33, 33, 34, 36, 34, 34]), (13, [37, 38, 39, 40, 38, 0, 38, 38, 0, 41, 42, 43, 44, 0, 3, 8]), (3, [45, 0, 4, 0, 0, 45, 46, 47, 48, 45, 45, 45, 49, 50, 6, 7]), (8, [0, 51, 5, 52, 51, 53, 51, 54, 0, 55, 56, 57, 58, 59, 0, 60]), (11, [61, 62, 0, 0, 62, 61, 62, 62, 63, 61, 61, 0, 64, 65, 66, 67]), (8, [0, 68, 69, 52, 68, 53, 68, 70, 0, 55, 56, 71, 72, 73, 0, 74]), (8, [0, 75, 76, 77, 75, 53, 75, 78, 0, 79, 80, 81, 82, 83, 0, 60]), (3, [45, 0, 9, 0, 0, 45, 84, 47, 85, 45, 45, 45, 86, 50, 85, 11]), (14, [0, 87, 10, 88, 87, 89, 87, 87, 87, 90, 91, 92, 93, 94, 0, 0]), (11, [95, 96, 0, 0, 96, 95, 96, 96, 97, 95, 95, 0, 98, 99, 97, 100]), (14, [0, 101, 102, 88, 101, 89, 101, 101, 101, 90, 91, 103, 104, 105, 0, 0]), (2, [33, 34, 0, 0, 0, 33, 34, 13, 34, 33, 33, 33, 34, 36, 34, 34]), (4, [106, 107, 108, 109, 0, 110, 0, 0, 14, 111, 112, 113, 114, 115, 16, 17]), (13, [116, 117, 118, 119, 15, 0, 117, 117, 0, 120, 121, 122, 117, 0, 123, 124]), (3, [125, 0, 125, 0, 0, 125, 126, 47, 125, 125, 125, 125, 127, 128, 125, 125]), (8, [0, 129, 130, 131, 129, 132, 129, 133, 0, 134, 135, 136, 137, 138, 0, 139]), (14, [0, 140, 141, 142, 140, 143, 140, 144, 140, 145, 146, 147, 148, 149, 0, 0]), (2, [150, 34, 0, 0, 0, 150, 34, 19, 34, 150, 150, 150, 34, 25, 34, 34]), (7, [151, 152, 153, 154, 152, 155, 156, 0, 0, 157, 158, 159, 160, 0, 20, 23]), (3, [45, 0, 161, 0, 0, 45, 162, 47, 163, 45, 45, 45, 164, 50, 21, 22]), (8, [0, 165, 166, 167, 165, 168, 165, 169, 0, 170, 171, 172, 173, 73, 0, 74]), (8, [0, 165, 174, 175, 165, 168, 165, 176, 0, 177, 178, 179, 180, 83, 0, 181]), (3, [45, 0, 161, 0, 0, 45, 182, 47, 183, 45, 45, 45, 184, 50, 183, 24]), (14, [0, 185, 186, 187, 185, 188, 185, 185, 185, 189, 190, 191, 192, 105, 0, 0]), (7, [151, 193, 153, 194, 193, 195, 196, 0, 0, 157, 197, 159, 198, 0, 26, 27]), (8, [0, 199, 200, 201, 199, 168, 199, 202, 0, 203, 204, 205, 206, 207, 0, 181]), (14, [0, 208, 209, 210, 208, 188, 208, 208, 208, 211, 212, 213, 214, 215, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(53570, 11965), (53578, 11957), (55114, 8373), (54602, 8885), (55626, 8885), (49618, 3621), (53574, 11961), (49490, 11941), (49618, 11813), (8407, 49440), (8402, 49440), (8406, 49440), (8410, 49440), (8918, 49440), (9434, 49440), (10454, 49440), (12498, 49440), (49622, 3625), (57494, 3945), (49494, 11945), (57558, 3881), (57494, 8041), (49622, 11817), (338, 3629), (4426, 61109), (24791, 288), (466, 3629), (5962, 57525), (5450, 58037), (6474, 58037), (4562, 3629), (8658, 3629)]
private def lf_1 : List (Nat × Nat) := [(24791, 33056), (470, 3617), (28371, 300), (57558, 3873), (32467, 300), (470, 60961), (470, 52769), (470, 36385), (338, 52781), (470, 52777), (466, 52781), (2518, 50729), (4562, 52781), (8658, 52781), (33238, 20009), (338, 36397), (470, 36393), (24791, 33064), (466, 36397), (24791, 36648), (24791, 36136), (2518, 34345), (4562, 36397), (8658, 36397), (41110, 20329), (41174, 20265), (41110, 24425), (16850, 3629), (20810, 44725), (41174, 16672), (22346, 41141), (21834, 41653)]
private def lf_2 : List (Nat × Nat) := [(22858, 41653), (20946, 3629), (25042, 3629), (16854, 3617), (44755, 16684), (41174, 20257), (48851, 16684), (16854, 44577), (16854, 36385), (16850, 36397), (16854, 36393), (18902, 34345), (20946, 36397), (25042, 36397), (23, 57760), (18, 61349), (22, 57760), (26, 61349), (53698, 3645), (534, 57760), (1050, 58277), (2070, 57760), (4114, 61349), (53698, 11837), (14027, 49460), (12482, 53053), (12486, 53049), (12490, 53045), (14026, 49461), (13514, 49973), (14534, 51001), (61634, 3901)]
private def lf_3 : List (Nat × Nat) := [(45250, 20285), (8402, 53037), (8338, 53101), (8338, 57197), (49618, 11821), (338, 11941), (17947, 8612), (346, 11941), (16407, 288), (16407, 8608), (1882, 8357), (1370, 8869), (2394, 8869), (4434, 11941), (16407, 8480), (16407, 41376), (16722, 11941), (34331, 24996), (16730, 11941), (32790, 16672), (32790, 24992), (18266, 8357), (17754, 8869), (18778, 8869), (20818, 11941), (32790, 24864), (57810, 3621), (215, 57632), (146, 57632), (214, 57632), (218, 57632), (57682, 3749)]
private def lf_4 : List (Nat × Nat) := [(210, 57632), (726, 57632), (1242, 57632), (2262, 57632), (4306, 57632), (57810, 3629), (49302, 3945), (49366, 3881), (49302, 8041), (338, 61101), (470, 60969), (346, 61093), (16599, 288), (466, 60973), (1882, 57509), (1370, 58021), (2518, 58921), (4562, 60973), (470, 44585), (16599, 41256), (466, 44589), (16599, 44840), (16599, 44328), (2518, 42537), (4562, 44589), (16599, 41248), (32918, 20329), (32982, 20265), (32918, 24425), (16850, 44589), (16854, 44585), (16730, 44709)]
private def lf_5 : List (Nat × Nat) := [(32982, 16672), (18266, 41125), (17754, 41637), (18902, 42537), (20946, 44589), (146, 61221), (218, 61221), (61762, 3773), (210, 61221), (1242, 58149), (4306, 61221), (338, 11813), (18139, 8484), (474, 11813), (466, 11813), (2010, 8229), (1498, 8741), (2522, 8741), (4562, 11813), (16599, 8480), (16850, 11813), (34523, 24868), (16858, 11813), (18394, 8229), (17882, 8741), (18906, 8741), (20946, 11813), (32982, 24864)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 28 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 28
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 12 (extend g_0 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 18 (extend g_0 15 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 53570) (b := 11965) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 53578) (b := 11957) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 5 2 _ sub' cert_1
  · exact good_sound (a := 53570) (b := 11965) sub' (by decide)
  · exact sound deg 5 12 _ sub' cert_2
  · exact good_sound (a := 53570) (b := 11965) sub' (by decide)
  · exact good_sound (a := 55114) (b := 8373) sub' (by decide)
  · exact good_sound (a := 54602) (b := 8885) sub' (by decide)
  · exact good_sound (a := 55626) (b := 8885) sub' (by decide)
  · exact good_sound (a := 53570) (b := 11965) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_3
  · exact good_sound (a := 53570) (b := 11965) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30407

theorem PEqualNP.Outside.L_lib_30407 : let N : List (List ℕ) := [[2, 9], [4, 12], [3, 4], [1, 4], [6, 7], [0, 8], [7, 8], [8, 13], [0, 14], [2, 10], [3, 11], [2, 3], [4, 6], [5, 8], [0, 15], [0, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30407.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
