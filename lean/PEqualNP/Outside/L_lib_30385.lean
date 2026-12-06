import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30385

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [6, 7], [8, 9, 18], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 18 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [12, 1, 12, 2, 12, 0, 0, 13, 7, 12, 11, 12, 12, 12, 12, 0, 14, 15, 12]), (10, [0, 0, 16, 17, 18, 19, 20, 21, 22, 22, 0, 23, 24, 25, 26, 27, 28, 29, 22]), (10, [0, 0, 16, 3, 18, 19, 20, 21, 22, 22, 0, 23, 24, 25, 26, 27, 28, 29, 22]), (1, [30, 0, 0, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 4]), (8, [45, 46, 46, 5, 47, 48, 49, 50, 0, 0, 0, 51, 52, 46, 53, 54, 55, 56, 57]), (14, [58, 59, 59, 0, 0, 60, 61, 62, 63, 64, 65, 66, 67, 68, 0, 6, 69, 70, 63]), (4, [71, 72, 72, 73, 0, 0, 74, 75, 73, 76, 77, 78, 79, 72, 80, 0, 81, 82, 73]), (6, [83, 84, 83, 84, 83, 84, 0, 0, 0, 83, 85, 86, 87, 88, 89, 83, 90, 8, 83]), (8, [91, 9, 92, 93, 94, 95, 96, 97, 0, 0, 0, 98, 99, 100, 101, 102, 103, 10, 104]), (10, [0, 0, 105, 106, 107, 108, 109, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 119, 112]), (7, [120, 121, 121, 121, 121, 121, 121, 0, 122, 123, 124, 125, 126, 121, 127, 128, 129, 0, 0]), (8, [130, 131, 132, 133, 47, 134, 96, 135, 0, 0, 0, 136, 137, 138, 53, 54, 139, 140, 104])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(132586, 326165), (1386, 457365), (1386, 522901), (1386, 457237), (199339, 320852), (40982, 460776), (207535, 296272), (40990, 460768), (40990, 395200), (40990, 395136), (40990, 263936), (201387, 322900), (199339, 324948), (215727, 304464), (207535, 312656), (207551, 296256), (40990, 460736), (40990, 395008), (2051, 493560), (34130, 490157), (132578, 326173), (132546, 326173), (132482, 326173), (1282, 523005), (2563, 493048), (1026, 523261), (2050, 522237), (4098, 520189), (42322, 481965), (50514, 473773), (34114, 490173), (198082, 326173)]
private def lf_1 : List (Nat × Nat) := [(132354, 391933), (43351, 460456), (41302, 460456), (206510, 295248), (40990, 459232), (40990, 393664), (40990, 393600), (43350, 460456), (45398, 460456), (206510, 311632), (206526, 295232), (40990, 459200), (40990, 393472), (40990, 262400), (26631, 493560), (16390, 493560), (157414, 295192), (157382, 295192), (157318, 360824), (32794, 294661), (26118, 492024), (25606, 492024), (26630, 493560), (28678, 493560), (24582, 493560), (222918, 295192), (157190, 360952), (10263, 460776), (8214, 460776), (190182, 262424), (255654, 262488), (140950, 328040)]
private def lf_2 : List (Nat × Nat) := [(9750, 459240), (9238, 459240), (10262, 460776), (12310, 460776), (24598, 460776), (206486, 262504), (140822, 328168), (198058, 326229), (106, 327445), (1130, 326421), (2154, 325397), (4202, 323349), (8298, 319253), (16490, 311061), (65642, 327445), (132842, 325909), (132842, 319764), (173654, 328104), (141038, 295184), (173662, 328096), (206526, 262464), (140926, 262528), (132842, 325908), (132842, 323860), (149230, 303376), (141038, 311568), (141054, 295168), (140926, 328064), (141054, 262400), (133867, 320788), (41238, 460520), (142063, 296208)]
private def lf_3 : List (Nat × Nat) := [(41246, 460512), (207551, 263488), (8574, 394880), (142079, 263424), (8574, 263680), (135915, 322836), (133867, 324884), (150255, 304400), (142063, 312592), (142079, 296192), (8574, 460416), (8574, 394752), (10495, 393472), (8446, 393472), (66986, 457301), (9982, 393472), (9470, 393472), (10494, 393472), (12542, 393472), (24830, 393472), (41214, 393472), (73982, 393472), (198314, 325973), (362, 327189), (198314, 319828), (42006, 459240), (42014, 459232), (42014, 393600), (133610, 325141), (135658, 323093), (214702, 303440), (42014, 459200)]
private def lf_4 : List (Nat × Nat) := [(42014, 393472)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 7 (extend g_0 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 15 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1386) (b := 457365) sub' (by decide)
  · exact sound deg 4 7 _ sub' cert_2
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1386) (b := 522901) sub' (by decide)
  · exact good_sound (a := 1386) (b := 457237) sub' (by decide)
  · exact good_sound (a := 132586) (b := 326165) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30385

theorem PEqualNP.Outside.L_lib_30385 : let N : List (List ℕ) := [[11, 12], [2, 3], [13, 14], [4, 5], [5, 15], [6, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [3, 4, 14], [3, 4], [5, 6], [6, 7], [8, 9, 18], [8, 9]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30385.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
