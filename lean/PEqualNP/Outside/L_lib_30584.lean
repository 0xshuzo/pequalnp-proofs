import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30584

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6, 15], [5, 6], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [16, 1, 17, 2, 18, 3, 19, 4, 19, 0, 0, 20, 21, 22, 23, 24, 19, 0, 25]), (10, [0, 0, 26, 27, 28, 29, 30, 31, 30, 32, 0, 33, 34, 35, 36, 37, 30, 30, 32]), (1, [38, 0, 0, 0, 39, 40, 41, 42, 41, 38, 38, 38, 38, 43, 44, 45, 41, 41, 38]), (3, [46, 46, 46, 0, 0, 0, 47, 48, 47, 46, 46, 46, 46, 46, 49, 50, 47, 47, 46]), (3, [51, 51, 51, 0, 0, 0, 47, 5, 47, 51, 51, 51, 51, 51, 49, 50, 47, 47, 51]), (1, [52, 0, 0, 0, 39, 53, 41, 6, 41, 52, 52, 52, 52, 43, 54, 55, 41, 41, 52]), (10, [0, 0, 56, 57, 28, 58, 30, 7, 30, 59, 0, 60, 61, 62, 63, 64, 30, 30, 59]), (8, [65, 66, 67, 68, 69, 70, 71, 8, 0, 0, 12, 72, 73, 74, 75, 76, 71, 0, 77]), (5, [78, 78, 78, 78, 78, 0, 0, 0, 9, 78, 78, 78, 78, 78, 78, 78, 11, 79, 78]), (7, [80, 81, 82, 83, 84, 10, 85, 0, 0, 0, 86, 87, 88, 89, 90, 91, 92, 93, 94]), (15, [95, 95, 95, 95, 95, 0, 0, 96, 97, 95, 95, 95, 95, 95, 95, 0, 98, 99, 95]), (16, [100, 100, 100, 100, 100, 100, 101, 0, 0, 100, 100, 100, 100, 100, 100, 100, 0, 102, 100]), (5, [103, 103, 103, 103, 103, 0, 0, 0, 13, 103, 104, 103, 103, 103, 103, 103, 15, 105, 103]), (7, [80, 81, 82, 83, 84, 14, 85, 0, 0, 0, 86, 87, 88, 89, 90, 91, 92, 93, 94]), (15, [95, 95, 95, 95, 95, 0, 0, 106, 97, 95, 95, 95, 95, 95, 95, 0, 98, 99, 95]), (16, [107, 107, 107, 107, 107, 107, 101, 0, 0, 107, 108, 107, 107, 107, 107, 107, 0, 109, 107])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(223573, 263850), (221524, 269995), (213328, 278191), (196928, 327359), (223572, 267947), (225620, 265899), (221520, 269999), (213312, 310975), (229696, 294591), (485717, 1706), (222548, 268971), (221526, 263848), (214352, 277167), (213342, 263840), (197952, 326335), (196974, 263808), (131566, 263680), (224596, 266923), (226644, 264875), (222544, 268975), (229726, 280224), (213342, 296608), (131560, 269827), (214354, 277165), (213336, 269987), (197954, 326333), (196968, 269955), (222546, 268973), (229720, 286371), (213336, 302755), (131552, 278031), (197962, 326325)]
private def lf_1 : List (Nat × Nat) := [(196960, 278159), (214346, 309941), (230730, 293557), (131520, 278031), (131520, 269827), (197986, 277133), (214338, 309949), (230722, 293565), (197996, 268931), (197992, 268931), (197984, 277135), (131520, 263680), (200044, 266883), (202092, 264835), (206184, 268931), (214336, 309951), (230720, 293567), (67951, 263808), (65902, 263808), (65900, 269955), (65896, 269955), (82256, 278191), (65888, 278159), (65856, 327359), (67950, 263808), (69998, 263808), (74088, 269955), (82240, 310975), (98624, 294591), (330095, 1664), (448, 327231), (448, 458303)]
private def lf_2 : List (Nat × Nat) := [(26837, 395050), (194, 458557), (24788, 401195), (200, 458551), (16592, 409391), (192, 458559), (1216, 457535), (2242, 456509), (4290, 454461), (24784, 401199), (16576, 442175), (32960, 425791), (65728, 458559), (131264, 327487), (288981, 132906), (224, 327199), (197994, 326293), (224, 458527), (224, 524063), (224, 458271), (448, 392767), (65600, 458687), (448, 523839), (1472, 326207), (131520, 327231), (1472, 457279), (66922, 326293), (1472, 391743), (131520, 392767), (1472, 522815)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 1 (extend g_0 17 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 17 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 17 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 17 7

private def g_s2 : Graph := extend g_s1 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_s2 1 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 214354) (b := 277165) sub' (by decide)
  · exact good_sound (a := 197986) (b := 277133) sub' (by decide)
  · exact good_sound (a := 197954) (b := 326333) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_3
  · exact good_sound (a := 197954) (b := 326333) sub' (by decide)
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)
  · exact good_sound (a := 222546) (b := 268973) sub' (by decide)
  · exact good_sound (a := 214338) (b := 309949) sub' (by decide)
  · exact good_sound (a := 230722) (b := 293565) sub' (by decide)
  · exact good_sound (a := 197954) (b := 326333) sub' (by decide)
  · exact good_sound (a := 197954) (b := 326333) sub' (by decide)
  · exact good_sound (a := 131520) (b := 269827) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 197962) (b := 326325) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 197962) (b := 326325) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)
  · exact good_sound (a := 214346) (b := 309941) sub' (by decide)
  · exact good_sound (a := 230730) (b := 293557) sub' (by decide)
  · exact good_sound (a := 197962) (b := 326325) sub' (by decide)
  · exact good_sound (a := 197962) (b := 326325) sub' (by decide)
  · exact good_sound (a := 131520) (b := 278031) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 223573) (b := 263850) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 221524) (b := 269995) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 213328) (b := 278191) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 196928) (b := 327359) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 196928) (b := 327359) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 223572) (b := 267947) sub' (by decide)
  · exact good_sound (a := 225620) (b := 265899) sub' (by decide)
  · exact good_sound (a := 221520) (b := 269999) sub' (by decide)
  · exact good_sound (a := 213312) (b := 310975) sub' (by decide)
  · exact good_sound (a := 229696) (b := 294591) sub' (by decide)
  · exact good_sound (a := 196928) (b := 327359) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 485717) (b := 1706) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30584

theorem PEqualNP.Outside.L_lib_30584 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6, 15], [5, 6], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30584.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
