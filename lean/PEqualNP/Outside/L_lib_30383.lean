import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30383

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [6, 7], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 12 ∧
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
  a.testBit 4 && b.testBit 12 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(18, [0, 15, 1, 16, 4, 16, 5, 16, 0, 17, 18, 19, 16, 20, 21, 16, 9, 16, 0]), (10, [22, 0, 0, 23, 22, 23, 22, 23, 22, 24, 0, 2, 23, 25, 26, 23, 22, 23, 23]), (14, [27, 28, 29, 0, 0, 30, 31, 32, 33, 34, 35, 3, 29, 29, 0, 36, 37, 38, 39]), (1, [40, 0, 41, 42, 43, 43, 43, 43, 43, 40, 44, 0, 0, 45, 46, 47, 48, 49, 50]), (14, [51, 52, 53, 0, 0, 54, 55, 56, 57, 58, 59, 60, 53, 53, 0, 61, 62, 63, 64]), (15, [65, 66, 67, 67, 0, 0, 68, 6, 69, 70, 71, 72, 67, 67, 67, 0, 73, 7, 8]), (17, [74, 75, 76, 77, 78, 78, 0, 0, 79, 80, 81, 82, 77, 83, 84, 77, 85, 0, 86]), (5, [87, 88, 89, 90, 91, 0, 0, 92, 93, 94, 95, 96, 90, 97, 98, 90, 99, 0, 100]), (6, [101, 102, 103, 104, 105, 105, 0, 0, 0, 106, 107, 108, 104, 109, 110, 104, 111, 112, 104]), (14, [27, 113, 29, 0, 0, 54, 114, 56, 115, 34, 35, 116, 29, 29, 0, 61, 10, 63, 64]), (4, [117, 118, 119, 120, 0, 0, 121, 122, 123, 124, 125, 126, 11, 127, 128, 129, 0, 130, 131]), (17, [132, 133, 77, 134, 135, 135, 0, 0, 136, 137, 138, 139, 77, 140, 77, 141, 12, 0, 14]), (15, [142, 143, 144, 145, 0, 0, 85, 146, 147, 148, 149, 150, 145, 151, 152, 0, 73, 13, 153]), (5, [154, 155, 156, 157, 158, 0, 0, 159, 160, 161, 162, 163, 90, 164, 165, 166, 99, 0, 167]), (7, [168, 169, 170, 171, 172, 172, 170, 0, 0, 173, 174, 175, 170, 176, 170, 177, 170, 172, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(74581, 432298), (76631, 430248), (75093, 432810), (74581, 433322), (74581, 432296), (84823, 438440), (76631, 446632), (66897, 454828), (76118, 431785), (67409, 454828), (75601, 446636), (83793, 438444), (2554, 30213), (4089, 28678), (3067, 28676), (68443, 422052), (396985, 28998), (2939, 290948), (265977, 28934), (3579, 29188), (3067, 29700), (68443, 454820), (396985, 94534), (2939, 422020), (3067, 290820), (1011, 30724), (74070, 433833), (1019, 30724), (498, 30724), (2035, 30724), (9203, 22532), (82771, 438444)]
private def lf_1 : List (Nat × Nat) := [(33779, 30724), (66547, 30724), (132083, 30724), (263155, 30724), (262384, 32263), (262384, 30726), (262384, 28676), (67930, 423589), (393392, 32583), (2426, 292485), (262384, 32519), (262384, 32262), (262384, 31750), (262384, 30724), (67930, 456357), (393392, 98119), (2426, 423557), (2554, 292357), (262384, 65039), (262384, 63502), (262384, 61452), (402101, 39242), (262384, 65295), (262384, 65038), (262384, 64526), (262384, 63500), (402101, 104778), (141879, 299208), (141366, 299208), (139316, 303051), (327888, 192556), (131120, 327631)]
private def lf_2 : List (Nat × Nat) := [(142135, 299208), (141878, 299208), (142390, 299208), (141364, 301003), (139312, 319439), (147504, 311247), (196656, 327631), (401973, 39306), (10807, 430280), (10294, 430280), (8244, 434123), (327888, 61484), (48, 458703), (271029, 170314), (11063, 430280), (10806, 430280), (11318, 430280), (10292, 432075), (8240, 450511), (16432, 442319), (65584, 458703), (270901, 170442), (8821, 301322), (140213, 301130), (8308, 302859), (142263, 299080), (112, 327439), (8820, 302347), (9332, 301835), (10356, 300811), (8304, 319247), (16496, 311055)]
private def lf_3 : List (Nat × Nat) := [(65648, 327439), (131184, 327439), (327920, 30726), (458928, 32583), (327920, 32519), (327920, 30724), (2587, 487652), (2074, 489445), (8212, 499691), (24, 491495), (2907, 487588), (270997, 170346), (2843, 487652), (2586, 488933), (3098, 488421), (2072, 489447), (8208, 516079), (16400, 507887), (32784, 491495), (402069, 39274), (270869, 170474), (133691, 356548), (133178, 358341), (131128, 360391), (131120, 360391), (133947, 356548), (133690, 357829), (134202, 357317), (133176, 358343), (139312, 352199), (163888, 360391), (327920, 65039)]
private def lf_4 : List (Nat × Nat) := [(9205, 38922), (327920, 61452), (11255, 36872), (196656, 327567), (327920, 65295), (9717, 39434), (9205, 39946), (9205, 38920), (19447, 45064), (11255, 53256), (196656, 327439), (2619, 356548), (2106, 358341), (8244, 499659), (56, 360391), (48, 524239), (327856, 196431), (2875, 356548), (2618, 357829), (3130, 357317), (2104, 358343), (8240, 516047), (16432, 507855), (32816, 360391), (327728, 196559), (395578, 95941), (133306, 96069), (395835, 94404), (131256, 98119), (131248, 98119), (133818, 95557), (134330, 95045)]
private def lf_5 : List (Nat × Nat) := [(133304, 96071), (139440, 89927), (164016, 98119)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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
private theorem cert_0 : check 4 1 (extend g_0 18 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 18 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 5 (extend g_0 18 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_0 18 16) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 74581) (b := 432298) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_2
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 75093) (b := 432810) sub' (by decide)
  · exact good_sound (a := 74581) (b := 433322) sub' (by decide)
  · exact good_sound (a := 74581) (b := 432296) sub' (by decide)
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact good_sound (a := 84823) (b := 438440) sub' (by decide)
  · exact good_sound (a := 76631) (b := 446632) sub' (by decide)
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 76631) (b := 430248) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30383

theorem PEqualNP.Outside.L_lib_30383 : let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [6, 7], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30383.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
