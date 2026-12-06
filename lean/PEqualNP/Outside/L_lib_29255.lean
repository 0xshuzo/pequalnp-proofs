import Mathlib

namespace PEqualNP.Outside.L_lib_29255

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [13, 14], [4, 15], [16, 17], [6, 18], [7, 19], [0, 8], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 19 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(7, [0, 178, 1, 178, 178, 178, 178, 0, 0, 191, 192, 178, 193, 194, 195, 196, 178, 197, 198, 199]), (10, [43, 0, 0, 179, 180, 181, 182, 183, 43, 43, 0, 184, 185, 186, 52, 187, 188, 189, 190, 43]), (17, [110, 111, 112, 111, 172, 0, 0, 173, 172, 174, 115, 116, 117, 175, 176, 119, 177, 0, 172, 172]), (15, [148, 149, 150, 151, 0, 0, 152, 153, 154, 155, 156, 157, 158, 159, 160, 0, 161, 162, 4, 154]), (5, [163, 164, 164, 164, 164, 0, 0, 165, 166, 167, 168, 164, 169, 164, 170, 166, 164, 171, 0, 166]), (17, [69, 70, 70, 70, 70, 0, 0, 134, 135, 136, 137, 70, 138, 70, 75, 139, 70, 0, 77, 6]), (6, [140, 79, 80, 79, 80, 79, 0, 0, 141, 142, 143, 79, 144, 145, 146, 147, 88, 89, 90, 0]), (14, [121, 122, 122, 0, 0, 123, 124, 125, 126, 127, 128, 122, 129, 122, 0, 130, 131, 132, 133, 126]), (17, [110, 111, 112, 111, 112, 0, 0, 113, 112, 114, 115, 116, 117, 118, 112, 119, 120, 0, 112, 112]), (14, [91, 92, 93, 0, 0, 93, 10, 102, 93, 103, 104, 105, 106, 107, 0, 93, 108, 109, 93, 93]), (17, [94, 30, 95, 30, 96, 0, 0, 97, 96, 34, 35, 30, 73, 98, 99, 96, 100, 0, 101, 96]), (17, [69, 30, 70, 30, 30, 0, 0, 71, 72, 34, 35, 30, 73, 74, 75, 76, 30, 0, 77, 12]), (6, [78, 79, 80, 79, 80, 79, 0, 0, 81, 82, 83, 79, 84, 85, 86, 87, 88, 89, 90, 0]), (6, [57, 58, 59, 58, 58, 58, 0, 0, 60, 61, 62, 58, 63, 64, 65, 66, 58, 67, 68, 0]), (10, [43, 0, 0, 44, 45, 46, 47, 48, 43, 43, 0, 49, 50, 51, 52, 53, 54, 55, 56, 43]), (17, [29, 30, 31, 32, 32, 0, 0, 33, 32, 34, 35, 36, 37, 38, 39, 40, 41, 0, 42, 32]), (7, [0, 17, 18, 17, 19, 17, 20, 0, 0, 21, 22, 17, 23, 24, 25, 17, 26, 27, 17, 28])]]

def leaves : List (List (Nat × Nat)) := [
  [(297130, 673109), (297515, 671956), (305711, 655568), (338495, 524480), (297642, 673109), (297515, 672980), (297515, 676052), (305322, 673109), (305711, 671952), (362666, 673109), (338495, 655552), (338495, 524416), (207383, 557416), (198682, 542021), (206870, 557416), (26822, 655640), (206998, 557416), (199194, 542021), (199706, 541509), (28870, 657688), (26822, 659736), (18630, 663832), (223254, 557416), (26822, 688408), (26822, 721176), (469014, 557416), (76030, 526081), (26886, 657113), (305198, 657233), (26886, 526049), (337982, 526145), (337982, 525953)],
  [(28934, 659161), (76030, 530177), (313390, 665425), (76030, 542465), (26886, 689873), (403518, 591681), (337982, 657217), (26886, 788097), (68219, 540804), (67706, 541317), (75862, 819624), (67962, 541317), (68218, 541957), (68730, 541445), (71802, 541957), (75898, 540804), (92246, 819624), (100474, 541957), (198778, 541957), (329850, 541957), (207391, 524640), (206878, 524640), (207006, 524640), (198938, 541381), (202778, 542021), (206874, 542021), (223262, 524640), (231450, 542021), (469022, 524640), (35435, 671892), (34922, 672405), (75870, 786848)],
  [(35178, 672405), (35434, 673045), (35946, 672533), (39018, 673045), (43114, 671892), (51306, 664853), (34922, 672533), (100458, 673045), (206942, 786848), (297066, 673045), (27143, 688464), (26630, 688464), (68315, 835876), (207391, 557408), (206878, 557408), (26822, 688400), (207006, 557408), (18630, 696592), (223262, 557408), (26822, 753936), (469022, 557408), (26758, 688464), (68827, 836388), (68315, 836900), (70363, 837924), (68315, 839972), (68315, 844068), (133851, 901412), (68315, 966948), (207391, 786752), (206878, 786752), (35563, 934164)],
  [(207006, 786752), (36075, 934676), (35563, 935188), (37611, 936212), (35563, 938260), (35563, 925972), (239646, 786752), (35563, 999700), (27143, 917816), (26630, 917816), (289447, 655704), (27335, 917816), (27271, 917816), (329786, 541957), (27142, 917816), (27654, 917816), (30726, 917816), (322215, 655704), (92871, 917816), (158407, 852280), (289415, 655704), (207519, 524640), (198938, 541925), (207390, 524640), (207902, 524640), (210974, 524640), (239646, 524640), (76383, 786848), (35178, 672917), (76382, 786848), (76894, 786848), (79966, 786848)],
  [(43114, 673045), (92254, 786848), (108638, 786848), (329786, 574725), (34826, 673109), (68347, 573700), (76535, 557320), (337982, 557376), (337982, 557440), (76543, 557312), (35338, 673109), (68347, 574724), (70395, 575748), (76543, 561408), (68347, 581888), (76543, 573696), (403518, 622912), (337982, 688448), (76351, 819584), (75838, 819584), (76479, 819520), (76511, 557344), (76350, 819520), (68315, 574756), (76511, 561440), (76511, 573728), (76511, 688416), (43759, 917776), (207519, 786752), (207390, 786752), (51951, 925968), (43759, 934160)],
  [(43759, 983312), (67834, 541445), (75990, 821033), (43246, 657169), (75998, 788257), (338110, 526145), (76158, 525953), (78038, 823081), (75990, 825129), (51438, 665361), (75998, 821025), (43246, 722689), (76030, 657153), (76030, 788225), (68346, 541957), (68858, 541445), (76118, 823464), (76026, 541957), (76118, 835752), (76126, 819360), (76126, 917664), (76158, 786560), (76158, 524416)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 2 16 (extend g_0 18 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 18 2

private def g_s2 : Graph := extend g_s1 7 2

private def g_s3 : Graph := extend g_s2 8 3

private def g_s4 : Graph := extend g_s3 12 19

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 15 (extend g_s4 14 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_s4 14 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 13 (extend g_s4 14 19) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27143) (b := 655704) sub' (by decide)
  · exact good_sound (a := 26630) (b := 655704) sub' (by decide)
  · exact good_sound (a := 26630) (b := 655704) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 288806) (b := 655704) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_1
  · exact good_sound (a := 26758) (b := 655704) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_2
  · exact good_sound (a := 27142) (b := 655704) sub' (by decide)
  · exact good_sound (a := 27654) (b := 655704) sub' (by decide)
  · exact good_sound (a := 26630) (b := 655704) sub' (by decide)
  · exact good_sound (a := 30726) (b := 655704) sub' (by decide)
  · exact good_sound (a := 26630) (b := 655704) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 321574) (b := 655704) sub' (by decide)
  · exact good_sound (a := 354342) (b := 655704) sub' (by decide)
  · exact good_sound (a := 419878) (b := 590168) sub' (by decide)
  · exact good_sound (a := 288774) (b := 655704) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_3

private theorem node_3 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6659) (b := 835884) sub' (by decide)
  · exact good_sound (a := 6146) (b := 836397) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 72403) (b := 835884) sub' (by decide)
  · exact good_sound (a := 268963) (b := 655704) sub' (by decide)
  · exact good_sound (a := 6851) (b := 835884) sub' (by decide)
  · exact good_sound (a := 6787) (b := 835884) sub' (by decide)
  · exact good_sound (a := 6402) (b := 672469) sub' (by decide)
  · exact good_sound (a := 6658) (b := 836909) sub' (by decide)
  · exact good_sound (a := 7170) (b := 836397) sub' (by decide)
  · exact good_sound (a := 6146) (b := 836397) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 80595) (b := 835884) sub' (by decide)
  · exact good_sound (a := 88787) (b := 827692) sub' (by decide)
  · exact good_sound (a := 301731) (b := 655704) sub' (by decide)
  · exact good_sound (a := 72387) (b := 835884) sub' (by decide)
  · exact good_sound (a := 137923) (b := 835884) sub' (by decide)
  · exact good_sound (a := 268931) (b := 655704) sub' (by decide)
  · exact node_4 deg sub'

private def g_s5 : Graph := extend g_s2 8 5

private def g_s6 : Graph := extend g_s5 14 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 11 (extend g_s6 15 19) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35339) (b := 934196) sub' (by decide)
  · exact good_sound (a := 34826) (b := 934709) sub' (by decide)
  · exact good_sound (a := 43022) (b := 524640) sub' (by decide)
  · exact good_sound (a := 34826) (b := 934709) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35531) (b := 934196) sub' (by decide)
  · exact good_sound (a := 35467) (b := 934196) sub' (by decide)
  · exact good_sound (a := 35082) (b := 541381) sub' (by decide)
  · exact good_sound (a := 35338) (b := 935221) sub' (by decide)
  · exact good_sound (a := 35850) (b := 934709) sub' (by decide)
  · exact good_sound (a := 34826) (b := 934709) sub' (by decide)
  · exact good_sound (a := 38922) (b := 934709) sub' (by decide)
  · exact good_sound (a := 43018) (b := 934709) sub' (by decide)
  · exact good_sound (a := 51210) (b := 926517) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101067) (b := 934196) sub' (by decide)
  · exact good_sound (a := 166603) (b := 868660) sub' (by decide)
  · exact good_sound (a := 305166) (b := 524640) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_4

private theorem node_5 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27143) (b := 524640) sub' (by decide)
  · exact good_sound (a := 26630) (b := 524640) sub' (by decide)
  · exact good_sound (a := 68315) (b := 803108) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 68315) (b := 803108) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 26758) (b := 524640) sub' (by decide)
  · exact good_sound (a := 68315) (b := 803108) sub' (by decide)
  · exact good_sound (a := 68827) (b := 803620) sub' (by decide)
  · exact good_sound (a := 68315) (b := 804132) sub' (by decide)
  · exact good_sound (a := 70363) (b := 805156) sub' (by decide)
  · exact good_sound (a := 68315) (b := 807204) sub' (by decide)
  · exact good_sound (a := 68315) (b := 811300) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 68315) (b := 835876) sub' (by decide)
  · exact good_sound (a := 133851) (b := 868644) sub' (by decide)
  · exact good_sound (a := 68315) (b := 934180) sub' (by decide)
  · exact good_sound (a := 68315) (b := 803108) sub' (by decide)
  · exact good_sound (a := 68315) (b := 803108) sub' (by decide)

private def g_s7 : Graph := extend g_s2 8 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 9 (extend g_s7 3 19) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10767) (b := 623088) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 272430) (b := 688464) sub' (by decide)
  · exact good_sound (a := 2763) (b := 966964) sub' (by decide)
  · exact good_sound (a := 2699) (b := 966964) sub' (by decide)
  · exact good_sound (a := 2314) (b := 672469) sub' (by decide)
  · exact good_sound (a := 2570) (b := 935221) sub' (by decide)
  · exact good_sound (a := 3082) (b := 934709) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 6154) (b := 934709) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 18442) (b := 926517) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 68299) (b := 966964) sub' (by decide)
  · exact good_sound (a := 133835) (b := 901428) sub' (by decide)
  · exact good_sound (a := 272398) (b := 688464) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 8 (extend g_s2 8 18) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297643) (b := 672084) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 305198) (b := 655696) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 337982) (b := 524608) sub' (by decide)
  · exact good_sound (a := 337982) (b := 524672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 298155) (b := 672596) sub' (by decide)
  · exact good_sound (a := 297643) (b := 673108) sub' (by decide)
  · exact good_sound (a := 299691) (b := 674132) sub' (by decide)
  · exact good_sound (a := 297643) (b := 676180) sub' (by decide)
  · exact good_sound (a := 313390) (b := 663888) sub' (by decide)
  · exact good_sound (a := 305198) (b := 672080) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 403518) (b := 590144) sub' (by decide)
  · exact good_sound (a := 337982) (b := 655680) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_6
  · exact good_sound (a := 76030) (b := 524544) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 297130) (b := 672597) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 297130) (b := 672597) sub' (by decide)
  · exact good_sound (a := 305198) (b := 655568) sub' (by decide)
  · exact good_sound (a := 297130) (b := 672597) sub' (by decide)
  · exact good_sound (a := 337982) (b := 524480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 297642) (b := 673109) sub' (by decide)
  · exact good_sound (a := 298154) (b := 672597) sub' (by decide)
  · exact good_sound (a := 297130) (b := 672597) sub' (by decide)
  · exact good_sound (a := 301226) (b := 673109) sub' (by decide)
  · exact good_sound (a := 305322) (b := 673109) sub' (by decide)
  · exact good_sound (a := 305198) (b := 671952) sub' (by decide)
  · exact good_sound (a := 297130) (b := 673109) sub' (by decide)
  · exact good_sound (a := 362666) (b := 673109) sub' (by decide)
  · exact good_sound (a := 337982) (b := 655552) sub' (by decide)
  · exact good_sound (a := 297130) (b := 673109) sub' (by decide)
  · exact good_sound (a := 337982) (b := 524416) sub' (by decide)

private def g_s8 : Graph := extend g_0 18 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 7 (extend g_s8 8 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 8 5

private def g_s10 : Graph := extend g_s9 15 19

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 5 (extend g_s10 14 5) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27143) (b := 917808) sub' (by decide)
  · exact good_sound (a := 26630) (b := 917808) sub' (by decide)
  · exact good_sound (a := 26630) (b := 917808) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 5 _ sub' cert_8
  · exact good_sound (a := 27335) (b := 917808) sub' (by decide)
  · exact good_sound (a := 27271) (b := 917808) sub' (by decide)
  · exact good_sound (a := 329786) (b := 541957) sub' (by decide)
  · exact good_sound (a := 27142) (b := 917808) sub' (by decide)
  · exact good_sound (a := 27654) (b := 917808) sub' (by decide)
  · exact good_sound (a := 26630) (b := 917808) sub' (by decide)
  · exact good_sound (a := 30726) (b := 917808) sub' (by decide)
  · exact good_sound (a := 26630) (b := 917808) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 329786) (b := 574725) sub' (by decide)
  · exact good_sound (a := 92871) (b := 917808) sub' (by decide)
  · exact good_sound (a := 158407) (b := 852272) sub' (by decide)
  · exact good_sound (a := 289415) (b := 524640) sub' (by decide)
  · exact good_sound (a := 329786) (b := 541957) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43535) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43022) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43022) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43022) (b := 917808) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 43727) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43663) (b := 917808) sub' (by decide)
  · exact good_sound (a := 35082) (b := 672981) sub' (by decide)
  · exact good_sound (a := 43534) (b := 917808) sub' (by decide)
  · exact good_sound (a := 44046) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43022) (b := 917808) sub' (by decide)
  · exact good_sound (a := 47118) (b := 917808) sub' (by decide)
  · exact good_sound (a := 43022) (b := 917808) sub' (by decide)
  · exact good_sound (a := 59406) (b := 917808) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 109263) (b := 917808) sub' (by decide)
  · exact good_sound (a := 174799) (b := 852272) sub' (by decide)
  · exact good_sound (a := 305807) (b := 524640) sub' (by decide)
  · exact node_10 deg sub'

private def g_s11 : Graph := extend g_s8 8 15

private def g_s12 : Graph := extend g_s11 3 19

private def g_s13 : Graph := extend g_s12 12 19

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 3 (extend g_s13 14 15) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27143) (b := 950576) sub' (by decide)
  · exact good_sound (a := 26630) (b := 950576) sub' (by decide)
  · exact good_sound (a := 26630) (b := 950576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 289447) (b := 688464) sub' (by decide)
  · exact good_sound (a := 27335) (b := 950576) sub' (by decide)
  · exact good_sound (a := 27271) (b := 950576) sub' (by decide)
  · exact good_sound (a := 329786) (b := 541957) sub' (by decide)
  · exact good_sound (a := 27142) (b := 950576) sub' (by decide)
  · exact good_sound (a := 27654) (b := 950576) sub' (by decide)
  · exact good_sound (a := 26630) (b := 950576) sub' (by decide)
  · exact good_sound (a := 30726) (b := 950576) sub' (by decide)
  · exact good_sound (a := 26630) (b := 950576) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 3 _ sub' cert_9
  · exact good_sound (a := 92871) (b := 950576) sub' (by decide)
  · exact good_sound (a := 158407) (b := 885040) sub' (by decide)
  · exact good_sound (a := 289415) (b := 688464) sub' (by decide)
  · exact good_sound (a := 329786) (b := 541957) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6659) (b := 950576) sub' (by decide)
  · exact good_sound (a := 6146) (b := 950576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 333874) (b := 541965) sub' (by decide)
  · exact good_sound (a := 268963) (b := 688464) sub' (by decide)
  · exact good_sound (a := 6851) (b := 950576) sub' (by decide)
  · exact good_sound (a := 6787) (b := 950576) sub' (by decide)
  · exact good_sound (a := 6402) (b := 664789) sub' (by decide)
  · exact good_sound (a := 6658) (b := 950576) sub' (by decide)
  · exact good_sound (a := 7170) (b := 950576) sub' (by decide)
  · exact good_sound (a := 6146) (b := 950576) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 342066) (b := 541965) sub' (by decide)
  · exact good_sound (a := 350258) (b := 533773) sub' (by decide)
  · exact good_sound (a := 366642) (b := 541965) sub' (by decide)
  · exact good_sound (a := 72387) (b := 950576) sub' (by decide)
  · exact good_sound (a := 137923) (b := 885040) sub' (by decide)
  · exact good_sound (a := 268931) (b := 688464) sub' (by decide)
  · exact node_13 deg sub'

private theorem node_11 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10767) (b := 623088) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 273071) (b := 688464) sub' (by decide)
  · exact good_sound (a := 10959) (b := 950576) sub' (by decide)
  · exact good_sound (a := 10895) (b := 950576) sub' (by decide)
  · exact good_sound (a := 2314) (b := 672981) sub' (by decide)
  · exact good_sound (a := 10766) (b := 950576) sub' (by decide)
  · exact good_sound (a := 11278) (b := 950576) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 14350) (b := 950576) sub' (by decide)
  · exact good_sound (a := 10254) (b := 623088) sub' (by decide)
  · exact good_sound (a := 26638) (b := 950576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 76495) (b := 950576) sub' (by decide)
  · exact good_sound (a := 142031) (b := 885040) sub' (by decide)
  · exact good_sound (a := 273039) (b := 688464) sub' (by decide)
  · exact node_12 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 2 (extend g_s8 8 18) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297643) (b := 672084) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_7
  · exact good_sound (a := 305839) (b := 655696) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 337982) (b := 524608) sub' (by decide)
  · exact good_sound (a := 337982) (b := 524672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 298155) (b := 672596) sub' (by decide)
  · exact good_sound (a := 297643) (b := 673108) sub' (by decide)
  · exact good_sound (a := 299691) (b := 674132) sub' (by decide)
  · exact good_sound (a := 297643) (b := 676180) sub' (by decide)
  · exact good_sound (a := 314031) (b := 663888) sub' (by decide)
  · exact good_sound (a := 305839) (b := 672080) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 403518) (b := 590144) sub' (by decide)
  · exact good_sound (a := 337982) (b := 655680) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_10
  · exact good_sound (a := 76543) (b := 524544) sub' (by decide)

private def g_s14 : Graph := extend g_0 18 19

private def g_s15 : Graph := extend g_s14 8 7

private def g_s16 : Graph := extend g_s15 6 8

private def g_s17 : Graph := extend g_s16 17 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 0 (extend g_s17 14 8) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27143) (b := 524672) sub' (by decide)
  · exact good_sound (a := 26630) (b := 524672) sub' (by decide)
  · exact good_sound (a := 26630) (b := 524672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 67930) (b := 804005) sub' (by decide)
  · exact good_sound (a := 198938) (b := 541893) sub' (by decide)
  · exact good_sound (a := 67962) (b := 541829) sub' (by decide)
  · exact sound deg 3 0 _ sub' cert_11
  · exact good_sound (a := 27142) (b := 524672) sub' (by decide)
  · exact good_sound (a := 27654) (b := 524672) sub' (by decide)
  · exact good_sound (a := 26630) (b := 524672) sub' (by decide)
  · exact good_sound (a := 30726) (b := 524672) sub' (by decide)
  · exact good_sound (a := 26630) (b := 524672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 67930) (b := 836773) sub' (by decide)
  · exact good_sound (a := 133466) (b := 869541) sub' (by decide)
  · exact good_sound (a := 67930) (b := 935077) sub' (by decide)
  · exact good_sound (a := 67962) (b := 803973) sub' (by decide)
  · exact good_sound (a := 67962) (b := 541829) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 207391) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35178) (b := 672917) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 207390) (b := 524672) sub' (by decide)
  · exact good_sound (a := 207902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact good_sound (a := 210974) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact good_sound (a := 223262) (b := 524672) sub' (by decide)
  · exact good_sound (a := 239646) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206878) (b := 524672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35178) (b := 935061) sub' (by decide)
  · exact good_sound (a := 35178) (b := 672917) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 76415) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 76414) (b := 524672) sub' (by decide)
  · exact good_sound (a := 76926) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 79998) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 92286) (b := 524672) sub' (by decide)
  · exact good_sound (a := 108670) (b := 524672) sub' (by decide)
  · exact good_sound (a := 75902) (b := 524672) sub' (by decide)
  · exact good_sound (a := 206974) (b := 524672) sub' (by decide)
  · exact good_sound (a := 338046) (b := 524672) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_14 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297643) (b := 672084) sub' (by decide)
  · exact good_sound (a := 76503) (b := 819496) sub' (by decide)
  · exact good_sound (a := 305839) (b := 655696) sub' (by decide)
  · exact good_sound (a := 76511) (b := 786720) sub' (by decide)
  · exact good_sound (a := 338623) (b := 524608) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 298155) (b := 672596) sub' (by decide)
  · exact good_sound (a := 297643) (b := 673108) sub' (by decide)
  · exact good_sound (a := 78551) (b := 821544) sub' (by decide)
  · exact good_sound (a := 76503) (b := 823592) sub' (by decide)
  · exact good_sound (a := 84695) (b := 827688) sub' (by decide)
  · exact good_sound (a := 76503) (b := 835880) sub' (by decide)
  · exact good_sound (a := 76511) (b := 819488) sub' (by decide)
  · exact good_sound (a := 142047) (b := 852256) sub' (by decide)
  · exact good_sound (a := 76511) (b := 917792) sub' (by decide)
  · exact good_sound (a := 76543) (b := 786688) sub' (by decide)
  · exact good_sound (a := 76543) (b := 524544) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 16 _ sub' cert_0
  · exact good_sound (a := 297002) (b := 673109) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 297002) (b := 673109) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 297002) (b := 673109) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297258) (b := 672981) sub' (by decide)
  · exact good_sound (a := 297514) (b := 673109) sub' (by decide)
  · exact good_sound (a := 298026) (b := 672597) sub' (by decide)
  · exact good_sound (a := 297002) (b := 673109) sub' (by decide)
  · exact good_sound (a := 301098) (b := 673109) sub' (by decide)
  · exact good_sound (a := 305194) (b := 673109) sub' (by decide)
  · exact good_sound (a := 313386) (b := 664917) sub' (by decide)
  · exact good_sound (a := 297002) (b := 673109) sub' (by decide)
  · exact good_sound (a := 362538) (b := 673109) sub' (by decide)
  · exact good_sound (a := 428074) (b := 607573) sub' (by decide)
  · exact absurd rfl hne
  · exact node_14 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29255

theorem PEqualNP.Outside.L_lib_29255 :
  let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [16, 17], [6, 18], [7, 19], [0, 8], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29255.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
