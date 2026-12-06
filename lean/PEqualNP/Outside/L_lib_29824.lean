import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29824

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 10], [3, 4], [4, 9], [5, 9], [0, 1], [1, 7], [2, 8], [1, 2], [5, 12], [2, 11], [2, 3], [5, 13], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [82, 0, 0, 83, 1, 2, 82, 82, 0, 82, 84, 85, 82, 82]), (2, [86, 87, 0, 0, 0, 88, 86, 86, 86, 86, 89, 90, 86, 86]), (7, [91, 3, 0, 92, 42, 43, 91, 0, 0, 91, 93, 94, 91, 91]), (2, [86, 95, 0, 0, 0, 4, 86, 86, 86, 86, 96, 97, 86, 86]), (0, [0, 0, 5, 98, 99, 11, 0, 17, 36, 100, 101, 102, 100, 100]), (3, [6, 103, 103, 0, 0, 104, 105, 106, 107, 0, 108, 109, 9, 10]), (13, [0, 7, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [8, 119, 119, 120, 0, 0, 121, 122, 123, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 138, 139, 140, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 142, 143, 144, 116, 117, 118, 116, 0]), (3, [12, 103, 103, 0, 0, 104, 145, 146, 147, 0, 108, 109, 15, 16]), (13, [0, 13, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [14, 119, 119, 120, 0, 0, 148, 149, 150, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 151, 152, 153, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 154, 155, 156, 116, 117, 118, 116, 0]), (6, [157, 0, 18, 158, 159, 24, 0, 0, 30, 157, 160, 161, 157, 157]), (3, [19, 103, 103, 0, 0, 104, 162, 163, 107, 0, 108, 109, 22, 23]), (13, [0, 20, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [21, 119, 119, 120, 0, 0, 164, 165, 123, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 167, 140, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 169, 144, 116, 117, 118, 116, 0]), (3, [25, 103, 103, 0, 0, 104, 162, 170, 171, 0, 108, 109, 28, 29]), (13, [0, 26, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [27, 119, 119, 120, 0, 0, 164, 172, 173, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 174, 175, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 176, 177, 116, 117, 118, 116, 0]), (3, [31, 103, 103, 0, 0, 104, 162, 178, 107, 0, 108, 109, 34, 35]), (13, [0, 32, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [33, 119, 119, 120, 0, 0, 164, 179, 123, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 180, 140, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 181, 144, 116, 117, 118, 116, 0]), (3, [37, 103, 103, 0, 0, 104, 182, 183, 107, 0, 108, 109, 40, 41]), (13, [0, 38, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [39, 119, 119, 120, 0, 0, 184, 185, 123, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 186, 187, 140, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 188, 189, 144, 116, 117, 118, 116, 0]), (2, [86, 87, 0, 0, 0, 190, 86, 86, 191, 86, 89, 90, 86, 86]), (2, [86, 95, 0, 0, 0, 44, 86, 86, 192, 86, 96, 97, 86, 86]), (0, [0, 0, 45, 98, 99, 51, 0, 57, 76, 100, 101, 102, 100, 100]), (3, [46, 103, 103, 0, 0, 104, 105, 193, 194, 0, 108, 109, 49, 50]), (13, [0, 47, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [48, 119, 119, 120, 0, 0, 121, 195, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 138, 197, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 142, 199, 200, 116, 117, 118, 116, 0]), (3, [52, 103, 103, 0, 0, 104, 145, 146, 194, 0, 108, 109, 55, 56]), (13, [0, 53, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [54, 119, 119, 120, 0, 0, 148, 149, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 151, 152, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 154, 155, 200, 116, 117, 118, 116, 0]), (6, [157, 0, 58, 158, 159, 64, 0, 0, 70, 157, 160, 161, 157, 157]), (3, [59, 103, 103, 0, 0, 104, 162, 201, 194, 0, 108, 109, 62, 63]), (13, [0, 60, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [61, 119, 119, 120, 0, 0, 164, 202, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 203, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 204, 200, 116, 117, 118, 116, 0])]
private def br_2 : List (Nat × List Nat) := [(3, [65, 103, 103, 0, 0, 104, 162, 170, 194, 0, 108, 109, 68, 69]), (13, [0, 66, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [67, 119, 119, 120, 0, 0, 164, 172, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 174, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 176, 200, 116, 117, 118, 116, 0]), (3, [71, 103, 103, 0, 0, 104, 162, 178, 194, 0, 108, 109, 74, 75]), (13, [0, 72, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [73, 119, 119, 120, 0, 0, 164, 179, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 166, 180, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 168, 181, 200, 116, 117, 118, 116, 0]), (3, [77, 103, 103, 0, 0, 104, 182, 183, 194, 0, 108, 109, 80, 81]), (13, [0, 78, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 116, 0]), (4, [79, 119, 119, 120, 0, 0, 184, 185, 196, 0, 124, 125, 126, 127]), (5, [0, 0, 128, 129, 130, 0, 131, 132, 133, 134, 135, 136, 134, 134]), (13, [0, 137, 137, 111, 112, 0, 186, 187, 198, 116, 117, 118, 116, 0]), (13, [0, 141, 141, 111, 112, 0, 188, 189, 200, 116, 117, 118, 116, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(62, 13249), (54, 13257), (54, 16329), (54, 15305), (3130, 13253), (6, 13297), (38, 13265), (1030, 13297), (2054, 13297), (62, 12993), (54, 13001), (54, 16073), (54, 15049), (6, 13281), (1030, 13281), (2054, 13281), (38, 12825), (38, 12817), (38, 12801), (38, 15897), (38, 14873), (14, 13281), (3114, 13269), (3146, 12853), (3210, 12853), (3338, 13045), (1038, 13281), (2062, 13281), (3083, 12820), (38, 12824), (38, 12816), (3083, 13268)]
private def lf_1 : List (Nat × Nat) := [(3083, 13204), (3083, 13076), (38, 12800), (38, 15896), (38, 14872), (22, 13281), (30, 13281), (3162, 12837), (3226, 12837), (3354, 13029), (1054, 13281), (2078, 13281), (12318, 993), (8222, 5089), (3083, 12852), (23, 12840), (15, 12848), (15, 13280), (15, 13216), (15, 13088), (15, 12832), (23, 15912), (23, 14888), (12302, 993), (15434, 565), (15498, 565), (15626, 757), (8206, 5089), (11338, 4661), (11402, 4661), (11530, 4853), (78, 12833)]
private def lf_2 : List (Nat × Nat) := [(142, 12833), (270, 12833), (94, 12833), (158, 12833), (286, 12833), (12366, 545), (12430, 545), (12558, 545), (8270, 4641), (8334, 4641), (8462, 4641), (38, 12865), (38, 12889), (38, 12881), (38, 15961), (38, 14937), (78, 13217), (3210, 12917), (94, 13217), (3226, 12901), (12366, 929), (15498, 629), (8270, 5025), (11402, 4725), (142, 12897), (270, 12897), (158, 12897), (286, 12897), (12430, 609), (12558, 609), (8334, 4705), (8462, 4705)]
private def lf_3 : List (Nat × Nat) := [(142, 13153), (158, 13153), (12430, 865), (8334, 4961), (78, 13089), (142, 13089), (94, 13089), (158, 13089), (12366, 801), (12430, 801), (8270, 4897), (8334, 4897), (38, 13009), (262, 13041), (262, 13025), (3242, 12821), (270, 13025), (3482, 12837), (286, 13025), (15754, 565), (12558, 737), (11658, 4661), (8462, 4833), (3242, 12885), (3482, 12901), (15754, 629), (11658, 4725)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 8 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 5

private def g_s2 : Graph := extend g_s1 7 1

private def g_s3 : Graph := extend g_s2 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 5 (extend g_s3 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 11 (extend g_s3 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 17 (extend g_s3 0 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 36 (extend g_s3 0 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 5 _ sub' cert_1
  · exact good_sound (a := 38) (b := 12825) sub' (by decide)
  · exact good_sound (a := 38) (b := 12817) sub' (by decide)
  · exact sound deg 5 11 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact sound deg 6 17 _ sub' cert_3
  · exact sound deg 5 36 _ sub' cert_4
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)
  · exact good_sound (a := 38) (b := 15897) sub' (by decide)
  · exact good_sound (a := 38) (b := 14873) sub' (by decide)
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 6) (b := 13281) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 1030) (b := 13281) sub' (by decide)
  · exact good_sound (a := 2054) (b := 13281) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 42 (extend g_s1 7 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 7 5

private def g_s5 : Graph := extend g_s4 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 45 (extend g_s5 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 51 (extend g_s5 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 57 (extend g_s5 0 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 76 (extend g_s5 0 8) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 45 _ sub' cert_6
  · exact good_sound (a := 38) (b := 12825) sub' (by decide)
  · exact good_sound (a := 38) (b := 12817) sub' (by decide)
  · exact sound deg 5 51 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact sound deg 6 57 _ sub' cert_8
  · exact sound deg 5 76 _ sub' cert_9
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)
  · exact good_sound (a := 38) (b := 15897) sub' (by decide)
  · exact good_sound (a := 38) (b := 14873) sub' (by decide)
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)
  · exact good_sound (a := 38) (b := 12801) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 6) (b := 13281) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 262) (b := 13025) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 1030) (b := 13281) sub' (by decide)
  · exact good_sound (a := 2054) (b := 13281) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)
  · exact good_sound (a := 3130) (b := 13253) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 12993) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 54) (b := 13001) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_5
  · exact node_4 deg sub'
  · exact good_sound (a := 62) (b := 12993) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 12993) sub' (by decide)
  · exact good_sound (a := 54) (b := 16073) sub' (by decide)
  · exact good_sound (a := 54) (b := 15049) sub' (by decide)
  · exact good_sound (a := 62) (b := 12993) sub' (by decide)
  · exact good_sound (a := 62) (b := 12993) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 54) (b := 13257) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 54) (b := 16329) sub' (by decide)
  · exact good_sound (a := 54) (b := 15305) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29824

theorem PEqualNP.Outside.L_lib_29824 : let N : List (List ℕ) := [[1, 6], [2, 10], [3, 4], [4, 9], [5, 9], [0, 1], [1, 7], [2, 8], [1, 2], [5, 12], [2, 11], [2, 3], [5, 13], [0, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29824.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
