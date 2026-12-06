import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30556

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [9, 1, 10, 2, 11, 6, 0, 0, 0, 12, 7, 13, 14, 15, 16, 11, 17, 18, 19, 11, 20, 21, 22, 8]), (10, [0, 0, 23, 24, 25, 26, 25, 26, 26, 26, 0, 27, 28, 29, 30, 25, 31, 32, 33, 25, 26, 34, 35, 36]), (10, [0, 0, 23, 3, 25, 37, 25, 37, 37, 37, 0, 38, 28, 39, 40, 25, 41, 42, 43, 25, 37, 44, 45, 46]), (14, [47, 47, 0, 0, 48, 47, 48, 47, 47, 47, 49, 47, 50, 51, 0, 48, 4, 52, 53, 48, 47, 54, 55, 56]), (18, [57, 58, 59, 60, 0, 0, 61, 62, 63, 64, 65, 66, 67, 68, 69, 60, 5, 60, 0, 70, 71, 72, 73, 74]), (2, [75, 76, 0, 77, 78, 75, 75, 75, 75, 75, 79, 75, 80, 76, 81, 0, 0, 82, 83, 84, 75, 85, 86, 87]), (18, [88, 89, 90, 91, 0, 0, 92, 93, 94, 95, 96, 97, 98, 99, 100, 91, 91, 91, 0, 101, 102, 103, 104, 105]), (23, [106, 107, 108, 109, 110, 111, 110, 111, 111, 0, 0, 112, 113, 114, 115, 110, 116, 117, 118, 110, 111, 119, 120, 0]), (8, [121, 122, 123, 124, 125, 126, 125, 126, 0, 0, 127, 128, 129, 130, 131, 125, 132, 133, 134, 125, 126, 135, 136, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1189802, 628821), (1190827, 622676), (1256367, 557136), (9577898, 629333), (1192875, 624724), (1190827, 626772), (1199019, 630868), (1190827, 639060), (1190827, 622672), (1387439, 688208), (1256367, 819280), (2304943, 1605712), (1256367, 2654288), (9577898, 4823637), (5384875, 9012564), (1181608, 647254), (5450415, 8947024), (1050528, 1040478), (5386923, 9014612), (5384875, 9016660), (1189800, 639062), (1197992, 630870), (1247144, 581718), (1181600, 909406), (1312672, 778334), (3147680, 1040478), (5244832, 1040478), (9439136, 1040478), (1050528, 1015896), (7762603, 8949076), (5393067, 9020756), (5384875, 9028948)]
private def lf_1 : List (Nat × Nat) := [(5384875, 9012560), (1181600, 884824), (1312672, 753752), (3147680, 1015896), (5244832, 1015896), (9439136, 1015896), (1067939, 1015896), (5442221, 8971602), (1077155, 1015896), (1080227, 1015896), (1076131, 1015896), (1207203, 884824), (1338275, 753752), (3173283, 1015896), (5270435, 1015896), (9464739, 1015896), (1140722, 432141), (1117173, 450570), (1141747, 425996), (1125367, 425992), (1125303, 426056), (9528690, 4627085), (5319415, 8815880), (9528818, 432653), (1125367, 427016), (1143795, 428044), (1141747, 430092), (1133559, 434184), (1125367, 442376), (1125303, 950344), (15302583, 1474632), (9528690, 6724237)]
private def lf_2 : List (Nat × Nat) := [(9528818, 4626957), (1125367, 8815624), (1051621, 491528), (1059815, 491528), (7740077, 9037138), (1059831, 491528), (1060839, 491528), (1063911, 491528), (1076199, 491528), (1190887, 360456), (1321895, 753752), (1584103, 491528), (3156967, 491528), (5254119, 491528), (9448423, 491528), (1048672, 522255), (1048672, 516110), (1048672, 491532), (1048672, 491528), (5311157, 8840522), (1048672, 13107087), (1048672, 8912655), (1048672, 523791), (1048672, 523279), (1048672, 522254), (1048672, 520206), (1048672, 516108), (1048672, 507916), (5311157, 9364810), (2097248, 14155663), (1048672, 15204239), (1048672, 13106959)]
private def lf_3 : List (Nat × Nat) := [(1048672, 8912399), (5383850, 9017685), (9576874, 629845), (5384875, 9011540), (9568680, 654423), (5450415, 8946000), (9437600, 1047647), (9578922, 627797), (9580970, 625749), (9576872, 646231), (9585064, 638039), (9634216, 588887), (9568672, 916575), (9699744, 785503), (11534752, 1047647), (13631904, 1047647), (5383850, 629077), (1188266, 9018965), (5384875, 622932), (1180072, 9043543), (5450415, 557392), (1048992, 9436767), (1189290, 9017941), (1190314, 9016917), (1192362, 9014869), (1188264, 9035351), (1196456, 9027159), (1245608, 8978007), (1180064, 9305695), (1311136, 9174623), (3146144, 9436767), (5243296, 9436767)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30556

theorem PEqualNP.Outside.L_lib_30556 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30556.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
