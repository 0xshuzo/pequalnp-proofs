import Mathlib

namespace PEqualNP.Outside.L_lib_29318

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [190, 191, 192, 192, 192, 192, 0, 0, 193, 194, 195, 196, 197, 198, 199, 0, 200, 201]), (15, [164, 175, 176, 176, 176, 176, 176, 0, 0, 167, 2, 169, 170, 188, 189, 0, 173, 174]), (17, [177, 178, 179, 180, 179, 181, 179, 182, 182, 0, 0, 183, 184, 185, 186, 179, 187, 0]), (15, [164, 165, 166, 166, 166, 166, 166, 0, 0, 167, 168, 169, 170, 171, 172, 0, 173, 174]), (3, [141, 142, 143, 0, 0, 161, 134, 135, 135, 162, 135, 146, 147, 148, 0, 138, 163, 135]), (1, [126, 0, 0, 38, 160, 128, 129, 126, 126, 130, 126, 126, 37, 0, 45, 131, 132, 126]), (13, [117, 117, 0, 0, 159, 119, 120, 117, 117, 121, 117, 117, 122, 0, 123, 124, 125, 117]), (3, [141, 142, 143, 0, 0, 156, 109, 110, 110, 157, 110, 146, 147, 148, 0, 115, 158, 110]), (1, [37, 0, 0, 98, 155, 100, 101, 102, 102, 37, 102, 103, 104, 0, 105, 106, 107, 102]), (17, [86, 87, 88, 88, 153, 88, 90, 91, 91, 0, 0, 92, 154, 94, 95, 96, 97, 0]), (14, [77, 151, 79, 79, 0, 0, 80, 78, 78, 81, 78, 82, 83, 152, 0, 84, 85, 78]), (13, [27, 68, 0, 0, 150, 70, 71, 68, 68, 27, 68, 72, 73, 0, 74, 75, 76, 68]), (3, [141, 142, 143, 0, 0, 144, 52, 53, 53, 145, 53, 146, 147, 148, 0, 58, 149, 60]), (1, [37, 0, 0, 38, 140, 40, 41, 42, 42, 42, 42, 43, 44, 0, 45, 46, 42, 47]), (13, [27, 28, 0, 0, 139, 30, 31, 28, 28, 28, 28, 32, 33, 0, 34, 35, 28, 36]), (3, [48, 49, 50, 0, 0, 133, 134, 135, 135, 136, 135, 112, 137, 114, 0, 138, 59, 135]), (1, [126, 0, 0, 38, 127, 128, 129, 126, 126, 130, 126, 126, 37, 0, 45, 131, 132, 126]), (13, [117, 117, 0, 0, 118, 119, 120, 117, 117, 121, 117, 117, 122, 0, 123, 124, 125, 117]), (3, [48, 49, 50, 0, 0, 108, 109, 110, 110, 111, 110, 112, 113, 114, 0, 115, 116, 110]), (1, [37, 0, 0, 98, 99, 100, 101, 102, 102, 37, 102, 103, 104, 0, 105, 106, 107, 102]), (17, [86, 87, 88, 88, 89, 88, 90, 91, 91, 0, 0, 92, 93, 94, 95, 96, 97, 0]), (14, [77, 78, 79, 78, 0, 0, 80, 78, 78, 81, 78, 82, 83, 78, 0, 84, 85, 78]), (13, [27, 68, 0, 0, 69, 70, 71, 68, 68, 27, 68, 72, 73, 0, 74, 75, 76, 68]), (14, [61, 61, 62, 61, 0, 0, 63, 61, 61, 61, 64, 61, 65, 61, 0, 66, 61, 67]), (3, [48, 49, 50, 0, 0, 51, 52, 53, 53, 54, 53, 55, 56, 57, 0, 58, 59, 60]), (1, [37, 0, 0, 38, 39, 40, 41, 42, 42, 42, 42, 43, 44, 0, 45, 46, 42, 47]), (13, [27, 28, 0, 0, 29, 30, 31, 28, 28, 28, 28, 32, 33, 0, 34, 35, 28, 36])]]

def leaves : List (List (Nat × Nat)) := [
  [(99708, 12931), (2109, 75650), (18445, 75730), (18445, 140706), (2109, 75714), (4157, 77698), (2109, 79746), (99708, 29315), (2109, 108418), (2109, 206722), (107900, 4739), (107892, 21131), (18445, 67538), (18445, 132514), (2109, 67522), (2109, 67458), (4157, 69506), (2109, 71554), (107900, 21123), (2109, 100226), (2109, 198530), (2061, 83888), (14, 72625), (12, 72625), (2093, 83920), (2101, 75722), (2101, 75658), (524, 83408), (2060, 83920), (2101, 79754), (8204, 83920), (2101, 108426)],
  [(66060, 148944), (2101, 206730), (52, 93067), (16396, 72657), (52, 93131), (52, 94091), (52, 97163), (52, 125835), (52, 224139), (2621, 140674), (18989, 140754), (99676, 12963), (2621, 140738), (4669, 142722), (2621, 144770), (99676, 29347), (2621, 173442), (2621, 75138), (18445, 132512), (2613, 157066), (16396, 132512), (2613, 157130), (18957, 132512), (18444, 132512), (2613, 161162), (2613, 189834), (84493, 132512), (231805, 1664), (229758, 1664), (229756, 1664), (18989, 131536), (2621, 131520)],
  [(2621, 131456), (231804, 1664), (18989, 135632), (237948, 1664), (246140, 1664), (2621, 164224), (2621, 196992), (107860, 21163), (18989, 132562), (107868, 4771), (2621, 132546), (2621, 132482), (4669, 134530), (2621, 136578), (107868, 21155), (2621, 165250), (2621, 66946), (2605, 148944), (2613, 140746), (2613, 140682), (2573, 148944), (2060, 148944), (2613, 144778), (8204, 148944), (2613, 173450), (68109, 148944), (4156, 142723), (20524, 142803), (20492, 142755), (4156, 142787), (99708, 10883), (99708, 14979)],
  [(99708, 31363), (4156, 175491), (4156, 77187), (4156, 134531), (20524, 134611), (20492, 134563), (4156, 134595), (4156, 67458), (4156, 167299), (4156, 68995), (4140, 148944), (4148, 142795), (4148, 142731), (524, 138705), (4108, 148944), (4148, 175499), (18445, 75666), (18445, 67474), (2061, 83856), (14, 72641), (12, 72641), (2093, 83856), (524, 148896), (2060, 148896), (4108, 148896), (8204, 148896), (66060, 148896), (18989, 140690), (16398, 132512), (24588, 132512), (18989, 131472), (2621, 135616)],
  [(18989, 132498), (2605, 148880), (2573, 148896), (68109, 148896), (20524, 142739), (20524, 134547), (4140, 148880), (524, 138689), (66060, 138689), (34901, 92074), (32894, 72577), (32892, 72577), (35413, 157098), (33918, 136065), (34900, 157098), (36948, 157098), (41084, 71041), (49276, 71041), (100949, 157098), (166485, 91562), (32894, 73601), (32892, 73601), (231765, 26282), (35925, 156074), (229716, 26282), (35925, 147880), (35933, 131488), (35965, 131456), (231764, 26282), (35925, 160170), (35925, 156072), (35933, 147872)],
  [(35965, 196992), (41084, 71553), (49276, 71553), (2133, 92074), (126, 105345), (124, 105345), (66942, 37505), (2645, 91562), (1150, 103297), (2172, 103297), (4180, 93099), (8316, 105345), (16508, 105345), (68181, 157098), (133717, 91562)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 27 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 27
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 12 4

private def g_s2 : Graph := extend g_s1 5 0

private def g_s3 : Graph := extend g_s2 2 7

private def g_s4 : Graph := extend g_s3 9 2

private def g_s5 : Graph := extend g_s4 7 2

private def g_s6 : Graph := extend g_s5 14 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 26 (extend g_s6 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 25 (extend g_s6 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 24 (extend g_s6 10 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99700) (b := 29323) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_0
  · exact good_sound (a := 18445) (b := 67536) sub' (by decide)
  · exact good_sound (a := 18445) (b := 132512) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67520) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101748) (b := 29323) sub' (by decide)
  · exact good_sound (a := 18445) (b := 71632) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_1
  · exact sound deg 2 24 _ sub' cert_2
  · exact good_sound (a := 2109) (b := 100224) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 198528) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 16396) (b := 136625) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2101) (b := 92106) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 18444) (b := 136625) sub' (by decide)
  · exact good_sound (a := 2101) (b := 96138) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2101) (b := 124810) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 223114) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99156) (b := 28843) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24746) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 99156) (b := 16552) sub' (by decide)
  · exact good_sound (a := 18477) (b := 208) sub' (by decide)
  · exact good_sound (a := 99164) (b := 160) sub' (by decide)
  · exact good_sound (a := 2109) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99156) (b := 25770) sub' (by decide)
  · exact good_sound (a := 99156) (b := 26794) sub' (by decide)
  · exact good_sound (a := 18477) (b := 4304) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24744) sub' (by decide)
  · exact good_sound (a := 99164) (b := 16544) sub' (by decide)
  · exact good_sound (a := 2109) (b := 32896) sub' (by decide)
  · exact good_sound (a := 164692) (b := 91306) sub' (by decide)
  · exact good_sound (a := 99156) (b := 156842) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 101717) (b := 25258) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 101717) (b := 17064) sub' (by decide)
  · exact good_sound (a := 18477) (b := 66512) sub' (by decide)
  · exact good_sound (a := 101725) (b := 672) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66496) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 103765) (b := 27306) sub' (by decide)
  · exact good_sound (a := 18477) (b := 70608) sub' (by decide)
  · exact good_sound (a := 101717) (b := 25256) sub' (by decide)
  · exact good_sound (a := 101725) (b := 17056) sub' (by decide)
  · exact good_sound (a := 2109) (b := 99200) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact good_sound (a := 2109) (b := 197504) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2053) (b := 75706) sub' (by decide)
  · exact good_sound (a := 6) (b := 72625) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2085) (b := 75738) sub' (by decide)
  · exact good_sound (a := 99654) (b := 4785) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 66822) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2565) (b := 75226) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2052) (b := 75738) sub' (by decide)
  · exact good_sound (a := 4100) (b := 75738) sub' (by decide)
  · exact good_sound (a := 8196) (b := 71089) sub' (by decide)
  · exact good_sound (a := 18469) (b := 75738) sub' (by decide)
  · exact good_sound (a := 99590) (b := 4817) sub' (by decide)
  · exact good_sound (a := 68101) (b := 140762) sub' (by decide)
  · exact good_sound (a := 133637) (b := 75226) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s1 5 4) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s1 5 9

private def g_s8 : Graph := extend g_s7 2 7

private def g_s9 : Graph := extend g_s8 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 22 (extend g_s9 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s9 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 20 (extend g_s9 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 19 (extend g_s9 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 18 (extend g_s9 10 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99668) (b := 29355) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_4
  · exact good_sound (a := 18989) (b := 132560) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_5
  · exact good_sound (a := 2621) (b := 132544) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 101716) (b := 29355) sub' (by decide)
  · exact good_sound (a := 18989) (b := 136656) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_7
  · exact sound deg 2 18 _ sub' cert_8
  · exact good_sound (a := 2621) (b := 165248) sub' (by decide)
  · exact good_sound (a := 2621) (b := 66944) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17966) (b := 4305) sub' (by decide)
  · exact good_sound (a := 101205) (b := 24746) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 101205) (b := 16552) sub' (by decide)
  · exact good_sound (a := 18989) (b := 208) sub' (by decide)
  · exact good_sound (a := 101213) (b := 160) sub' (by decide)
  · exact good_sound (a := 2621) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 101205) (b := 25770) sub' (by decide)
  · exact good_sound (a := 17966) (b := 6352) sub' (by decide)
  · exact good_sound (a := 18989) (b := 4304) sub' (by decide)
  · exact good_sound (a := 101205) (b := 24744) sub' (by decide)
  · exact good_sound (a := 101213) (b := 16544) sub' (by decide)
  · exact good_sound (a := 2621) (b := 32896) sub' (by decide)
  · exact good_sound (a := 166741) (b := 91306) sub' (by decide)
  · exact good_sound (a := 101205) (b := 156842) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2053) (b := 75706) sub' (by decide)
  · exact good_sound (a := 6) (b := 72625) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2597) (b := 140762) sub' (by decide)
  · exact good_sound (a := 99654) (b := 4785) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 66822) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2565) (b := 140762) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2052) (b := 140762) sub' (by decide)
  · exact good_sound (a := 4100) (b := 140762) sub' (by decide)
  · exact good_sound (a := 8196) (b := 71089) sub' (by decide)
  · exact good_sound (a := 18981) (b := 140762) sub' (by decide)
  · exact good_sound (a := 99590) (b := 4817) sub' (by decide)
  · exact good_sound (a := 68101) (b := 140762) sub' (by decide)
  · exact good_sound (a := 133637) (b := 75226) sub' (by decide)

private def g_s10 : Graph := extend g_s1 5 12

private def g_s11 : Graph := extend g_s10 2 7

private def g_s12 : Graph := extend g_s11 9 2

private def g_s13 : Graph := extend g_s12 7 2

private def g_s14 : Graph := extend g_s13 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 17 (extend g_s14 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 16 (extend g_s14 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 15 (extend g_s14 10 14) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99700) (b := 31371) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_9
  · exact good_sound (a := 20524) (b := 132560) sub' (by decide)
  · exact good_sound (a := 20492) (b := 132512) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132544) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)
  · exact good_sound (a := 4156) (b := 67456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101748) (b := 29323) sub' (by decide)
  · exact good_sound (a := 103764) (b := 27307) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_10
  · exact sound deg 2 15 _ sub' cert_11
  · exact good_sound (a := 4156) (b := 165248) sub' (by decide)
  · exact good_sound (a := 4156) (b := 66944) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 16396) (b := 138705) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4148) (b := 159179) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 16908) (b := 138705) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4148) (b := 191883) sub' (by decide)
  · exact good_sound (a := 82444) (b := 138705) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99156) (b := 26795) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24746) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 99156) (b := 16552) sub' (by decide)
  · exact good_sound (a := 20524) (b := 208) sub' (by decide)
  · exact good_sound (a := 99164) (b := 160) sub' (by decide)
  · exact good_sound (a := 4156) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99156) (b := 27819) sub' (by decide)
  · exact good_sound (a := 99156) (b := 26794) sub' (by decide)
  · exact good_sound (a := 99156) (b := 28842) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24744) sub' (by decide)
  · exact good_sound (a := 99164) (b := 16544) sub' (by decide)
  · exact good_sound (a := 4156) (b := 32896) sub' (by decide)
  · exact good_sound (a := 164692) (b := 93355) sub' (by decide)
  · exact good_sound (a := 99156) (b := 158891) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 101717) (b := 25258) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 101717) (b := 17064) sub' (by decide)
  · exact good_sound (a := 20524) (b := 720) sub' (by decide)
  · exact good_sound (a := 101725) (b := 672) sub' (by decide)
  · exact good_sound (a := 4156) (b := 704) sub' (by decide)
  · exact good_sound (a := 101757) (b := 640) sub' (by decide)
  · exact good_sound (a := 4156) (b := 131968) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 103765) (b := 27306) sub' (by decide)
  · exact good_sound (a := 101717) (b := 29354) sub' (by decide)
  · exact good_sound (a := 101717) (b := 25256) sub' (by decide)
  · exact good_sound (a := 101725) (b := 17056) sub' (by decide)
  · exact good_sound (a := 4156) (b := 33408) sub' (by decide)
  · exact good_sound (a := 167293) (b := 66176) sub' (by decide)
  · exact good_sound (a := 101757) (b := 131712) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2053) (b := 75706) sub' (by decide)
  · exact good_sound (a := 6) (b := 72625) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4132) (b := 140762) sub' (by decide)
  · exact good_sound (a := 99654) (b := 4785) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 66822) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2565) (b := 140762) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4817) sub' (by decide)
  · exact good_sound (a := 2052) (b := 140762) sub' (by decide)
  · exact good_sound (a := 4100) (b := 140762) sub' (by decide)
  · exact good_sound (a := 8196) (b := 71089) sub' (by decide)
  · exact good_sound (a := 20516) (b := 140762) sub' (by decide)
  · exact good_sound (a := 99590) (b := 4817) sub' (by decide)
  · exact good_sound (a := 68101) (b := 140762) sub' (by decide)
  · exact good_sound (a := 133637) (b := 75226) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 16430) (b := 72657) sub' (by decide)
  · exact good_sound (a := 16428) (b := 72657) sub' (by decide)
  · exact good_sound (a := 16428) (b := 72657) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 83246) (b := 4817) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 17454) (b := 4817) sub' (by decide)
  · exact good_sound (a := 18476) (b := 71121) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 24620) (b := 71121) sub' (by decide)
  · exact good_sound (a := 16428) (b := 71121) sub' (by decide)
  · exact good_sound (a := 116014) (b := 4817) sub' (by decide)
  · exact good_sound (a := 82990) (b := 4817) sub' (by decide)
  · exact good_sound (a := 148526) (b := 4817) sub' (by decide)

private def g_s15 : Graph := extend g_0 12 6

private def g_s16 : Graph := extend g_s15 4 7

private def g_s17 : Graph := extend g_s16 5 0

private def g_s18 : Graph := extend g_s17 9 2

private def g_s19 : Graph := extend g_s18 7 2

private def g_s20 : Graph := extend g_s19 14 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 14 (extend g_s20 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 13 (extend g_s20 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 12 (extend g_s20 10 14) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99700) (b := 29323) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_12
  · exact good_sound (a := 18445) (b := 67472) sub' (by decide)
  · exact good_sound (a := 18445) (b := 132512) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67520) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101748) (b := 29323) sub' (by decide)
  · exact good_sound (a := 2109) (b := 71616) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_13
  · exact sound deg 2 12 _ sub' cert_14
  · exact good_sound (a := 2109) (b := 100224) sub' (by decide)
  · exact good_sound (a := 2109) (b := 67456) sub' (by decide)
  · exact good_sound (a := 2109) (b := 198528) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_20 deg sub'
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 16396) (b := 136641) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2101) (b := 92106) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 18444) (b := 136641) sub' (by decide)
  · exact good_sound (a := 2101) (b := 96138) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2101) (b := 124810) sub' (by decide)
  · exact good_sound (a := 2101) (b := 92042) sub' (by decide)
  · exact good_sound (a := 2101) (b := 223114) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99156) (b := 28843) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24746) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 99156) (b := 16552) sub' (by decide)
  · exact good_sound (a := 18477) (b := 144) sub' (by decide)
  · exact good_sound (a := 99164) (b := 160) sub' (by decide)
  · exact good_sound (a := 2109) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99156) (b := 25770) sub' (by decide)
  · exact good_sound (a := 99156) (b := 26794) sub' (by decide)
  · exact good_sound (a := 2109) (b := 4288) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24744) sub' (by decide)
  · exact good_sound (a := 99164) (b := 16544) sub' (by decide)
  · exact good_sound (a := 2109) (b := 32896) sub' (by decide)
  · exact good_sound (a := 164692) (b := 91306) sub' (by decide)
  · exact good_sound (a := 99156) (b := 156842) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 101717) (b := 25258) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 101717) (b := 17064) sub' (by decide)
  · exact good_sound (a := 18477) (b := 66448) sub' (by decide)
  · exact good_sound (a := 101725) (b := 672) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66496) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 103765) (b := 27306) sub' (by decide)
  · exact good_sound (a := 2109) (b := 70592) sub' (by decide)
  · exact good_sound (a := 101717) (b := 25256) sub' (by decide)
  · exact good_sound (a := 101725) (b := 17056) sub' (by decide)
  · exact good_sound (a := 2109) (b := 99200) sub' (by decide)
  · exact good_sound (a := 2109) (b := 66432) sub' (by decide)
  · exact good_sound (a := 2109) (b := 197504) sub' (by decide)

private def g_s21 : Graph := extend g_s16 5 9

private def g_s22 : Graph := extend g_s21 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 11 (extend g_s22 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 10 (extend g_s22 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 9 (extend g_s22 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 8 (extend g_s22 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 7 (extend g_s22 10 14) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99668) (b := 29355) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_15
  · exact good_sound (a := 18989) (b := 132496) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_16
  · exact good_sound (a := 2621) (b := 132544) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_17
  · exact absurd rfl hne
  · exact good_sound (a := 101716) (b := 29355) sub' (by decide)
  · exact good_sound (a := 2621) (b := 136640) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_18
  · exact sound deg 2 7 _ sub' cert_19
  · exact good_sound (a := 2621) (b := 165248) sub' (by decide)
  · exact good_sound (a := 2621) (b := 66944) sub' (by decide)
  · exact good_sound (a := 2621) (b := 132480) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1598) (b := 4289) sub' (by decide)
  · exact good_sound (a := 101205) (b := 24746) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 101205) (b := 16552) sub' (by decide)
  · exact good_sound (a := 117613) (b := 144) sub' (by decide)
  · exact good_sound (a := 101213) (b := 160) sub' (by decide)
  · exact good_sound (a := 2621) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 101205) (b := 25770) sub' (by decide)
  · exact good_sound (a := 1598) (b := 6336) sub' (by decide)
  · exact good_sound (a := 2621) (b := 4288) sub' (by decide)
  · exact good_sound (a := 101205) (b := 24744) sub' (by decide)
  · exact good_sound (a := 101213) (b := 16544) sub' (by decide)
  · exact good_sound (a := 2621) (b := 32896) sub' (by decide)
  · exact good_sound (a := 166741) (b := 91306) sub' (by decide)
  · exact good_sound (a := 101205) (b := 156842) sub' (by decide)

private def g_s23 : Graph := extend g_s16 5 12

private def g_s24 : Graph := extend g_s23 9 2

private def g_s25 : Graph := extend g_s24 7 2

private def g_s26 : Graph := extend g_s25 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 6 (extend g_s26 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 5 (extend g_s26 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 4 (extend g_s26 10 14) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99700) (b := 31371) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_20
  · exact good_sound (a := 20524) (b := 132496) sub' (by decide)
  · exact good_sound (a := 20492) (b := 132512) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132544) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)
  · exact good_sound (a := 4156) (b := 67456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 101748) (b := 29323) sub' (by decide)
  · exact good_sound (a := 103764) (b := 27307) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_21
  · exact sound deg 2 4 _ sub' cert_22
  · exact good_sound (a := 4156) (b := 165248) sub' (by decide)
  · exact good_sound (a := 4156) (b := 66944) sub' (by decide)
  · exact good_sound (a := 4156) (b := 132480) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 16398) (b := 138689) sub' (by decide)
  · exact good_sound (a := 16396) (b := 138689) sub' (by decide)
  · exact good_sound (a := 16396) (b := 138689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4148) (b := 159179) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 16908) (b := 138689) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)
  · exact good_sound (a := 18444) (b := 136641) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 24588) (b := 138689) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4148) (b := 191883) sub' (by decide)
  · exact good_sound (a := 82444) (b := 138689) sub' (by decide)
  · exact good_sound (a := 4148) (b := 159115) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99156) (b := 26795) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24746) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 99156) (b := 16552) sub' (by decide)
  · exact good_sound (a := 115564) (b := 144) sub' (by decide)
  · exact good_sound (a := 99164) (b := 160) sub' (by decide)
  · exact good_sound (a := 4156) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99156) (b := 27819) sub' (by decide)
  · exact good_sound (a := 99156) (b := 26794) sub' (by decide)
  · exact good_sound (a := 99156) (b := 28842) sub' (by decide)
  · exact good_sound (a := 99156) (b := 24744) sub' (by decide)
  · exact good_sound (a := 99164) (b := 16544) sub' (by decide)
  · exact good_sound (a := 4156) (b := 32896) sub' (by decide)
  · exact good_sound (a := 164692) (b := 93355) sub' (by decide)
  · exact good_sound (a := 99156) (b := 158891) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 101717) (b := 25258) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 101717) (b := 17064) sub' (by decide)
  · exact good_sound (a := 118125) (b := 656) sub' (by decide)
  · exact good_sound (a := 101725) (b := 672) sub' (by decide)
  · exact good_sound (a := 4156) (b := 704) sub' (by decide)
  · exact good_sound (a := 101757) (b := 640) sub' (by decide)
  · exact good_sound (a := 4156) (b := 131968) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 103765) (b := 27306) sub' (by decide)
  · exact good_sound (a := 101717) (b := 29354) sub' (by decide)
  · exact good_sound (a := 101717) (b := 25256) sub' (by decide)
  · exact good_sound (a := 101725) (b := 17056) sub' (by decide)
  · exact good_sound (a := 4156) (b := 33408) sub' (by decide)
  · exact good_sound (a := 167293) (b := 66176) sub' (by decide)
  · exact good_sound (a := 101757) (b := 131712) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_17 deg sub'
  · exact good_sound (a := 62) (b := 72641) sub' (by decide)
  · exact good_sound (a := 60) (b := 72641) sub' (by decide)
  · exact good_sound (a := 60) (b := 72641) sub' (by decide)
  · exact good_sound (a := 60) (b := 72641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 66878) (b := 4801) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 1086) (b := 4801) sub' (by decide)
  · exact good_sound (a := 2108) (b := 71105) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 8252) (b := 71105) sub' (by decide)
  · exact good_sound (a := 16444) (b := 71105) sub' (by decide)
  · exact good_sound (a := 99646) (b := 4801) sub' (by decide)
  · exact good_sound (a := 66622) (b := 4801) sub' (by decide)
  · exact good_sound (a := 132158) (b := 4801) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2069) (b := 92074) sub' (by decide)
  · exact good_sound (a := 30) (b := 72641) sub' (by decide)
  · exact good_sound (a := 28) (b := 72641) sub' (by decide)
  · exact good_sound (a := 28) (b := 72641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 66846) (b := 4801) sub' (by decide)
  · exact good_sound (a := 2581) (b := 157098) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4801) sub' (by decide)
  · exact good_sound (a := 2068) (b := 157098) sub' (by decide)
  · exact good_sound (a := 4116) (b := 157098) sub' (by decide)
  · exact good_sound (a := 8220) (b := 71105) sub' (by decide)
  · exact good_sound (a := 16412) (b := 71105) sub' (by decide)
  · exact good_sound (a := 99614) (b := 4801) sub' (by decide)
  · exact good_sound (a := 68117) (b := 157098) sub' (by decide)
  · exact good_sound (a := 133653) (b := 91562) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 3 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 1 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 0 (extend g_0 12 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99710) (b := 4737) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 99670) (b := 21161) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 99678) (b := 4769) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 99710) (b := 4737) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_23
  · exact good_sound (a := 99710) (b := 4737) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_24
  · exact good_sound (a := 99710) (b := 6785) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 99670) (b := 29353) sub' (by decide)
  · exact good_sound (a := 99678) (b := 21153) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_25
  · exact good_sound (a := 165246) (b := 70273) sub' (by decide)
  · exact good_sound (a := 99710) (b := 135809) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29318

theorem PEqualNP.Outside.L_lib_29318 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29318.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
