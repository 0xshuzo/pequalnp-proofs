import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30483

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [17, 18], [19, 20], [6, 7], [7, 21], [8, 9], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6, 20], [5, 6], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 21 ∧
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
  a.testBit 13 && b.testBit 21 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 9, 2, 9, 7, 0, 0, 0, 9, 8, 9, 10, 11, 12, 9, 13, 14, 9, 9, 15, 16, 9, 9]), (9, [0, 17, 18, 19, 20, 19, 21, 22, 22, 0, 0, 23, 24, 18, 25, 18, 26, 27, 28, 29, 30, 22, 31]), (9, [0, 17, 3, 19, 32, 19, 33, 34, 34, 0, 0, 35, 36, 19, 37, 38, 39, 40, 41, 42, 43, 34, 31]), (7, [44, 45, 4, 46, 47, 46, 48, 0, 0, 0, 49, 50, 51, 46, 52, 53, 54, 55, 56, 57, 58, 59, 60]), (12, [61, 0, 0, 62, 63, 62, 64, 61, 61, 61, 61, 61, 0, 62, 5, 65, 66, 67, 68, 69, 70, 61, 61]), (14, [71, 71, 0, 0, 72, 6, 73, 71, 71, 71, 71, 71, 71, 74, 0, 75, 76, 77, 78, 79, 80, 71, 71]), (18, [81, 82, 83, 83, 0, 0, 84, 85, 86, 87, 88, 89, 90, 83, 91, 83, 92, 93, 0, 94, 95, 91, 96]), (16, [97, 98, 99, 0, 0, 100, 101, 102, 98, 103, 98, 104, 105, 99, 98, 106, 0, 107, 108, 109, 110, 98, 98]), (7, [111, 45, 112, 46, 113, 46, 114, 0, 0, 0, 115, 116, 117, 112, 52, 112, 118, 119, 120, 121, 122, 123, 60])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(568021, 6702378), (570069, 6704426), (568021, 6706474), (139304, 7987159), (600789, 6735146), (568021, 6767914), (1092309, 7226666), (568021, 7750954), (139946, 7970133), (565972, 6708523), (139944, 7986519), (174125, 3670992), (698429, 2098112), (698429, 2098048), (568020, 6706475), (570068, 6704427), (141355, 3785684), (174125, 3736528), (305197, 3802064), (174125, 3933136), (1222717, 2622400), (698429, 3146688), (4334250, 3775829), (172076, 3670992), (172076, 2098112), (172076, 2098048), (141994, 7968085), (144042, 7966037), (156328, 7970133), (204844, 3703760), (172076, 3736528), (303148, 3802064)]
private def lf_1 : List (Nat × Nat) := [(172076, 3933136), (172076, 3670976), (172076, 3146688), (141483, 3769172), (139434, 7970645), (139432, 7987031), (172076, 3670224), (172076, 2097344), (142507, 3769172), (141482, 7968597), (143530, 7966549), (155816, 7970645), (204844, 3702992), (172076, 3735760), (303148, 3801296), (172076, 3932368), (172076, 3670208), (172076, 3145920), (172076, 2097280), (4333738, 3776341), (172076, 6299521), (144041, 7980374), (172076, 7872465), (172076, 6299585), (204844, 7905233), (172076, 7938001), (303148, 8003537), (172076, 8134609), (172076, 7872449), (172076, 7348161), (172076, 6315907), (172076, 7888851)]
private def lf_2 : List (Nat × Nat) := [(172076, 6315971), (24576, 8364029), (204844, 7921619), (172076, 7954387), (303148, 8019923), (172076, 8150995), (172076, 7888835), (172076, 7364547), (436237, 6309858), (434190, 6316001), (303116, 6316003), (565300, 6709195), (434316, 6315875), (4629774, 2120417), (434700, 6315491), (4629518, 2120673), (436236, 6313955), (438284, 6311907), (565300, 6709131), (499724, 6316003), (434188, 6316003), (1089588, 7233483), (565300, 7757771), (4628494, 2121697), (108549, 8275962), (663608, 6414215), (73732, 8282107), (109221, 8275290), (109253, 8275258), (109189, 8275322), (109061, 8275450), (108548, 8280059)]
private def lf_3 : List (Nat × Nat) := [(110596, 8278011), (106500, 8282107), (240293, 8144218), (371365, 8013146), (633509, 7751002), (1157797, 7226714), (567509, 6702890), (565460, 6709035), (174637, 3670224), (698941, 2097344), (4334762, 3775317), (567508, 6706987), (569556, 6704939), (174637, 3735760), (305709, 3801296), (174637, 3932368), (1223229, 2621632), (698941, 3145920), (698941, 2097280)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 2 1 (extend g_0 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 5 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact good_sound (a := 570069) (b := 6704426) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6706474) sub' (by decide)
  · exact good_sound (a := 139304) (b := 7987159) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact good_sound (a := 600789) (b := 6735146) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6767914) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact good_sound (a := 1092309) (b := 7226666) sub' (by decide)
  · exact good_sound (a := 568021) (b := 7750954) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)
  · exact good_sound (a := 568021) (b := 6702378) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30483

theorem PEqualNP.Outside.L_lib_30483 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [19, 20], [6, 7], [7, 21], [8, 9], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6, 20], [5, 6], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30483.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
