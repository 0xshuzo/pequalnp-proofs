import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30534

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 9], [9, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 7 && b.testBit 12 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(19, [12, 1, 13, 7, 13, 8, 13, 9, 13, 0, 0, 14, 13, 10, 13, 11, 13, 15, 16, 0]), (10, [0, 0, 17, 18, 17, 19, 17, 20, 17, 20, 0, 2, 17, 21, 17, 22, 17, 23, 24, 17]), (13, [25, 26, 0, 0, 27, 3, 28, 4, 29, 30, 31, 5, 26, 0, 32, 6, 33, 34, 35, 36]), (15, [37, 38, 39, 39, 0, 0, 40, 41, 42, 43, 44, 45, 39, 38, 39, 0, 46, 47, 48, 49]), (18, [50, 51, 52, 52, 52, 52, 0, 0, 53, 54, 55, 56, 52, 51, 52, 52, 52, 52, 0, 57]), (0, [0, 58, 59, 60, 61, 62, 63, 64, 64, 64, 65, 0, 0, 66, 67, 68, 69, 70, 71, 72]), (3, [73, 74, 75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 75, 74, 75, 0, 83, 84, 85, 86]), (13, [87, 26, 0, 0, 27, 88, 28, 89, 29, 90, 31, 91, 26, 0, 32, 92, 33, 93, 94, 36]), (15, [95, 38, 96, 38, 0, 0, 40, 97, 42, 98, 44, 99, 38, 38, 96, 0, 46, 100, 101, 49]), (18, [102, 103, 103, 103, 103, 103, 0, 0, 53, 104, 105, 106, 103, 103, 103, 103, 103, 103, 0, 57]), (1, [107, 0, 0, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 0, 118, 119, 120, 121, 122, 123]), (3, [124, 74, 125, 0, 0, 126, 77, 127, 79, 128, 81, 129, 74, 74, 125, 0, 83, 130, 131, 86])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(173738, 612693), (174763, 610644), (173738, 612692), (305835, 741716), (174763, 872788), (174763, 611668), (165544, 618838), (132768, 651614), (1664, 1044862), (173736, 610646), (165536, 618846), (305835, 742740), (174763, 873812), (135100, 12291), (134077, 12290), (166573, 603474), (133821, 537922), (133821, 537858), (658876, 12803), (134077, 13314), (166573, 619858), (133821, 603458), (264893, 668994), (133821, 800066), (134077, 537602), (141218, 55309), (150453, 45066), (142243, 53260), (150197, 570698), (35469, 931170), (150197, 570634), (663970, 56845)]
private def lf_1 : List (Nat × Nat) := [(150453, 46090), (141218, 55308), (150197, 636234), (166541, 800098), (297613, 669026), (150453, 570378), (10114, 514109), (84949, 438314), (11139, 512060), (84693, 963882), (532866, 515645), (84949, 439338), (10114, 514108), (84949, 963626), (172715, 613716), (132029, 14338), (132025, 14338), (132017, 14338), (132001, 14338), (961, 14338), (897, 14338), (1921, 14338), (172713, 613718), (148409, 14338), (164785, 14338), (66497, 14338), (131969, 14338), (263041, 14338), (525185, 14338), (174002, 22541), (150453, 12298), (175027, 20492)]
private def lf_2 : List (Nat × Nat) := [(133805, 636242), (150197, 537930), (2701, 1029490), (150197, 537866), (696754, 24077), (150453, 13322), (174002, 22540), (150197, 603466), (133773, 898418), (264845, 767346), (150453, 537610), (655800, 14339), (141987, 643420), (10883, 1036668), (655800, 15875), (655800, 14338), (174755, 610652), (141955, 905596), (273027, 774524), (655776, 63503), (655776, 61454), (43659, 1003892), (655776, 65039), (655776, 63502), (174731, 872820), (305803, 741748), (524672, 522303), (524672, 520254), (524672, 523839), (524672, 523327), (524672, 522302), (663996, 6147)]
private def lf_3 : List (Nat × Nat) := [(166571, 618836), (166573, 595282), (133795, 651612), (133821, 529730), (2691, 1044860), (133821, 529666), (663996, 7683), (134077, 5122), (663996, 6146), (134077, 4098), (166573, 611666), (166563, 618844), (133821, 595266), (133763, 913788), (264835, 782716), (134077, 529410), (688560, 30735), (688560, 28686), (141995, 643412), (10891, 1036660), (688560, 32271), (688560, 30734), (141963, 905588), (273035, 774516)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30534

theorem PEqualNP.Outside.L_lib_30534 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 9], [9, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [9, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30534.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
