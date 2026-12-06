import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30614

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [15, 16], [7, 8], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [6, 7, 16], [6, 7], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 17 ∧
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
  a.testBit 16 && b.testBit 17 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 10, 2, 10, 3, 10, 4, 0, 0, 0, 10, 11, 12, 10, 10, 10, 13, 10, 9, 10]), (18, [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 23, 24, 25, 26, 27, 19, 22, 0, 28]), (12, [29, 0, 0, 30, 31, 32, 33, 34, 35, 29, 29, 29, 0, 36, 37, 38, 33, 29, 29, 29]), (2, [39, 39, 0, 0, 0, 40, 41, 42, 43, 39, 39, 39, 39, 39, 44, 45, 41, 39, 39, 39]), (2, [46, 46, 0, 0, 0, 40, 5, 42, 47, 46, 46, 46, 46, 46, 44, 48, 42, 46, 46, 46]), (4, [49, 49, 49, 49, 0, 0, 0, 50, 51, 49, 49, 49, 49, 49, 49, 6, 50, 49, 49, 49]), (5, [52, 52, 52, 52, 52, 0, 53, 7, 54, 52, 52, 52, 52, 52, 52, 0, 0, 52, 52, 52]), (6, [55, 56, 57, 58, 59, 60, 0, 0, 0, 61, 62, 63, 64, 65, 66, 67, 68, 8, 69, 70]), (8, [71, 72, 73, 74, 75, 76, 77, 78, 0, 0, 79, 80, 81, 82, 83, 84, 77, 0, 85, 86]), (9, [87, 88, 89, 90, 91, 92, 93, 94, 95, 0, 0, 96, 97, 98, 99, 100, 93, 101, 0, 102])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(330581, 713898), (332629, 715946), (330581, 717994), (65664, 982911), (352938, 662869), (328532, 720043), (344744, 671063), (328528, 720047), (328352, 687455), (328512, 720063), (328320, 720255), (67799, 393984), (67799, 393728), (330580, 717995), (332628, 715947), (352936, 662871), (344736, 671071), (67775, 426816), (877226, 138581), (65748, 925185), (350889, 664918), (334673, 713902), (334497, 681310), (332609, 713918), (332417, 714110), (65748, 925441), (359081, 656726), (350881, 664926), (65724, 958273), (65744, 933383), (330405, 681306), (330565, 713914)]
private def lf_1 : List (Nat × Nat) := [(330373, 714106), (65744, 933639), (346789, 664922), (65712, 966471), (65728, 933383), (65728, 933639), (363141, 681306), (65728, 949791), (330389, 714090), (65728, 950047), (65728, 949823), (363157, 681322), (65728, 950079), (67653, 976826), (90218, 958357), (65604, 982971), (82024, 966551), (65616, 982959), (65632, 982943), (330309, 714170), (615530, 433045), (67652, 980923), (69700, 978875), (90216, 958359), (82016, 966559), (98368, 950207), (65600, 982975), (329797, 714682), (614506, 434069), (67909, 976570), (90474, 958101), (65860, 982715)]
private def lf_2 : List (Nat × Nat) := [(82280, 966295), (65872, 982703), (65888, 982687), (65856, 982719), (65920, 982655), (615786, 432789), (67908, 980667), (69956, 978619), (90472, 958103), (82272, 966303), (98624, 949951), (330053, 714426), (614762, 433813), (68437, 976042), (90794, 662869), (66388, 982187), (82600, 671063), (66384, 982191), (66208, 687455), (66368, 982207), (66176, 720255), (329943, 131840), (68436, 980139), (70484, 978091), (90792, 662871), (82592, 671071), (98944, 687455), (329943, 131584), (615082, 138581)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 2 1 (extend g_0 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 4 (extend g_0 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 9 (extend g_0 7 18) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact good_sound (a := 332629) (b := 715946) sub' (by decide)
  · exact good_sound (a := 330581) (b := 717994) sub' (by decide)
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact good_sound (a := 65664) (b := 982911) sub' (by decide)
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_4
  · exact good_sound (a := 330581) (b := 713898) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30614

theorem PEqualNP.Outside.L_lib_30614 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [15, 16], [7, 8], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [6, 7, 16], [6, 7], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30614.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
