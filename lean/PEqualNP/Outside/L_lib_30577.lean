import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30577

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 17], [7, 18], [8, 9], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 14, 0, 0, 15, 4, 16, 5, 17, 6, 18, 7, 14, 0, 19, 20, 21, 13, 22, 23]), (9, [0, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 32, 2, 33, 34, 35, 36, 37, 38, 39]), (19, [0, 0, 40, 40, 40, 40, 40, 40, 40, 41, 40, 42, 40, 3, 40, 40, 40, 40, 40, 0]), (1, [43, 0, 0, 44, 45, 46, 47, 48, 49, 43, 50, 43, 51, 0, 52, 53, 54, 55, 56, 57]), (16, [58, 59, 60, 60, 0, 0, 61, 62, 63, 58, 64, 58, 60, 59, 60, 60, 0, 65, 66, 67]), (17, [68, 69, 70, 70, 70, 70, 0, 0, 71, 68, 72, 68, 70, 69, 70, 70, 70, 0, 73, 74]), (7, [75, 76, 77, 77, 77, 77, 77, 0, 0, 0, 78, 79, 77, 76, 77, 77, 77, 77, 77, 80]), (0, [0, 8, 81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 0, 90, 91, 92, 93, 94, 95, 96]), (7, [97, 76, 77, 77, 77, 77, 77, 0, 0, 0, 78, 9, 77, 76, 77, 77, 77, 77, 77, 80]), (9, [0, 98, 99, 100, 101, 102, 103, 30, 104, 0, 0, 98, 10, 33, 105, 106, 107, 37, 108, 109]), (17, [110, 110, 111, 111, 111, 111, 0, 0, 112, 110, 113, 11, 111, 110, 111, 111, 111, 0, 114, 115]), (19, [0, 0, 40, 40, 40, 40, 40, 40, 40, 116, 40, 117, 40, 12, 40, 40, 40, 40, 40, 0]), (1, [118, 0, 0, 119, 120, 121, 122, 123, 124, 118, 125, 43, 126, 0, 127, 128, 129, 130, 131, 132]), (5, [133, 134, 135, 135, 135, 0, 0, 136, 137, 133, 138, 133, 135, 134, 135, 135, 135, 0, 139, 140])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(35581, 12290), (166573, 800082), (166589, 800066), (35581, 537858), (35581, 537602), (166573, 816466), (199341, 832850), (166573, 865618), (35581, 800002), (35581, 536578), (172714, 810325), (33532, 14339), (33528, 14339), (752, 14339), (736, 14339), (704, 14339), (640, 1047935), (768, 14339), (174762, 808277), (172712, 810327), (49912, 14339), (33520, 14339), (66288, 14339), (131712, 916863), (262784, 14339), (697002, 286037), (10755, 1037820), (525824, 14339), (560892, 12291), (2563, 1046012), (166571, 816468), (166573, 791890)]
private def lf_1 : List (Nat × Nat) := [(133795, 914780), (166589, 791874), (2691, 1045884), (35581, 529666), (35581, 529410), (35581, 4098), (166573, 808274), (166563, 882012), (199331, 849244), (133763, 914812), (35581, 791810), (35581, 528386), (68109, 931298), (19189, 110602), (10979, 118796), (150197, 898378), (101005, 931170), (19189, 636170), (19189, 635914), (232077, 800098), (19189, 898314), (19189, 634890), (166461, 537986), (19157, 241706), (10883, 249916), (19157, 767274), (19157, 767018), (19157, 1029418), (19157, 765994), (534018, 514301), (281429, 241834), (10755, 512252)]
private def lf_2 : List (Nat × Nat) := [(281429, 767146), (534018, 514300), (281429, 766122), (33533, 14338), (33529, 14338), (753, 14338), (737, 14338), (705, 14338), (641, 1047934), (769, 14338), (513, 1048062), (1537, 14338), (172713, 808278), (49913, 14338), (33521, 14338), (66289, 14338), (131713, 916862), (262785, 14338), (524801, 14338), (536066, 512253), (10754, 1037821), (33532, 14338), (33528, 14338), (752, 14338), (736, 14338), (704, 14338), (768, 522494), (49912, 14338), (33520, 14338), (66288, 14338), (262784, 14338), (535042, 513533)]
private def lf_3 : List (Nat × Nat) := [(172587, 284884), (10755, 249916), (172843, 284884), (173611, 284884), (434987, 22740), (696875, 284884), (525824, 522494), (172715, 810324), (515, 1048060), (164523, 818516), (723, 251948), (131747, 916828), (707, 251964), (643, 1047932), (771, 514300), (1539, 514300), (166461, 4098), (17107, 235564), (33491, 219180), (66259, 186412), (131715, 916860), (262787, 251964), (524803, 514300), (35373, 931266), (19157, 110634), (141955, 118844), (35517, 931138), (19157, 636202), (19157, 635946), (19157, 898346), (19157, 634922)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 4 1 (extend g_0 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_0 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 6 (extend g_0 13 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 8 (extend g_s1 0 1) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 6 8 _ sub' cert_4
  · exact good_sound (a := 33533) (b := 14338) sub' (by decide)
  · exact good_sound (a := 33529) (b := 14338) sub' (by decide)
  · exact good_sound (a := 753) (b := 14338) sub' (by decide)
  · exact good_sound (a := 737) (b := 14338) sub' (by decide)
  · exact good_sound (a := 705) (b := 14338) sub' (by decide)
  · exact good_sound (a := 641) (b := 1047934) sub' (by decide)
  · exact good_sound (a := 769) (b := 14338) sub' (by decide)
  · exact good_sound (a := 513) (b := 1048062) sub' (by decide)
  · exact good_sound (a := 1537) (b := 14338) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172713) (b := 808278) sub' (by decide)
  · exact good_sound (a := 49913) (b := 14338) sub' (by decide)
  · exact good_sound (a := 33521) (b := 14338) sub' (by decide)
  · exact good_sound (a := 66289) (b := 14338) sub' (by decide)
  · exact good_sound (a := 131713) (b := 916862) sub' (by decide)
  · exact good_sound (a := 262785) (b := 14338) sub' (by decide)
  · exact good_sound (a := 524801) (b := 14338) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 13 (extend g_0 13 17) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 35581) (b := 12290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 166573) (b := 800082) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 166589) (b := 800066) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact good_sound (a := 35581) (b := 537858) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_3
  · exact good_sound (a := 35581) (b := 537602) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 35581) (b := 12290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 166573) (b := 816466) sub' (by decide)
  · exact good_sound (a := 199341) (b := 832850) sub' (by decide)
  · exact good_sound (a := 166573) (b := 865618) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_5
  · exact good_sound (a := 35581) (b := 800002) sub' (by decide)
  · exact good_sound (a := 35581) (b := 536578) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30577

theorem PEqualNP.Outside.L_lib_30577 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 17], [7, 18], [8, 9], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30577.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
