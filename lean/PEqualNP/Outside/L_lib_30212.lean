import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30212

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 4], [7, 12], [3, 9], [5, 10], [2, 8], [6, 11], [1, 7], [0, 2], [2, 3], [3, 5], [5, 6], [1, 6], [7, 13], [0, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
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
  a.testBit 1 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [0, 1, 0, 21, 21, 2, 21, 0, 21, 10, 21, 17, 19, 20]), (6, [22, 0, 23, 23, 23, 23, 0, 0, 23, 23, 23, 23, 24, 25]), (6, [26, 0, 27, 28, 28, 3, 0, 0, 28, 27, 28, 7, 29, 30]), (9, [31, 31, 31, 0, 32, 0, 4, 31, 32, 0, 6, 33, 34, 35]), (0, [0, 36, 0, 37, 0, 38, 5, 36, 39, 40, 41, 42, 43, 44]), (11, [45, 0, 46, 46, 46, 46, 0, 47, 46, 46, 46, 0, 48, 49]), (10, [50, 50, 50, 51, 51, 0, 0, 50, 51, 50, 0, 52, 53, 54]), (9, [31, 31, 31, 0, 32, 0, 8, 31, 32, 0, 9, 55, 34, 35]), (5, [56, 57, 56, 58, 58, 0, 0, 57, 58, 56, 58, 0, 59, 60]), (10, [50, 50, 50, 51, 51, 0, 0, 50, 51, 50, 0, 61, 53, 54]), (2, [62, 63, 0, 0, 64, 65, 11, 13, 64, 0, 14, 66, 67, 68]), (11, [69, 0, 12, 70, 70, 70, 0, 71, 70, 72, 70, 0, 73, 74]), (0, [0, 75, 0, 76, 0, 38, 46, 75, 77, 78, 79, 80, 81, 82]), (6, [83, 0, 84, 85, 85, 85, 0, 0, 85, 86, 85, 85, 87, 88]), (3, [89, 15, 90, 0, 91, 0, 92, 93, 91, 94, 0, 16, 95, 96]), (11, [97, 0, 98, 99, 99, 99, 0, 100, 99, 101, 98, 0, 102, 103]), (5, [104, 105, 106, 107, 107, 0, 0, 108, 107, 109, 106, 0, 110, 111]), (5, [112, 113, 114, 114, 114, 0, 0, 18, 114, 114, 114, 0, 115, 116]), (6, [117, 0, 118, 118, 118, 118, 0, 0, 118, 118, 118, 56, 119, 120]), (6, [121, 0, 122, 122, 122, 122, 0, 0, 122, 122, 122, 122, 29, 123]), (6, [124, 0, 125, 125, 125, 125, 0, 0, 125, 125, 125, 125, 29, 30])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(14887, 1496), (130, 3965), (130, 3964), (130, 16253), (130, 12157), (2726, 1369), (2210, 1884), (2727, 1368), (2726, 13657), (2726, 9561), (647, 3448), (226, 788), (2695, 1400), (4743, 3448), (8839, 3448), (131, 3964), (14379, 980), (14371, 2012), (14635, 724), (14883, 1500), (15395, 980), (2179, 1916), (4227, 3964), (8323, 3964), (710, 3385), (195, 3900), (12355, 4028), (710, 15673), (710, 11577), (1671, 2424), (743, 1304), (3719, 376)]
private def lf_1 : List (Nat × Nat) := [(5767, 2424), (9863, 2424), (14855, 1528), (679, 3416), (162, 3932), (711, 1336), (4775, 3416), (8871, 3416), (15879, 504), (746, 277), (12295, 4088), (746, 276), (14375, 2008), (14343, 2040), (746, 12565), (746, 8469), (198, 3385), (199, 3384), (12359, 4024), (199, 3896), (198, 15673), (198, 11577), (131, 3900), (1227, 2868), (1483, 2612), (14891, 468), (1219, 2876), (14339, 2044), (4227, 3900), (8323, 3900), (134, 3449), (2722, 1372)]
private def lf_2 : List (Nat × Nat) := [(134, 3448), (134, 3960), (134, 15737), (134, 11641), (742, 281), (738, 284), (743, 280), (15399, 984), (13383, 920), (1223, 792), (742, 12569), (742, 8473), (1222, 2361), (650, 3380), (1223, 2360), (13383, 3000), (1223, 2872), (1222, 14649), (1222, 10553), (1222, 313), (13351, 3032), (2698, 1332), (1223, 312), (13383, 952), (1223, 824), (1222, 12601), (1222, 8505), (2178, 1853), (12839, 3544), (2178, 1852), (2178, 14141), (2178, 10045)]
private def lf_3 : List (Nat × Nat) := [(2178, 1917), (2178, 1916), (2178, 14205), (2178, 10109), (4226, 3965), (4226, 3964), (4226, 12157), (8322, 3965), (8322, 3964)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 21 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 21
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30212

theorem PEqualNP.Outside.L_lib_30212 : let N : List (List ℕ) := [[2, 4], [7, 12], [3, 9], [5, 10], [2, 8], [6, 11], [1, 7], [0, 2], [2, 3], [3, 5], [5, 6], [1, 6], [7, 13], [0, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30212.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
