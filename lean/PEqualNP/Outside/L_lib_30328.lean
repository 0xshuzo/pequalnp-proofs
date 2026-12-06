import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30328

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 10, 0, 0, 11, 2, 10, 12, 13, 0, 14, 3, 15, 16, 9, 10]), (14, [0, 17, 18, 19, 20, 20, 0, 21, 22, 23, 24, 20, 20, 20, 0, 25]), (12, [26, 27, 28, 29, 0, 0, 30, 31, 32, 33, 34, 35, 0, 36, 37, 38]), (13, [39, 40, 41, 4, 42, 0, 0, 43, 44, 45, 46, 42, 6, 0, 47, 48]), (10, [49, 49, 49, 0, 0, 50, 49, 49, 51, 52, 0, 53, 54, 5, 55, 56]), (4, [57, 58, 59, 60, 0, 0, 61, 62, 63, 64, 65, 66, 67, 0, 68, 69]), (3, [70, 70, 70, 0, 7, 71, 70, 70, 72, 73, 74, 0, 0, 75, 76, 77]), (10, [78, 78, 78, 0, 0, 79, 78, 78, 80, 81, 0, 82, 82, 8, 83, 84]), (4, [57, 58, 59, 60, 0, 0, 85, 62, 63, 64, 65, 66, 67, 0, 68, 69]), (5, [86, 87, 88, 89, 90, 0, 0, 91, 92, 93, 94, 95, 96, 90, 0, 97])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(33346, 32189), (41554, 23981), (33474, 32061), (33602, 31933), (42578, 22957), (45650, 19885), (41538, 23997), (9429, 23082), (707, 31804), (707, 30776), (707, 30768), (835, 31932), (707, 32060), (9431, 23080), (707, 31800), (9429, 55850), (33378, 7565), (1269, 6666), (739, 7180), (1271, 6152), (37450, 28085), (867, 7308), (739, 7436), (1271, 6664), (739, 7176), (1271, 6144), (45642, 19893), (33378, 23949), (1269, 39434), (37482, 11669), (4333, 10770), (4843, 11284)]
private def lf_1 : List (Nat × Nat) := [(4335, 10256), (4971, 11412), (4843, 11540), (4335, 10768), (4335, 11280), (37482, 28053), (4333, 43538), (1223, 14360), (1255, 14360), (1479, 14360), (1735, 14360), (45658, 19877), (5351, 10264), (17607, 14360), (33991, 14360), (37482, 3477), (4333, 2578), (4843, 3092), (9415, 6168), (37466, 28069), (4971, 3220), (4843, 3348), (4335, 2576), (4335, 3088), (4335, 2064), (9415, 6160), (37482, 19861), (4333, 35346), (207, 14352), (239, 14352), (463, 14352), (719, 14352)]
private def lf_2 : List (Nat × Nat) := [(1231, 14352), (41546, 23989), (16591, 14352), (32975, 14352), (1223, 14352), (1255, 14352), (1479, 14352), (1735, 14352), (41562, 23973), (17607, 14352), (33991, 14352), (33370, 32165), (49730, 15805), (9429, 6698), (17091, 15420), (9431, 6184), (17091, 14384), (17219, 15548), (17091, 15676), (9431, 6696), (17091, 15416), (12511, 2080), (9431, 6176), (9429, 39466)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30328

theorem PEqualNP.Outside.L_lib_30328 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30328.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
