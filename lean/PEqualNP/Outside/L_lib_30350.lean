import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30350

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 11, 1, 12, 2, 13, 0, 14, 15, 16, 17, 18, 10, 0, 19]), (8, [20, 0, 0, 21, 20, 22, 20, 23, 0, 24, 25, 26, 20, 22, 27]), (2, [28, 3, 0, 0, 0, 28, 6, 28, 28, 29, 30, 31, 7, 28, 8]), (12, [32, 4, 33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 0, 41, 5]), (14, [0, 0, 42, 43, 44, 45, 45, 46, 47, 48, 49, 50, 44, 45, 0]), (6, [0, 51, 52, 53, 54, 55, 0, 56, 57, 58, 59, 60, 54, 55, 0]), (12, [32, 61, 33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 0, 41, 62]), (4, [63, 64, 65, 66, 0, 0, 67, 68, 69, 70, 71, 72, 0, 73, 74]), (12, [32, 61, 33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 0, 41, 9]), (6, [0, 75, 52, 76, 77, 55, 0, 56, 57, 58, 59, 78, 77, 55, 0]), (4, [79, 80, 81, 82, 0, 0, 83, 84, 85, 86, 87, 88, 0, 89, 90])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4309, 11818), (4309, 10280), (4309, 8224), (4437, 11946), (4309, 12074), (4309, 11816), (4309, 11304), (4309, 10272), (4309, 28202), (4433, 10284), (21078, 10665), (21078, 8609), (4561, 10284), (21590, 11177), (21078, 11689), (21078, 10657), (20945, 10284), (21082, 8613), (21594, 9125), (21082, 9637), (21082, 10661), (4245, 28266), (4116, 28651), (4120, 26599), (4112, 28655), (4244, 28523), (4372, 28395), (4628, 28139), (5140, 27627), (6160, 26599), (12304, 20463), (20564, 12203)]
private def lf_1 : List (Nat × Nat) := [(4630, 26728), (20560, 12207), (4630, 24672), (20692, 12075), (20820, 11947), (5142, 27240), (4630, 27752), (4630, 26720), (20629, 11882), (4180, 12203), (4184, 10151), (4176, 12207), (20629, 8288), (4308, 12075), (4436, 11947), (4692, 11691), (5204, 11179), (6224, 10151), (4634, 25061), (21018, 8677), (149, 28266), (538, 29157), (20, 28651), (24, 30695), (16986, 12709), (148, 28523), (276, 28395), (532, 28139), (1044, 27627), (2064, 30695), (8208, 24559), (16922, 12773)]
private def lf_2 : List (Nat × Nat) := [(4698, 24997), (4184, 26535), (4176, 28591), (6224, 26535), (149, 32362), (534, 12320), (20, 32747), (24, 12320), (213, 12320), (148, 32619), (276, 32491), (532, 32235), (1044, 31723), (2064, 12320), (8341, 20074), (16533, 12320)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30350

theorem PEqualNP.Outside.L_lib_30350 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30350.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
