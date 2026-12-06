import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30596

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 5], [17, 18], [6, 19], [7, 8], [20, 21], [22, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6, 18], [5, 6], [6, 7], [8, 9, 21], [8, 9], [9, 10, 23], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 21 ∧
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
  a.testBit 14 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [0, 5, 1, 6, 2, 7, 3, 8, 4, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]), (12, [22, 0, 0, 23, 24, 25, 26, 27, 22, 28, 22, 22, 0, 29, 30, 31, 32, 33, 34, 35, 36, 22, 22, 22]), (16, [37, 38, 39, 0, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 39, 49, 0, 50, 51, 52, 53, 54, 55, 56]), (18, [57, 58, 59, 59, 59, 0, 0, 60, 61, 62, 63, 64, 65, 66, 59, 59, 67, 68, 0, 69, 70, 71, 72, 73]), (6, [74, 75, 76, 76, 76, 77, 0, 0, 0, 78, 79, 80, 81, 82, 76, 76, 83, 76, 84, 85, 86, 87, 88, 89])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4377941, 3678890), (4375894, 3670696), (4375902, 3670688), (4375934, 3146368), (4379989, 3680938), (4377941, 3682986), (4375894, 3678888), (1589928, 15187287), (4408662, 3703464), (4375894, 3736232), (4506974, 3801760), (4375902, 3932832), (4375934, 3670656), (4375934, 3146240), (5424638, 2097664), (9618942, 6291968), (5424638, 10486272), (1229564, 14687489), (4375894, 3676841), (1622700, 15080785), (4375902, 3676833), (1753788, 14687553), (4375934, 3152513), (5424638, 2103809), (4375894, 3685033), (1594025, 15181142), (1655468, 15113553), (1622700, 15146321), (1884860, 14818625), (1753788, 14949697), (4375934, 3676801), (4375934, 3152385)]
private def lf_1 : List (Nat × Nat) := [(116741, 16656378), (114694, 16647152), (81924, 16662523), (1690277, 15082842), (4310342, 4063920), (1165957, 15607162), (4310278, 4063984), (117253, 16655866), (115718, 16647152), (116740, 16660475), (118788, 16658427), (122884, 16647152), (114692, 16662523), (1821349, 14951770), (1952421, 14820698), (1690245, 15082874), (5358854, 3015408), (1196792, 14793991), (4311557, 12461562), (8505861, 8267258), (444445, 15729600), (442398, 15729600), (311324, 15729600), (1493653, 15213930), (4637982, 3146432), (444949, 16262634), (443422, 15729600), (444444, 15729600), (446492, 15729600), (450588, 15729600), (507932, 15729600), (442396, 15729600)]
private def lf_2 : List (Nat × Nat) := [(2017941, 14689642), (5686558, 2097856), (1065704, 15187223), (4637726, 11535296), (8832030, 7340992), (182397, 14680832), (180350, 14680832), (180316, 14680832), (180348, 14680832), (182869, 16262570), (181374, 14680832), (182396, 14680832), (184444, 14680832), (188540, 14680832), (245884, 14680832), (442492, 14680832), (704636, 14680832), (1231445, 15213994), (5785002, 2595413), (4375678, 10486528), (8569982, 6292224)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30596

theorem PEqualNP.Outside.L_lib_30596 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [17, 18], [6, 19], [7, 8], [20, 21], [22, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6, 18], [5, 6], [6, 7], [8, 9, 21], [8, 9], [9, 10, 23], [9, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30596.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
