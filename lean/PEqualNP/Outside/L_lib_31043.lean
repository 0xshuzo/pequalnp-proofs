import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31043

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 4], [0, 25], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [0, 2], [0, 26], [1, 27], [0, 28], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 29).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 29) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 29) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 29 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 29 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 17 && closed g a && closed g b &&
    (List.range 29).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 29) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 29) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [5, 0, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 5, 5, 5, 5, 5, 5, 5, 5, 1, 2, 19, 20]), (2, [0, 21, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 0, 44, 45, 46]), (25, [0, 47, 48, 49, 50, 51, 52, 53, 48, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 0, 0, 3, 70]), (26, [71, 0, 72, 73, 74, 75, 76, 77, 72, 78, 79, 80, 81, 82, 83, 84, 85, 71, 86, 87, 88, 89, 90, 91, 92, 72, 0, 0, 4]), (27, [0, 93, 94, 95, 96, 97, 98, 99, 94, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 94, 116, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(100663558, 33423369), (100663558, 33423609), (100663558, 33423593), (100663558, 33423561), (100663558, 33423497), (777, 536739958), (100663558, 33553929), (100663558, 33553417), (100663558, 33552393), (100663558, 33550345), (100663558, 33546249), (100663558, 33538057), (100663558, 33521673), (100663558, 33488905), (100663558, 436076553), (100663558, 301858825), (262, 536739849), (268, 33423603), (276, 536739849), (356, 536739849), (324, 536739899), (388, 536739899), (260, 536740091), (1796, 536740091), (1284, 536740091), (6404, 536740091), (4356, 536740091), (24836, 536740091), (16644, 536740091), (98564, 536740091), (65796, 536740091), (819, 33423364)]
private def lf_1 : List (Nat × Nat) := [(262404, 503447803), (1573124, 503447803), (1048836, 504234235), (6291716, 504234235), (4194564, 507379963), (25166084, 507379963), (16777476, 519962875), (67109126, 66977801), (402653446, 66977801), (268435718, 268304393), (33554694, 503185417), (33554692, 503185659), (33554700, 33423603), (33554708, 503185417), (33554788, 503185417), (33554756, 503185467), (33554820, 503185467), (33556228, 503185659), (33555716, 503185659), (33560836, 503185659), (33558788, 503185659), (33579268, 503185659), (33571076, 503185659), (33652996, 503185659), (33620228, 503185659), (819, 66977796), (33816836, 469893371), (35127556, 469893371), (34603268, 470679803), (39846148, 470679803), (37748996, 473825531), (58720516, 473825531)]
private def lf_2 : List (Nat × Nat) := [(50331908, 486408443), (301990150, 234749961), (436207878, 100532233), (100663556, 33423611), (100663564, 33423603), (436207878, 100532473), (436207878, 100532457), (100663620, 33423419), (100663684, 33423419), (100665092, 33423611), (100664580, 33423611), (100669700, 33423611), (100667652, 33423611), (100688132, 33423611), (100679940, 33423611), (100761860, 33423611), (100729092, 33423611), (100925700, 131323), (102236420, 131323), (101712132, 917755), (106955012, 917755), (104857860, 4063483), (125829380, 4063483), (117440772, 16646395), (167772422, 368967689), (167772420, 368967931), (234881292, 33423603), (167772436, 368967689), (167772516, 368967689), (234881348, 33423419), (234881412, 33423419), (234882820, 33423611)]
private def lf_3 : List (Nat × Nat) := [(234882308, 33423611), (234887428, 33423611), (234885380, 33423611), (234905860, 33423611), (234897668, 33423611), (234979588, 33423611), (234946820, 33423611), (819, 268304388), (235143428, 131323), (236454148, 131323), (235929860, 917755), (241172740, 917755), (239075588, 4063483), (260047108, 4063483), (251658500, 16646395), (234881284, 33423611)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (29, [])
      decide (v < 29 ∧ (g v).length < 3) && (List.range 29).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 29) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 29, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 29, w ≠ v → w ∉ g v →
      (∀ u < 29, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (29, []) = entry at hc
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
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 29, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31043

theorem PEqualNP.Outside.L_lib_31043 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 25], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [0, 2], [0, 26], [1, 27], [0, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31043.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
