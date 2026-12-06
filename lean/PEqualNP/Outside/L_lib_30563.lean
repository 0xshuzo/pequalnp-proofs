import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30563

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 16 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(20, [10, 1, 11, 2, 12, 3, 13, 7, 13, 0, 0, 14, 15, 8, 16, 17, 13, 18, 9, 13, 0, 19]), (10, [0, 0, 20, 21, 22, 23, 24, 25, 24, 25, 0, 26, 27, 28, 29, 30, 24, 31, 32, 24, 24, 33]), (13, [34, 34, 0, 0, 35, 36, 37, 34, 37, 34, 34, 34, 38, 0, 39, 40, 37, 41, 42, 37, 37, 43]), (3, [44, 44, 44, 0, 0, 0, 45, 44, 45, 44, 44, 44, 46, 47, 44, 48, 45, 4, 49, 45, 45, 50]), (13, [51, 51, 0, 0, 35, 5, 37, 51, 37, 51, 51, 51, 52, 0, 39, 40, 37, 53, 54, 37, 37, 55]), (18, [56, 57, 58, 59, 60, 61, 0, 0, 62, 63, 64, 65, 66, 67, 68, 69, 61, 6, 0, 70, 71, 72]), (4, [73, 73, 73, 74, 0, 75, 76, 73, 73, 73, 73, 73, 77, 78, 73, 79, 0, 0, 80, 81, 82, 83]), (18, [84, 85, 86, 87, 88, 89, 0, 0, 90, 91, 92, 93, 94, 95, 96, 97, 89, 89, 0, 98, 99, 100]), (1, [101, 0, 0, 102, 103, 104, 105, 106, 105, 106, 106, 101, 107, 0, 108, 109, 105, 110, 111, 105, 105, 112]), (5, [113, 114, 115, 116, 117, 0, 0, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 0, 129, 130, 131])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(272042, 1825109), (274091, 1818964), (282287, 1769808), (413375, 1638720), (276139, 1821012), (274091, 1823060), (298671, 1786192), (282287, 1802576), (282287, 1769792), (272042, 3922261), (2370219, 1819988), (263848, 1827158), (2378415, 1770832), (263840, 1827166), (2509503, 1639744), (1664, 2089342), (2372267, 1822036), (2370219, 1824084), (272040, 1818966), (280232, 1810774), (296616, 1794390), (394912, 1696094), (263808, 1827198), (2098816, 2089342), (11907, 2031992), (2378413, 1779026), (274083, 1769816), (2509501, 1647938), (16003, 2031992), (2394797, 1795410), (2378413, 1811794), (405155, 1638744)]
private def lf_1 : List (Nat × Nat) := [(274051, 1769848), (2109059, 2031992), (20111, 2031968), (2509493, 1647946), (24207, 2031968), (28303, 2031968), (52879, 2031968), (282255, 1769824), (2117263, 2031968), (11907, 2031968), (16003, 2031968), (2378413, 1779010), (274051, 1769824), (2109059, 2031968), (141258, 383029), (151517, 335906), (143307, 376884), (151511, 327720), (151503, 327728), (151519, 327712), (151263, 1376544), (1189322, 2480693), (2247645, 336930), (145355, 378932), (143307, 380980), (151519, 335904), (167887, 344112), (151503, 360496), (151263, 1900832), (151519, 1376288), (141258, 2480181), (20375, 458784)]
private def lf_2 : List (Nat × Nat) := [(20383, 458784), (2415285, 1779018), (20447, 458784), (24479, 458784), (28575, 458784), (53151, 458784), (2424479, 1638752), (544671, 458784), (1068959, 458784), (2117535, 458784), (1048960, 522303), (1048960, 516158), (1048960, 507964), (1048960, 458808), (1048960, 458800), (1048960, 458784), (2247381, 1385770), (1048960, 2620991), (1048960, 523327), (1048960, 522302), (1048960, 520254), (1048960, 516156), (1048960, 507960), (1048960, 491576), (2247381, 1910058), (2247637, 1385514), (1048960, 2620479), (3715, 2089340), (265899, 1827156), (2378413, 1770834), (265891, 1827164), (2509501, 1639746)]
private def lf_3 : List (Nat × Nat) := [(1666, 2089340), (7811, 2089340), (282283, 1810772), (298667, 1794388), (396963, 1696092), (265859, 1827196), (2100867, 2089340), (1311104, 260159), (151509, 73770), (1311104, 245820), (151511, 65576), (1311104, 196656), (20143, 2031936), (2247381, 1123626), (1311104, 2358847), (2247637, 74794), (153557, 75818), (151509, 77866), (151511, 73768), (167895, 81960), (151511, 98344), (151519, 65568), (1311104, 196640), (2247381, 1647914), (2247637, 1123370), (1311104, 2358335)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30563

theorem PEqualNP.Outside.L_lib_30563 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30563.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
