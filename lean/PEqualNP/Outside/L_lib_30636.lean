import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30636

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [15, 16], [5, 17], [6, 18], [7, 8], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [10, 1, 11, 6, 11, 0, 0, 12, 7, 13, 8, 11, 14, 9, 11, 15, 16, 0, 17, 18, 19, 20, 21]), (10, [0, 0, 22, 23, 22, 24, 25, 26, 27, 28, 0, 22, 2, 29, 22, 30, 31, 22, 32, 33, 34, 35, 36]), (12, [37, 0, 0, 38, 3, 39, 40, 41, 42, 43, 43, 44, 0, 45, 4, 46, 47, 5, 48, 49, 50, 51, 52]), (14, [53, 54, 55, 0, 0, 56, 57, 58, 59, 53, 53, 55, 53, 54, 0, 60, 61, 62, 63, 64, 65, 66, 67]), (2, [68, 69, 0, 0, 70, 71, 72, 73, 74, 68, 68, 75, 68, 69, 0, 76, 77, 78, 79, 80, 81, 82, 83]), (4, [84, 85, 86, 85, 0, 0, 87, 88, 89, 90, 91, 86, 92, 85, 86, 93, 94, 0, 95, 96, 97, 98, 99]), (13, [100, 100, 0, 0, 101, 102, 103, 104, 105, 100, 100, 106, 100, 0, 107, 108, 109, 110, 111, 112, 113, 114, 115]), (6, [116, 117, 118, 117, 118, 117, 0, 0, 0, 119, 120, 118, 121, 117, 118, 122, 123, 118, 117, 124, 125, 126, 127]), (21, [128, 129, 130, 129, 130, 129, 130, 129, 130, 0, 0, 130, 131, 129, 130, 132, 133, 130, 129, 129, 130, 0, 134]), (1, [135, 0, 0, 136, 137, 138, 139, 140, 141, 142, 142, 143, 135, 0, 144, 145, 146, 147, 148, 149, 150, 151, 152])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(567018, 153621), (571115, 149524), (4870805, 3517802), (4346389, 4042218), (567018, 153620), (603883, 182292), (571115, 215060), (5132949, 3255658), (4870677, 3517930), (5394965, 2993642), (6443541, 1945066), (567018, 4347925), (5026475, 3296596), (558824, 161814), (526048, 260126), (526016, 260126), (525952, 260126), (1050368, 260126), (1536, 260126), (567016, 153622), (558816, 227358), (591584, 194590), (788160, 260126), (525824, 260126), (1050112, 260126), (2098688, 260126), (4195840, 260126), (5633, 256030), (562921, 157718), (530145, 256030), (530113, 256030), (530049, 256030)]
private def lf_1 : List (Nat × Nat) := [(1054465, 256030), (5632, 256030), (165406, 6144), (571113, 149526), (562913, 223262), (595681, 190494), (792257, 256030), (529921, 256030), (1054209, 256030), (2102785, 256030), (4199937, 256030), (22021, 239642), (530161, 26630), (177691, 18436), (546533, 239642), (546501, 239642), (546437, 239642), (1070853, 239642), (579301, 206874), (612069, 174106), (530161, 157702), (808645, 239642), (546309, 239642), (1070597, 239642), (2119173, 239642), (4216325, 239642), (5637, 239642), (579321, 10246), (579305, 141334), (530149, 239642), (530117, 239642), (530053, 239642)]
private def lf_2 : List (Nat × Nat) := [(1054469, 239642), (177691, 2052), (562917, 206874), (595685, 174106), (579321, 141318), (792261, 239642), (529925, 239642), (1054213, 239642), (2102789, 239642), (4199941, 239642), (567018, 22549), (661217, 124958), (571115, 18452), (5116577, 3272030), (4739733, 3517802), (4854497, 3271966), (4215317, 4042218), (4854497, 125982), (567018, 22548), (603883, 51220), (571115, 83988), (5001877, 3255658), (4739605, 3517930), (5263893, 2993642), (6312469, 1945066), (567018, 4216853), (13827, 247836), (5018285, 3288402), (538339, 247836), (538307, 247836), (538243, 247836), (1062659, 247836)]
private def lf_3 : List (Nat × Nat) := [(169501, 10242), (5018285, 3304786), (571107, 215068), (603875, 182300), (5018301, 3288386), (800451, 247836), (538115, 247836), (1062403, 247836), (2110979, 247836), (4208131, 247836), (829098, 153685), (1201941, 370794), (833195, 149588), (4346453, 4042154), (5395221, 371818), (829098, 153684), (865963, 182356), (833195, 215124), (4870741, 3517866), (5395029, 2993578), (6443605, 1945002), (829098, 4347989), (829098, 3299669), (153109, 4041194), (833195, 3295572), (829098, 3299668), (865963, 3328340), (833195, 3361108), (829098, 7493973), (5635, 256028), (562923, 157716), (5018285, 3280210)]
private def lf_4 : List (Nat × Nat) := [(530147, 256028), (530115, 256028), (530051, 256028), (1054467, 256028), (1538, 260124), (562941, 2050), (5018285, 3296594), (562915, 223260), (595683, 190492), (5018301, 3280194), (792259, 256028), (529923, 256028), (1054211, 256028), (2102787, 256028), (4199939, 256028)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30636

theorem PEqualNP.Outside.L_lib_30636 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 17], [6, 18], [7, 8], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30636.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
