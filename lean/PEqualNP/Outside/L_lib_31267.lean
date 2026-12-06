import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31267

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 12], [0, 1, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 21 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 37).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 37) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 37, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 37) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 37 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 37 ∧ st.testBit v = true}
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
  a.testBit 21 && b.testBit 22 && closed g a && closed g b &&
    (List.range 37).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 37, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 21 < 37) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 37) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 3, 1, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]), (21, [0, 27, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 0, 0, 2, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]), (26, [0, 59, 0, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 79, 79, 79, 0, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2101241, 137436852230), (2113529, 137434759174), (2109433, 137434763270), (2150393, 137434763270), (2134009, 137434787846), (2297849, 137434787846), (2232313, 137434886150), (2887673, 137434886150), (2625529, 137435279366), (3149817, 137435279366), (10489849, 137311023110), (52432889, 137311023110), (35655673, 137336188934), (69210105, 137336188934), (136318969, 132116486), (807407609, 132116486), (538972153, 534769670), (3223326713, 534769670), (2149584889, 2145382406), (12887003129, 2145382406), (8592035833, 8587833350), (51541708793, 8587833350), (34361839609, 34357637126), (68721577977, 34357637126), (2097158, 130027513), (4190218, 137434759173), (4190258, 137434759173), (4190242, 137434759197), (4190402, 137434759197), (4190338, 137434759293), (4190978, 137434759293), (4190722, 137434759677)]
private def lf_1 : List (Nat × Nat) := [(4193282, 137434759677), (4192258, 137434761213), (2101254, 130027513), (2121734, 130027513), (2113542, 130027513), (2195462, 130027513), (2162694, 130027513), (2490374, 130027513), (2359302, 130027513), (3670016, 137435283455), (3145728, 137435807743), (18874374, 12587001), (102760454, 12587001), (69206022, 62918649), (404750342, 130027513), (270532614, 130027513), (1612709894, 130027513), (1075838982, 130027513), (6444548102, 130027513), (4297064454, 130027513), (25771900934, 130027513), (17181966342, 130027513), (103081312262, 130027513), (68721573894, 130027513), (130019330, 137308934141), (2097155, 130027512), (2097155, 130027504), (2097155, 130027488), (2097155, 130027456), (2097155, 130027392), (2097155, 130027264), (2097155, 130027008)]
private def lf_2 : List (Nat × Nat) := [(2097155, 130026496), (2097155, 130025472), (130019328, 137308934143), (130015232, 137308938239), (130007040, 137308946431), (129990656, 137308962815), (129957888, 137308995583), (129892352, 137309061119), (129761280, 137309192191), (129499136, 137309454335), (128974848, 137309978623), (127926272, 137311027199), (2097155, 130023424), (532672514, 4198397), (398454786, 138416125), (1740632066, 138416125), (1203761154, 943722493), (6572470274, 943722493), (4424986626, 4164947965), (25899823106, 4164947965), (17309888514, 17049849853), (103209234434, 17049849853), (68849496066, 68589457405)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (37, [])
      decide (v < 37 ∧ (g v).length < 3) && (List.range 37).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 37) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 37, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 37, w ≠ v → w ∉ g v →
      (∀ u < 37, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 37, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (37, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 37, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31267

theorem PEqualNP.Outside.L_lib_31267 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 12], [0, 1, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31267.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
