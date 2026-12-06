import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30486

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [17, 18], [19, 20], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [7, 8, 18], [7, 8], [8, 9, 20], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 11 ∧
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
  a.testBit 5 && b.testBit 11 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [7, 1, 0, 0, 0, 8, 2, 9, 3, 10, 4, 11, 12, 13, 14, 15, 5, 16, 17, 18, 19, 6]), (12, [20, 0, 0, 21, 22, 20, 20, 20, 20, 20, 23, 24, 0, 25, 26, 27, 28, 20, 29, 20, 30, 31]), (16, [32, 33, 34, 33, 33, 0, 0, 35, 36, 37, 38, 33, 39, 33, 33, 33, 0, 40, 41, 42, 43, 44]), (18, [45, 46, 47, 48, 49, 50, 50, 0, 0, 51, 52, 53, 54, 55, 56, 57, 58, 59, 0, 60, 61, 62]), (8, [63, 64, 65, 66, 67, 68, 68, 69, 0, 0, 0, 65, 70, 71, 72, 73, 74, 68, 75, 69, 76, 77]), (4, [78, 79, 80, 79, 0, 0, 81, 82, 83, 84, 85, 80, 86, 87, 88, 79, 0, 89, 90, 91, 92, 93]), (10, [0, 94, 95, 96, 97, 98, 98, 98, 98, 99, 0, 95, 100, 101, 102, 103, 104, 98, 105, 98, 106, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2762746, 6149), (529061, 2616666), (2237818, 1579653), (2762234, 6661), (668667, 2052), (2762746, 6148), (676859, 10244), (668667, 18436), (561829, 2583898), (2368890, 1710725), (2237818, 1841797), (3286522, 530949), (2762234, 1055237), (660449, 26630), (660473, 26630), (660465, 26630), (661473, 26630), (2762726, 6144), (668665, 18438), (676857, 10246), (693217, 26630), (725985, 26630), (922593, 26630), (1709025, 26630), (2757601, 26630), (2795498, 71701), (660453, 124954), (701419, 67604), (2270570, 1645205), (660197, 2223386), (2794986, 72213), (660453, 2223130)]
private def lf_1 : List (Nat × Nat) := [(2795498, 71700), (791269, 2354458), (660197, 2485530), (3319274, 596501), (2794986, 1120789), (660453, 2222106), (2664362, 464981), (401530, 2105093), (570283, 460884), (393336, 2129671), (393328, 2129671), (262240, 2129671), (2663850, 465493), (2499706, 6917), (529317, 518234), (405626, 2100997), (401528, 2121479), (409720, 2113287), (426080, 2129671), (458848, 2129671), (393312, 2129671), (3188138, 989781), (2663850, 1514069), (2498682, 7941), (2664106, 465237), (664058, 2104325), (570027, 461140), (655864, 2128903), (655856, 2128903), (131424, 2128903), (655840, 2128903), (668154, 2100229)]
private def lf_2 : List (Nat × Nat) := [(664056, 2120711), (672248, 2112519), (688608, 2128903), (721376, 2128903), (917984, 2128903), (1704416, 2128903), (2761210, 7173), (2795498, 6165), (725989, 59418), (701419, 2068), (594597, 2551130), (2270570, 1579669), (725733, 2157850), (2794986, 6677), (725989, 2157594), (2795498, 6164), (709611, 10260), (701419, 18452), (856805, 2288922), (725733, 2419994), (3319274, 530965), (2794986, 1055253), (725989, 2156570), (665594, 2103301), (570027, 462164), (657400, 2127879), (657392, 2127879), (656864, 2127879), (657376, 2127879), (669690, 2099205), (665592, 2119687), (673784, 2111495)]
private def lf_3 : List (Nat × Nat) := [(690144, 2127879), (722912, 2127879), (919520, 2127879), (1705952, 2127879)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30486

theorem PEqualNP.Outside.L_lib_30486 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [17, 18], [19, 20], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [7, 8, 18], [7, 8], [8, 9, 20], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30486.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
