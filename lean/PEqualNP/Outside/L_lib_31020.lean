import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31020

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 23], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [0, 22], [0, 1, 23], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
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
  a.testBit 0 && b.testBit 7 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [12, 12, 12, 1, 12, 3, 0, 0, 0, 13, 5, 14, 6, 15, 7, 16, 8, 17, 9, 18, 10, 19, 11, 20]), (2, [21, 22, 0, 0, 0, 23, 2, 24, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 31, 24, 24]), (4, [32, 32, 32, 33, 0, 0, 0, 34, 34, 35, 34, 36, 34, 37, 34, 38, 34, 39, 34, 40, 34, 41, 34, 34]), (4, [32, 32, 32, 4, 0, 0, 0, 34, 34, 35, 34, 36, 34, 37, 34, 38, 34, 39, 34, 40, 34, 41, 34, 34]), (2, [21, 22, 0, 0, 0, 42, 42, 43, 43, 25, 43, 26, 43, 27, 43, 28, 43, 29, 43, 30, 43, 31, 43, 43]), (8, [44, 44, 44, 45, 44, 46, 44, 47, 0, 0, 0, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]), (10, [61, 61, 61, 62, 61, 63, 61, 64, 64, 64, 0, 0, 0, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]), (12, [76, 76, 76, 77, 76, 78, 76, 79, 79, 79, 79, 79, 0, 0, 0, 80, 81, 82, 83, 84, 85, 86, 87, 88]), (14, [89, 89, 89, 90, 89, 91, 89, 92, 92, 92, 92, 92, 92, 92, 0, 0, 0, 93, 94, 95, 96, 97, 98, 99]), (16, [100, 100, 100, 101, 100, 102, 100, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 0, 0, 104, 105, 106, 107, 108]), (18, [109, 109, 109, 110, 109, 111, 109, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 0, 0, 0, 113, 114, 115]), (20, [116, 116, 116, 117, 116, 118, 116, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 0, 0, 0, 120])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(87, 16777128), (2796119, 13981096), (2795607, 13981608), (2793559, 13983656), (2785367, 13991848), (2752599, 14024616), (2621527, 14155688), (2097239, 14679976), (8388693, 8388522), (5, 16777210), (7, 16777208), (91, 16777124), (91, 16777092), (2796039, 13981176), (2795527, 13981688), (2793479, 13983736), (2785287, 13991928), (2752519, 14024696), (2621447, 14155768), (2097159, 14680056), (23, 16777192), (27, 16777156), (107, 16777108), (2796055, 13981160), (2795543, 13981672), (2793495, 13983720), (2785303, 13991912), (2752535, 14024680), (2621463, 14155752), (2097175, 14680040), (103, 16777112), (27, 16777092)]
private def lf_1 : List (Nat × Nat) := [(343, 16776872), (3144791, 424), (3144799, 416), (3144831, 384), (2795863, 13981352), (2796631, 13980072), (2793815, 13983400), (2800727, 13975976), (2785623, 13991592), (2817111, 13959592), (2752855, 14024360), (2882647, 13894056), (2621783, 14155432), (3144791, 13631912), (2097495, 14679720), (3144791, 12583336), (3144791, 8389032), (1367, 16775848), (3141719, 1960), (3141727, 1952), (3141759, 1920), (2794839, 13982376), (2797655, 13977512), (2786647, 13990568), (2814039, 13961128), (2753879, 14023336), (2879575, 13895592), (2622807, 14154408), (3141719, 13633448), (2098519, 14678696), (3141719, 12584872), (3141719, 8390568)]
private def lf_2 : List (Nat × Nat) := [(5463, 16771752), (3129431, 8104), (3129439, 8096), (3129471, 8064), (2790743, 13986472), (2801751, 13967272), (2757975, 14019240), (2867287, 13901736), (2626903, 14150312), (3129431, 13639592), (2102615, 14674600), (3129431, 12591016), (3129431, 8396712), (21847, 16755368), (3080279, 32680), (3080287, 32672), (3080319, 32640), (2774359, 14002856), (2818135, 13926312), (2643287, 14133928), (3080279, 13664168), (2118999, 14658216), (3080279, 12615592), (3080279, 8421288), (87383, 16689832), (2883671, 130984), (2883679, 130976), (2883711, 130944), (2708823, 14068392), (2883671, 13762472), (2184535, 14592680), (2883671, 12713896)]
private def lf_3 : List (Nat × Nat) := [(2883671, 8519592), (349527, 16427688), (3145815, 524200), (3145823, 524192), (3145855, 524160), (2446679, 14330536), (3145815, 13107112), (3145815, 8912808), (1398103, 15379112), (4194391, 2097064), (4194399, 2097056), (4194431, 2097024), (4194391, 10485672)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31020

theorem PEqualNP.Outside.L_lib_31020 : let N : List (List ℕ) := [[1, 2, 23], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [0, 22], [0, 1, 23], [2, 3]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31020.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
