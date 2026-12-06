import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30625

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9], [4, 10], [5, 11], [6, 12], [7, 13], [8, 14], [0, 15], [10, 16], [11, 17], [12, 18], [13, 19], [14, 20], [15, 21], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [7, 8, 0, 0, 9, 10, 11, 12, 13, 0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]), (3, [26, 27, 26, 0, 0, 28, 29, 30, 31, 32, 0, 2, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]), (4, [44, 45, 44, 44, 0, 0, 46, 47, 48, 49, 50, 0, 3, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]), (5, [61, 62, 61, 61, 61, 0, 0, 63, 64, 65, 66, 67, 0, 4, 68, 69, 70, 71, 72, 73, 74, 75, 76]), (6, [77, 78, 77, 77, 77, 77, 0, 0, 79, 80, 81, 82, 83, 0, 5, 84, 85, 86, 87, 88, 89, 90, 91]), (7, [92, 93, 92, 92, 92, 92, 92, 0, 0, 94, 95, 96, 97, 98, 0, 6, 99, 100, 101, 102, 103, 104, 105]), (8, [0, 106, 107, 108, 109, 110, 111, 112, 0, 113, 114, 115, 116, 117, 118, 0, 119, 120, 121, 122, 123, 124, 125])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5, 8322554), (65025, 6), (501, 8322058), (485, 8322074), (453, 8322106), (389, 8322170), (261, 8322298), (63493, 8258570), (61445, 8260634), (57349, 8264762), (49157, 8273018), (32773, 8289530), (65025, 8323078), (65025, 8257542), (8126469, 132106), (7864325, 396314), (7340037, 924730), (6291461, 1981562), (4194309, 4095226), (13, 8190450), (65029, 10), (493, 8189970), (461, 8190002), (397, 8190066), (269, 8190194), (64517, 8323594), (61453, 8128530), (57357, 8132658), (49165, 8140914), (32781, 8157426), (65029, 8323082), (65029, 8257546)]
private def lf_1 : List (Nat × Nat) := [(65029, 8126474), (7864333, 264210), (7340045, 792626), (6291469, 1849458), (4194317, 3963122), (29, 7926242), (64525, 18), (477, 7925794), (413, 7925858), (285, 7925986), (64525, 8323602), (63501, 8258578), (57373, 7868450), (49181, 7876706), (32797, 7893218), (64525, 8323090), (64525, 8257554), (64525, 8126482), (64525, 7864338), (7340061, 528418), (6291485, 1585250), (4194333, 3698914), (61, 7397826), (63517, 34), (445, 7397442), (317, 7397570), (63517, 8324642), (63517, 8258594), (61469, 8128546), (49213, 7348290), (32829, 7364802), (63517, 8323106)]
private def lf_2 : List (Nat × Nat) := [(63517, 8257570), (63517, 8126498), (63517, 7864354), (63517, 7340066), (6291517, 1056834), (4194365, 3170498), (125, 6340994), (61501, 66), (381, 6340738), (61501, 8326722), (61501, 8260674), (61501, 8128578), (57405, 7868482), (32893, 6307970), (61501, 8323138), (61501, 8257602), (61501, 8126530), (61501, 7864386), (61501, 7340098), (61501, 6291522), (4194429, 2113666), (253, 4227330), (57469, 130), (57469, 8330882), (57469, 8264834), (57469, 8132738), (57469, 7868546), (49277, 7348354), (57469, 8323202), (57469, 8257666), (57469, 8126594), (57469, 7864450)]
private def lf_3 : List (Nat × Nat) := [(57469, 7340162), (57469, 6291586), (57469, 4194434), (33021, 258), (65025, 510), (65029, 506), (64525, 498), (63517, 482), (61501, 450), (57469, 386), (33021, 8355586), (33021, 8289538), (33021, 8157442), (33021, 7893250), (33021, 7364866), (33021, 6308098), (33021, 8323330), (33021, 8257794), (33021, 8126722), (33021, 7864578), (33021, 7340290), (33021, 6291714), (33021, 4194562)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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

private def g_s1 : Graph := extend g_0 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 3 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13) (b := 8190450) sub' (by decide)
  · exact good_sound (a := 65029) (b := 10) sub' (by decide)
  · exact good_sound (a := 13) (b := 8190450) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 493) (b := 8189970) sub' (by decide)
  · exact good_sound (a := 461) (b := 8190002) sub' (by decide)
  · exact good_sound (a := 397) (b := 8190066) sub' (by decide)
  · exact good_sound (a := 269) (b := 8190194) sub' (by decide)
  · exact good_sound (a := 64517) (b := 8323594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 61453) (b := 8128530) sub' (by decide)
  · exact good_sound (a := 57357) (b := 8132658) sub' (by decide)
  · exact good_sound (a := 49165) (b := 8140914) sub' (by decide)
  · exact good_sound (a := 32781) (b := 8157426) sub' (by decide)
  · exact good_sound (a := 65029) (b := 8323082) sub' (by decide)
  · exact good_sound (a := 65029) (b := 8257546) sub' (by decide)
  · exact good_sound (a := 65029) (b := 8126474) sub' (by decide)
  · exact good_sound (a := 7864333) (b := 264210) sub' (by decide)
  · exact good_sound (a := 7340045) (b := 792626) sub' (by decide)
  · exact good_sound (a := 6291469) (b := 1849458) sub' (by decide)
  · exact good_sound (a := 4194317) (b := 3963122) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 8322554) sub' (by decide)
  · exact good_sound (a := 65025) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 501) (b := 8322058) sub' (by decide)
  · exact good_sound (a := 485) (b := 8322074) sub' (by decide)
  · exact good_sound (a := 453) (b := 8322106) sub' (by decide)
  · exact good_sound (a := 389) (b := 8322170) sub' (by decide)
  · exact good_sound (a := 261) (b := 8322298) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 63493) (b := 8258570) sub' (by decide)
  · exact good_sound (a := 61445) (b := 8260634) sub' (by decide)
  · exact good_sound (a := 57349) (b := 8264762) sub' (by decide)
  · exact good_sound (a := 49157) (b := 8273018) sub' (by decide)
  · exact good_sound (a := 32773) (b := 8289530) sub' (by decide)
  · exact good_sound (a := 65025) (b := 8323078) sub' (by decide)
  · exact good_sound (a := 65025) (b := 8257542) sub' (by decide)
  · exact good_sound (a := 8126469) (b := 132106) sub' (by decide)
  · exact good_sound (a := 7864325) (b := 396314) sub' (by decide)
  · exact good_sound (a := 7340037) (b := 924730) sub' (by decide)
  · exact good_sound (a := 6291461) (b := 1981562) sub' (by decide)
  · exact good_sound (a := 4194309) (b := 4095226) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30625

theorem PEqualNP.Outside.L_lib_30625 : let N : List (List ℕ) := [[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9], [4, 10], [5, 11], [6, 12], [7, 13], [8, 14], [0, 15], [10, 16], [11, 17], [12, 18], [13, 19], [14, 20], [15, 21], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30625.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
