import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30579

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7], [7, 8], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 11 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 12, 0, 0, 13, 2, 14, 3, 15, 4, 16, 12, 9, 12, 0, 17, 11, 18, 19, 20]), (19, [0, 0, 21, 22, 23, 24, 25, 26, 26, 26, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0]), (3, [35, 36, 37, 0, 0, 0, 38, 39, 40, 41, 42, 37, 43, 44, 36, 45, 46, 47, 48, 49]), (16, [50, 51, 52, 52, 52, 52, 0, 0, 53, 54, 55, 52, 56, 57, 51, 52, 0, 58, 59, 60]), (7, [61, 62, 63, 64, 65, 66, 67, 0, 0, 0, 68, 5, 69, 70, 71, 72, 73, 74, 75, 76]), (16, [50, 51, 52, 52, 52, 52, 0, 0, 53, 6, 55, 52, 56, 57, 51, 52, 0, 58, 59, 60]), (19, [0, 0, 77, 78, 79, 80, 81, 82, 82, 7, 82, 27, 83, 84, 85, 86, 87, 88, 82, 0]), (18, [89, 90, 91, 92, 93, 94, 95, 96, 96, 0, 0, 97, 98, 99, 100, 101, 102, 103, 0, 8]), (10, [0, 104, 105, 106, 107, 108, 109, 110, 110, 104, 0, 104, 111, 112, 113, 114, 115, 116, 110, 0]), (0, [0, 10, 117, 118, 119, 120, 121, 122, 122, 122, 123, 0, 0, 124, 125, 126, 127, 128, 129, 130]), (19, [0, 0, 131, 132, 133, 134, 135, 136, 136, 136, 136, 137, 137, 138, 139, 140, 141, 142, 143, 0]), (5, [144, 145, 146, 146, 146, 0, 0, 147, 148, 149, 150, 146, 151, 152, 145, 146, 0, 153, 154, 155])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5117, 26626), (70317, 978258), (70333, 945474), (4861, 814338), (5117, 551938), (70333, 978242), (4861, 945410), (5117, 814082), (5117, 550914), (526332, 30723), (526328, 30723), (526320, 30723), (526304, 30723), (526272, 30723), (526208, 30723), (21123, 1019260), (530428, 26627), (534524, 22531), (78507, 970068), (559040, 30723), (591744, 30723), (657280, 30723), (788352, 30723), (550882, 6157), (5109, 26634), (29667, 2060), (70325, 945482), (4749, 1011042), (4853, 814346), (812514, 6669), (5109, 551946), (550882, 6156)]
private def lf_1 : List (Nat × Nat) := [(21475, 10252), (70325, 978250), (70285, 945506), (4853, 945418), (5109, 814090), (5109, 550922), (542594, 104509), (37845, 92202), (21379, 100412), (37589, 879914), (804226, 105021), (37845, 617514), (542594, 104508), (21379, 108604), (37589, 1010986), (37845, 879658), (37845, 616490), (4349, 552450), (73898, 958293), (252, 556547), (248, 556547), (240, 556547), (224, 556547), (192, 556547), (599210, 432981), (77994, 954197), (8444, 548355), (82088, 966487), (32960, 556547), (65664, 982911), (131200, 556547), (861354, 170837)]
private def lf_2 : List (Nat × Nat) := [(598186, 434005), (787964, 31235), (787960, 31235), (787952, 31235), (787936, 31235), (787904, 129599), (787840, 129599), (792060, 27139), (796156, 23043), (837076, 80427), (820672, 96831), (853376, 31235), (918912, 129599), (266749, 552450), (525952, 522622), (262652, 556547), (262648, 556547), (262640, 556547), (262624, 556547), (262592, 654911), (262528, 654911), (21123, 493948), (266748, 552451), (270844, 548355), (311764, 605739), (295360, 622143), (328064, 556547), (393600, 654911), (791037, 28162), (263676, 31235), (263672, 31235), (263664, 31235)]
private def lf_3 : List (Nat × Nat) := [(263648, 31235), (263616, 129599), (263552, 129599), (267772, 27139), (271868, 23043), (312788, 80427), (296384, 96831), (329088, 31235), (394624, 129599), (1021, 30722), (1017, 30722), (1009, 30722), (993, 30722), (961, 30722), (897, 30722), (1921, 30722), (9213, 22530), (82601, 965974), (33729, 30722), (66433, 30722), (131969, 30722), (263041, 30722), (525185, 30722), (526332, 30722), (526328, 30722), (526320, 30722), (526304, 30722), (526272, 30722), (526208, 30722), (74411, 957780), (534524, 22530), (74411, 974164)]
private def lf_4 : List (Nat × Nat) := [(559040, 30722), (591744, 30722), (657280, 30722), (788352, 30722), (616322, 38973), (37845, 26666), (95107, 34876), (4781, 1011010), (37589, 814378), (877954, 39485), (37845, 551978), (616322, 38972), (86915, 43068), (37589, 945450), (37845, 814122), (37845, 550954)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 4 (extend g_0 14 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 9 (extend g_0 14 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 11 (extend g_0 14 16) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 5117) (b := 26626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 70317) (b := 978258) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 70333) (b := 945474) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 4861) (b := 814338) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_3
  · exact good_sound (a := 5117) (b := 551938) sub' (by decide)
  · exact good_sound (a := 5117) (b := 26626) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_4
  · exact good_sound (a := 5117) (b := 26626) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 70333) (b := 978242) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_5
  · exact good_sound (a := 4861) (b := 945410) sub' (by decide)
  · exact good_sound (a := 5117) (b := 814082) sub' (by decide)
  · exact good_sound (a := 5117) (b := 550914) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30579

theorem PEqualNP.Outside.L_lib_30579 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7], [7, 8], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30579.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
