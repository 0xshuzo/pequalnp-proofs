import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30444

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 18 ∧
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
  a.testBit 4 && b.testBit 18 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 14, 7, 15, 8, 16, 9, 16, 17, 18, 19, 12, 13, 20, 21, 16, 16]), (9, [0, 22, 23, 24, 25, 25, 25, 25, 2, 0, 0, 26, 27, 28, 29, 30, 31, 25, 32, 33]), (16, [34, 35, 36, 37, 38, 38, 38, 0, 0, 39, 40, 34, 41, 42, 43, 44, 0, 45, 3, 46]), (18, [47, 47, 48, 49, 4, 50, 51, 52, 0, 0, 53, 47, 47, 54, 55, 56, 57, 58, 0, 59]), (19, [0, 0, 60, 61, 62, 62, 62, 62, 62, 5, 62, 63, 64, 65, 66, 67, 68, 62, 69, 0]), (8, [70, 71, 72, 73, 74, 74, 74, 74, 0, 0, 0, 70, 75, 76, 77, 78, 79, 74, 80, 6]), (10, [0, 81, 82, 83, 84, 84, 84, 84, 84, 85, 0, 86, 87, 88, 89, 90, 91, 84, 85, 0]), (14, [92, 93, 92, 92, 0, 0, 94, 95, 93, 92, 93, 92, 92, 92, 0, 96, 97, 98, 92, 93]), (15, [99, 100, 101, 102, 103, 103, 0, 0, 100, 104, 100, 105, 106, 107, 108, 0, 109, 110, 111, 100]), (19, [0, 0, 60, 61, 62, 62, 62, 62, 62, 10, 62, 63, 64, 65, 66, 67, 68, 62, 69, 0]), (8, [112, 71, 72, 73, 74, 74, 74, 74, 0, 0, 0, 113, 114, 76, 77, 78, 79, 74, 80, 11]), (10, [0, 115, 82, 83, 84, 84, 84, 84, 84, 116, 0, 86, 87, 88, 89, 90, 91, 84, 116, 0]), (3, [117, 118, 117, 0, 0, 119, 120, 121, 118, 117, 118, 117, 117, 117, 0, 122, 123, 124, 117, 118]), (5, [125, 126, 127, 128, 129, 0, 0, 130, 126, 131, 126, 132, 133, 134, 135, 0, 136, 137, 138, 126])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(591186, 457389), (166589, 853314), (133885, 787714), (135933, 789762), (133885, 791810), (599378, 449197), (133885, 853250), (722258, 326317), (77141, 443050), (131836, 793859), (131832, 793859), (131824, 793859), (133884, 791811), (135932, 789763), (140016, 793859), (148208, 793859), (164592, 793859), (197360, 793859), (134643, 262656), (77141, 967338), (67699, 262912), (65658, 262912), (65660, 794371), (65656, 794371), (65648, 794371), (76373, 968106), (68723, 262912), (69747, 262912), (73840, 794371), (82032, 794371), (98416, 794371), (207445, 837034)]
private def lf_1 : List (Nat × Nat) := [(591987, 262912), (132080, 268291), (66384, 450732), (66384, 442536), (66384, 426144), (164784, 327744), (66416, 393344), (132080, 793603), (66384, 450728), (66384, 442528), (66416, 426112), (132080, 327680), (66416, 393216), (132080, 792579), (656892, 268803), (656888, 268803), (656880, 268803), (658940, 266755), (660988, 264707), (665072, 268803), (673264, 268803), (689648, 268803), (722416, 268803), (133875, 787712), (133619, 787968), (131578, 787968), (131580, 794115), (131576, 794115), (131568, 794115), (135667, 787968), (139760, 794115), (147952, 794115)]
private def lf_2 : List (Nat × Nat) := [(164336, 794115), (197104, 794115), (133875, 262400), (600405, 444074), (132604, 268803), (132600, 268803), (132592, 268803), (657907, 263680), (134652, 266755), (136700, 264707), (140784, 268803), (148976, 268803), (165360, 268803), (198128, 268803), (656882, 293389), (142069, 804106), (174773, 869706), (591218, 424589), (591218, 457357), (142069, 869642), (591218, 424461), (34877, 919426), (142037, 836906), (32828, 925571), (32824, 925571), (32816, 925571), (35389, 918914), (34876, 923523), (36924, 921475), (41008, 925571), (49200, 925571), (142037, 902442)]
private def lf_3 : List (Nat × Nat) := [(166461, 787842), (656850, 326189), (133627, 787968), (133626, 787968), (135674, 787968), (657917, 263682), (657915, 263680), (673266, 277005), (142069, 787722), (607570, 441005), (174773, 853322), (607602, 408205), (607602, 440973), (142069, 853258), (607602, 408077), (2109, 1017794), (142037, 804138), (60, 1023939), (56, 1023939), (48, 1023939), (133821, 886082), (2621, 1017282), (2108, 1021891), (4156, 1019843), (8240, 1023939), (16432, 1023939), (142037, 869674), (133693, 886210), (689618, 293421)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 9 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 77141) (b := 443050) sub' (by decide)
  · exact good_sound (a := 131836) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131832) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131824) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131824) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131824) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131824) (b := 793859) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 133884) (b := 791811) sub' (by decide)
  · exact good_sound (a := 135932) (b := 789763) sub' (by decide)
  · exact good_sound (a := 140016) (b := 793859) sub' (by decide)
  · exact good_sound (a := 148208) (b := 793859) sub' (by decide)
  · exact good_sound (a := 164592) (b := 793859) sub' (by decide)
  · exact good_sound (a := 197360) (b := 793859) sub' (by decide)
  · exact good_sound (a := 131824) (b := 793859) sub' (by decide)
  · exact good_sound (a := 134643) (b := 262656) sub' (by decide)
  · exact good_sound (a := 77141) (b := 967338) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_0 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_0 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 9 (extend g_0 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 12 (extend g_0 1 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 13 (extend g_0 1 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 591186) (b := 457389) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact good_sound (a := 166589) (b := 853314) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact good_sound (a := 133885) (b := 787714) sub' (by decide)
  · exact sound deg 4 9 _ sub' cert_3
  · exact good_sound (a := 133885) (b := 787714) sub' (by decide)
  · exact good_sound (a := 135933) (b := 789762) sub' (by decide)
  · exact good_sound (a := 133885) (b := 791810) sub' (by decide)
  · exact good_sound (a := 599378) (b := 449197) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_4
  · exact sound deg 2 13 _ sub' cert_5
  · exact good_sound (a := 133885) (b := 853250) sub' (by decide)
  · exact good_sound (a := 722258) (b := 326317) sub' (by decide)
  · exact good_sound (a := 133885) (b := 787714) sub' (by decide)
  · exact good_sound (a := 133885) (b := 787714) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30444

theorem PEqualNP.Outside.L_lib_30444 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30444.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
