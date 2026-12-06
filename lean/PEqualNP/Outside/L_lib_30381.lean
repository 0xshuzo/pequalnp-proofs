import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30381

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [8, 9, 18], [8, 9], [0, 1]]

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

private def br_0 : List (Nat × List Nat) := [(14, [1, 12, 0, 0, 13, 7, 14, 8, 12, 9, 12, 15, 16, 12, 0, 17, 18, 19, 12, 12]), (9, [0, 20, 21, 22, 23, 23, 23, 23, 2, 0, 0, 24, 25, 26, 27, 28, 29, 23, 30, 31]), (16, [32, 33, 34, 35, 36, 36, 36, 0, 0, 37, 38, 39, 40, 41, 42, 43, 0, 44, 3, 45]), (18, [46, 46, 47, 48, 4, 49, 50, 51, 0, 0, 52, 46, 46, 46, 46, 53, 54, 55, 0, 56]), (19, [0, 0, 57, 58, 59, 59, 59, 59, 59, 5, 59, 60, 61, 62, 63, 64, 65, 59, 66, 0]), (8, [67, 68, 69, 70, 71, 71, 71, 71, 0, 0, 0, 72, 73, 74, 75, 76, 77, 71, 78, 6]), (10, [0, 79, 80, 81, 82, 82, 82, 82, 82, 83, 0, 84, 85, 86, 87, 88, 89, 82, 83, 0]), (3, [90, 91, 90, 0, 0, 0, 92, 93, 91, 90, 91, 90, 90, 94, 91, 90, 95, 96, 90, 91]), (5, [97, 98, 99, 100, 101, 0, 0, 0, 98, 102, 98, 103, 104, 105, 98, 106, 107, 108, 109, 98]), (19, [0, 0, 57, 58, 59, 59, 59, 59, 59, 10, 59, 60, 61, 62, 63, 64, 65, 59, 66, 0]), (8, [110, 68, 69, 70, 71, 71, 71, 71, 0, 0, 0, 72, 73, 74, 75, 76, 77, 71, 78, 11]), (10, [0, 111, 80, 81, 82, 82, 82, 82, 82, 112, 0, 84, 85, 86, 113, 88, 89, 82, 112, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(133885, 812290), (607570, 432813), (133821, 877890), (135933, 814338), (133885, 816386), (648530, 400045), (133885, 877826), (746834, 301741), (101717, 418474), (131836, 818435), (131832, 818435), (131824, 818435), (133884, 816387), (135932, 814339), (140024, 810243), (109911, 410280), (164592, 818435), (197360, 818435), (151027, 262656), (101717, 942762), (84083, 262912), (73850, 262912), (65660, 818947), (65656, 818947), (65648, 818947), (100949, 943530), (85107, 262912), (75898, 262912), (77946, 262912), (73848, 810755), (82040, 262912), (98416, 818947)]
private def lf_1 : List (Nat × Nat) := [(232021, 812458), (608371, 262912), (132080, 292867), (66384, 426156), (66384, 393384), (66384, 393376), (132016, 327744), (66416, 393344), (132080, 818179), (66384, 426152), (132080, 327680), (66416, 393216), (132080, 817155), (656892, 293379), (656888, 293379), (656880, 293379), (658940, 291331), (660988, 289283), (665080, 285187), (640340, 408235), (689648, 293379), (722416, 293379), (150259, 787712), (150003, 787968), (139770, 787968), (131580, 818691), (131576, 818691), (131568, 818691), (141818, 787968), (143866, 787968), (139768, 810499), (147960, 787968)]
private def lf_2 : List (Nat × Nat) := [(164336, 818691), (197104, 818691), (150259, 262400), (624981, 419498), (132604, 293379), (132600, 293379), (132592, 293379), (674291, 263680), (134652, 291331), (136700, 289283), (140792, 285187), (116052, 408235), (165360, 293379), (198128, 293379), (673266, 301581), (166645, 812298), (166581, 877898), (607602, 432781), (673266, 309773), (166645, 877834), (607602, 432653), (2109, 944002), (166613, 812330), (60, 950147), (56, 950147), (48, 950147), (2621, 943490), (2108, 948099), (4156, 946051), (8248, 941955), (32816, 950147), (166613, 877866)]
private def lf_3 : List (Nat × Nat) := [(133693, 812418), (673234, 301613), (141819, 787968), (657917, 288258), (666107, 263680), (666107, 280064)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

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

private def g_s1 : Graph := extend g_0 14 0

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
  · exact good_sound (a := 101717) (b := 418474) sub' (by decide)
  · exact good_sound (a := 131836) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131832) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131824) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131824) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131824) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131824) (b := 818435) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 133884) (b := 816387) sub' (by decide)
  · exact good_sound (a := 135932) (b := 814339) sub' (by decide)
  · exact good_sound (a := 140024) (b := 810243) sub' (by decide)
  · exact good_sound (a := 109911) (b := 410280) sub' (by decide)
  · exact good_sound (a := 164592) (b := 818435) sub' (by decide)
  · exact good_sound (a := 197360) (b := 818435) sub' (by decide)
  · exact good_sound (a := 131824) (b := 818435) sub' (by decide)
  · exact good_sound (a := 151027) (b := 262656) sub' (by decide)
  · exact good_sound (a := 101717) (b := 942762) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_0 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_0 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 9 (extend g_0 14 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 607570) (b := 432813) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact good_sound (a := 133821) (b := 877890) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)
  · exact sound deg 4 9 _ sub' cert_3
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)
  · exact good_sound (a := 135933) (b := 814338) sub' (by decide)
  · exact good_sound (a := 133885) (b := 816386) sub' (by decide)
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 648530) (b := 400045) sub' (by decide)
  · exact good_sound (a := 133885) (b := 877826) sub' (by decide)
  · exact good_sound (a := 746834) (b := 301741) sub' (by decide)
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)
  · exact good_sound (a := 133885) (b := 812290) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30381

theorem PEqualNP.Outside.L_lib_30381 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30381.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
