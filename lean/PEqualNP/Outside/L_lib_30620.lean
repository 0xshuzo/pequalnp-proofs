import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30620

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 15], [7, 16], [8, 17], [18, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 19], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 11 ∧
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
  a.testBit 8 && b.testBit 11 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [7, 1, 0, 0, 0, 8, 2, 9, 3, 10, 4, 11, 12, 13, 14, 15, 6, 16, 17, 18]), (12, [19, 0, 0, 20, 21, 22, 23, 24, 19, 19, 25, 26, 0, 27, 28, 29, 30, 31, 19, 32]), (4, [33, 34, 35, 34, 0, 0, 0, 36, 37, 38, 39, 35, 40, 41, 42, 43, 44, 45, 37, 46]), (16, [47, 48, 49, 48, 48, 48, 48, 0, 0, 50, 51, 48, 52, 48, 48, 48, 0, 53, 54, 55]), (9, [0, 56, 5, 57, 58, 59, 60, 61, 62, 0, 0, 63, 64, 65, 66, 67, 68, 69, 62, 70]), (12, [71, 0, 0, 72, 73, 74, 75, 76, 71, 71, 77, 78, 0, 79, 80, 81, 82, 83, 71, 84]), (6, [85, 86, 87, 86, 87, 86, 0, 0, 88, 89, 90, 87, 91, 92, 93, 86, 0, 94, 88, 95])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(272378, 6149), (337242, 170661), (337274, 137861), (271866, 6661), (275451, 2052), (272378, 6148), (283643, 10244), (275451, 18436), (337274, 170629), (271866, 137733), (534010, 268805), (271866, 530949), (267009, 26630), (267257, 26630), (267249, 26630), (267233, 26630), (267201, 26630), (267137, 26630), (268033, 26630), (272134, 6144), (275449, 18438), (283641, 10246), (299905, 26630), (332545, 26630), (398081, 26630), (791297, 26630), (272362, 6165), (267205, 26650), (275435, 2068), (337258, 137877), (271642, 203461), (271850, 6677)]
private def lf_1 : List (Nat × Nat) := [(267205, 27674), (272362, 6164), (283627, 10260), (275435, 18452), (337258, 170645), (337178, 137925), (271850, 137749), (267205, 551962), (305066, 71765), (267013, 125050), (308139, 67668), (304554, 72277), (267013, 126074), (305066, 71764), (304554, 203349), (529157, 388218), (267013, 650362), (271354, 7173), (263160, 31751), (263152, 31751), (263136, 31751), (263104, 31751), (263040, 31751), (262912, 31751), (267525, 256762), (275450, 3077), (271352, 23559), (279544, 15367), (295808, 31751), (328448, 31751), (393984, 31751), (787200, 31751)]
private def lf_2 : List (Nat × Nat) := [(267009, 27654), (267257, 27654), (267249, 27654), (267233, 27654), (267201, 27654), (267137, 27654), (263164, 7169), (263164, 6144), (275449, 19462), (283641, 11270), (299905, 27654), (332545, 27654), (398081, 27654), (791297, 27654), (305066, 6229), (332549, 59514), (308139, 2132), (271706, 203397), (304554, 6741), (332549, 60538), (305066, 6228), (316331, 10324), (308139, 18516), (304554, 137813), (332549, 584826)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30620

theorem PEqualNP.Outside.L_lib_30620 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 15], [7, 16], [8, 17], [18, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 19], [9, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30620.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
