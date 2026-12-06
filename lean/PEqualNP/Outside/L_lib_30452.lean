import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30452

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 7], [7, 17], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 15 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(18, [0, 0, 11, 1, 12, 2, 12, 3, 12, 4, 12, 13, 14, 8, 15, 12, 9, 12, 0]), (13, [16, 16, 0, 0, 17, 18, 17, 16, 17, 16, 17, 16, 19, 0, 20, 17, 21, 17, 17]), (16, [22, 23, 24, 25, 0, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 0, 36, 37]), (5, [38, 39, 40, 41, 42, 0, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]), (5, [38, 39, 40, 41, 42, 0, 0, 0, 43, 5, 45, 46, 47, 48, 49, 50, 51, 52, 53]), (7, [54, 55, 56, 57, 58, 59, 60, 0, 0, 0, 61, 62, 63, 64, 65, 6, 66, 67, 68]), (8, [69, 70, 71, 72, 73, 74, 75, 76, 0, 0, 0, 77, 78, 79, 80, 81, 82, 83, 7]), (10, [0, 84, 85, 86, 87, 88, 89, 90, 90, 88, 0, 91, 92, 93, 94, 88, 95, 96, 0]), (1, [97, 0, 0, 98, 99, 100, 99, 97, 99, 97, 99, 97, 101, 0, 102, 99, 103, 99, 99]), (5, [104, 39, 105, 41, 10, 0, 0, 0, 106, 107, 108, 46, 47, 48, 109, 50, 51, 110, 111]), (16, [112, 112, 112, 112, 0, 0, 113, 112, 112, 112, 114, 112, 115, 116, 117, 35, 0, 118, 119])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(76459, 443732), (68271, 427344), (78507, 445780), (76459, 447828), (68271, 443728), (10883, 492920), (68269, 435538), (10915, 492888), (14979, 492920), (68269, 451922), (76451, 427352), (264096, 129039), (19381, 106506), (264096, 114700), (19383, 98312), (19125, 501066), (68239, 427376), (19125, 369930), (263584, 129551), (19381, 369674), (21429, 108554), (19381, 110602), (19383, 106504), (264096, 114696), (19383, 98304), (19125, 501002), (19381, 368650), (264064, 129087), (19413, 106538), (264064, 114748), (19415, 98344), (264064, 98352)]
private def lf_1 : List (Nat × Nat) := [(19157, 369962), (263552, 129599), (19413, 369706), (21461, 108586), (19413, 110634), (19415, 106536), (264064, 114744), (68575, 32800), (19415, 98336), (19157, 501034), (19413, 368682), (67759, 427856), (65710, 427856), (65708, 427856), (65704, 458583), (208, 392751), (160, 524127), (192, 392767), (337066, 187221), (67758, 427856), (69806, 427856), (73900, 427856), (82088, 427856), (65696, 458591), (131200, 392767), (336042, 188245), (68063, 296480), (66014, 296480), (66012, 296480), (66008, 296480), (464, 392751), (263808, 229744)]
private def lf_2 : List (Nat × Nat) := [(448, 392767), (384, 392767), (68062, 296480), (70110, 296480), (74204, 296480), (82392, 296480), (68271, 164176), (66000, 327215), (131456, 392767), (281045, 108074), (17876, 113195), (281047, 99880), (1488, 129583), (330207, 34336), (1472, 129599), (1408, 129599), (19924, 111147), (21972, 109099), (281047, 108072), (17872, 113199), (67024, 64047), (132480, 129599), (2691, 517500), (68267, 451924), (68269, 427346), (2723, 517468), (6787, 517500), (68269, 443730), (68259, 451932), (329680, 63535), (329680, 49196), (19159, 361760)]
private def lf_3 : List (Nat × Nat) := [(329168, 64047), (19415, 361504), (329680, 49192), (19159, 492832), (19415, 360480), (68495, 32816), (68559, 32816), (69519, 32816), (72591, 32816), (76687, 32816), (84879, 32816), (199567, 32816), (330639, 32816)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30452

theorem PEqualNP.Outside.L_lib_30452 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 7], [7, 17], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30452.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
