import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30387

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [14, 0, 0, 15, 1, 16, 2, 17, 9, 18, 12, 19, 0, 20, 21, 22, 23, 24, 13]), (15, [25, 26, 27, 0, 0, 28, 26, 29, 26, 30, 26, 31, 27, 32, 27, 0, 33, 34, 26]), (16, [3, 35, 4, 35, 0, 0, 36, 6, 37, 7, 38, 39, 35, 35, 40, 41, 0, 8, 42]), (9, [0, 43, 44, 43, 45, 46, 47, 47, 47, 0, 0, 48, 49, 43, 50, 51, 43, 52, 53]), (13, [54, 54, 0, 0, 55, 56, 54, 54, 54, 54, 57, 54, 58, 0, 59, 60, 5, 61, 62]), (3, [63, 64, 65, 0, 0, 66, 67, 68, 69, 70, 71, 72, 65, 64, 65, 65, 0, 73, 74]), (5, [75, 76, 77, 76, 77, 0, 0, 0, 78, 79, 80, 81, 77, 76, 77, 77, 76, 82, 83]), (17, [84, 85, 86, 85, 87, 88, 89, 89, 0, 0, 90, 91, 92, 85, 93, 94, 85, 0, 95]), (7, [96, 97, 98, 97, 99, 100, 101, 0, 0, 102, 103, 104, 105, 97, 106, 107, 97, 0, 108]), (6, [109, 110, 111, 112, 113, 114, 0, 0, 0, 115, 116, 117, 10, 118, 119, 120, 121, 122, 123]), (9, [0, 124, 125, 126, 127, 128, 129, 129, 11, 0, 0, 130, 43, 131, 132, 133, 134, 129, 135]), (17, [136, 137, 138, 139, 140, 141, 142, 142, 0, 0, 143, 144, 145, 146, 147, 148, 149, 0, 150]), (9, [0, 151, 152, 153, 154, 155, 156, 156, 156, 0, 0, 157, 43, 158, 159, 160, 161, 162, 163]), (9, [0, 164, 165, 166, 167, 168, 169, 169, 169, 0, 0, 170, 53, 171, 172, 173, 174, 175, 53])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(280534, 6145), (279894, 203433), (279894, 137889), (279894, 137857), (280022, 6657), (280534, 6144), (279894, 211625), (296278, 219817), (279894, 236201), (279894, 203425), (280022, 137729), (272346, 55301), (296262, 137905), (11227, 53252), (271706, 187045), (271706, 187013), (271834, 55813), (272346, 55300), (320838, 137905), (271706, 252581), (271834, 186885), (19413, 77834), (337226, 187061), (150229, 341258), (19413, 341002), (339274, 185013), (35797, 94218), (19413, 110602), (19413, 339978), (19797, 209578), (17364, 79883), (976, 129039)]
private def lf_1 : List (Nat × Nat) := [(992, 129039), (960, 129039), (19412, 77835), (77131, 185012), (17360, 112655), (33744, 96271), (132032, 129039), (19797, 471722), (11203, 118796), (11219, 118796), (11235, 118796), (12227, 118796), (19413, 12290), (27603, 102412), (43987, 86028), (142275, 118796), (273347, 118796), (337874, 55309), (19413, 12298), (76755, 53260), (337234, 187053), (271690, 187061), (337234, 187021), (150229, 275722), (337362, 55821), (19413, 275466), (337874, 55308), (337362, 186893), (19413, 274442), (337866, 55349), (19413, 77866), (76747, 53300)]
private def lf_2 : List (Nat × Nat) := [(150229, 341290), (337354, 55861), (19413, 341034), (337866, 55348), (337354, 186933), (19413, 340010), (149717, 341514), (19285, 209066), (147668, 343563), (131280, 392719), (131296, 392719), (131264, 392719), (19285, 472234), (149716, 341515), (76619, 184500), (147664, 376335), (164048, 359951), (19285, 471210), (18645, 472842), (19285, 77994), (16596, 474891), (208, 524047), (224, 524047), (192, 524047), (19157, 472330), (19285, 341162), (18644, 472843), (207691, 53428), (16592, 507663), (32976, 491279), (19285, 340138), (18517, 473002)]
private def lf_3 : List (Nat × Nat) := [(16470, 270081), (16468, 475051), (88, 270081), (80, 524207), (96, 270081), (19029, 472490), (279638, 6913), (18518, 268033), (24660, 270081), (16464, 507823), (32848, 491439), (65616, 270081), (150101, 341418), (278614, 7937), (148182, 269569), (148180, 269569), (131800, 269569), (131792, 269569), (131808, 269569), (131776, 269569), (150230, 267521), (156372, 269569), (148176, 269569), (164560, 269569), (197328, 269569), (410326, 7425), (149719, 4864), (147670, 270081), (147668, 270081), (131288, 270081), (131280, 270081), (131296, 270081)]
private def lf_4 : List (Nat × Nat) := [(131264, 270081), (150743, 4864), (149718, 268033), (832, 258238), (155860, 270081), (147664, 270081), (164048, 270081), (196816, 270081), (411863, 4864), (17366, 269313), (17364, 269313), (984, 269313), (976, 269313), (992, 269313), (960, 269313), (19414, 267265), (25556, 269313), (17360, 269313), (33744, 269313), (66512, 269313), (132032, 269313), (279510, 7169), (17366, 268289), (17364, 268289), (984, 268289), (976, 268289), (992, 268289), (960, 268289), (19414, 266241), (25556, 268289), (17360, 268289), (33744, 268289)]
private def lf_5 : List (Nat × Nat) := [(66512, 268289), (132032, 268289)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30387

theorem PEqualNP.Outside.L_lib_30387 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30387.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
