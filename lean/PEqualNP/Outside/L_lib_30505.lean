import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30505

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [9, 10, 17], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 17 ∧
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
  a.testBit 6 && b.testBit 17 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 10, 2, 10, 3, 10, 4, 0, 0, 0, 10, 11, 12, 10, 10, 10, 5, 10, 10]), (9, [0, 13, 14, 15, 16, 17, 18, 19, 20, 0, 0, 21, 22, 23, 24, 25, 26, 27, 28]), (12, [29, 0, 0, 30, 31, 32, 33, 34, 35, 29, 29, 29, 0, 36, 37, 38, 39, 29, 29]), (2, [40, 40, 0, 0, 0, 41, 42, 43, 44, 40, 40, 40, 40, 40, 40, 45, 46, 40, 40]), (4, [47, 47, 47, 47, 0, 0, 0, 48, 49, 47, 47, 47, 47, 47, 47, 47, 50, 47, 47]), (9, [0, 13, 6, 15, 7, 17, 8, 19, 51, 0, 0, 52, 53, 54, 55, 25, 9, 56, 28]), (12, [57, 0, 0, 30, 58, 32, 59, 34, 60, 61, 57, 57, 0, 36, 37, 38, 62, 57, 57]), (2, [63, 63, 0, 0, 0, 41, 64, 43, 65, 66, 63, 63, 63, 63, 63, 45, 67, 63, 63]), (4, [68, 68, 68, 68, 0, 0, 0, 48, 69, 70, 68, 68, 68, 68, 68, 68, 71, 68, 68]), (8, [72, 73, 74, 75, 76, 77, 78, 79, 0, 80, 81, 82, 83, 84, 85, 86, 0, 0, 87])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(68437, 451754), (70485, 453802), (68437, 455850), (68949, 189098), (66388, 457899), (77143, 164520), (66384, 457903), (77143, 131744), (66368, 457919), (77143, 131712), (10455, 197376), (68436, 455851), (70484, 453803), (74580, 449707), (82772, 441515), (77143, 164512), (10455, 197120), (10455, 131584), (68949, 451242), (212, 400897), (337238, 170665), (72529, 451758), (337238, 137889), (70465, 451774), (337238, 137857), (212, 466689), (345430, 178857), (337238, 187049), (337238, 170657), (212, 466433), (208, 425479), (337242, 137893)]
private def lf_1 : List (Nat × Nat) := [(68421, 451770), (337242, 137861), (208, 491271), (337242, 170661), (208, 491015), (192, 458271), (370026, 137877), (192, 524063), (192, 523807), (77015, 131840), (70997, 191146), (68949, 193194), (85335, 172712), (77143, 180904), (77271, 131584), (66516, 400385), (73041, 164524), (70977, 164540), (724, 466177), (337366, 137729), (724, 465921), (66512, 424967), (68933, 131760), (720, 490759), (337370, 137733), (720, 490503), (704, 457759), (704, 523551), (370154, 137749), (704, 523295), (10711, 197120), (8662, 197120)]
private def lf_2 : List (Nat × Nat) := [(468, 197120), (472, 197120), (464, 197120), (480, 197120), (320, 523967), (448, 197120), (2901, 517290), (11735, 197120), (10710, 197120), (12758, 197120), (8660, 197120), (16852, 197120), (33232, 197120), (272855, 197120)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30505

theorem PEqualNP.Outside.L_lib_30505 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [9, 10, 17], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30505.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
