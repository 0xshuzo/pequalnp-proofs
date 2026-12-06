import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30541

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [12, 13], [4, 14], [5, 6], [6, 15], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [6, 7], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 12 && b.testBit 14 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [0, 12, 1, 13, 2, 14, 3, 14, 0, 15, 16, 17, 5, 18, 14, 14, 0, 19]), (10, [20, 0, 0, 21, 22, 20, 22, 20, 22, 20, 0, 23, 22, 24, 20, 20, 20, 25]), (13, [26, 27, 26, 0, 0, 26, 28, 26, 29, 26, 26, 30, 31, 0, 26, 26, 26, 32]), (4, [33, 34, 35, 36, 0, 0, 0, 37, 38, 39, 40, 41, 42, 43, 4, 44, 45, 46]), (3, [47, 48, 49, 0, 0, 50, 51, 52, 53, 54, 55, 56, 57, 58, 0, 59, 60, 61]), (3, [6, 62, 9, 0, 0, 63, 64, 65, 66, 67, 68, 56, 57, 10, 0, 69, 70, 71]), (11, [7, 72, 0, 0, 72, 72, 72, 72, 72, 73, 74, 0, 75, 76, 72, 72, 72, 72]), (17, [0, 0, 77, 78, 79, 79, 79, 79, 79, 80, 81, 8, 78, 82, 79, 79, 79, 0]), (1, [83, 0, 0, 83, 84, 84, 84, 84, 84, 83, 85, 0, 83, 86, 84, 84, 84, 84]), (11, [87, 87, 0, 0, 87, 87, 87, 87, 87, 87, 87, 0, 75, 88, 87, 87, 87, 87]), (2, [89, 89, 0, 11, 89, 89, 89, 89, 89, 89, 89, 89, 0, 0, 89, 89, 89, 89]), (11, [90, 90, 0, 0, 90, 90, 90, 90, 90, 90, 90, 0, 75, 91, 90, 90, 90, 90])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4949, 116906), (4949, 114856), (4957, 114848), (5461, 117418), (4949, 117930), (4949, 116904), (4949, 123048), (4949, 247978), (135518, 116385), (135510, 116393), (5457, 123052), (135510, 118441), (135510, 124585), (137041, 123052), (137562, 124581), (12294, 114928), (13125, 114864), (13061, 114928), (14340, 114928), (12288, 249851), (143877, 114928), (4637, 114912), (4126, 114912), (4124, 114912), (4120, 114912), (70293, 182634), (4893, 114912), (4636, 114912), (5148, 114912), (6168, 114912), (4112, 258031), (12312, 114912)]
private def lf_1 : List (Nat × Nat) := [(103061, 149866), (70165, 182762), (135709, 114912), (4621, 114928), (4110, 114928), (4108, 114928), (69864, 16400), (69832, 16400), (5005, 16400), (4877, 114928), (4620, 114928), (5132, 114928), (6152, 255991), (4104, 258039), (12296, 114928), (102600, 16400), (70157, 16400), (135693, 114928), (6154, 255989), (102568, 159575), (137546, 124597), (69768, 192375), (137482, 124661), (6666, 255477), (7178, 254965), (102536, 159607), (69640, 192503), (137226, 124917), (4621, 248306), (5133, 248818), (4621, 249330), (137554, 124589)]
private def lf_2 : List (Nat × Nat) := [(4621, 256498), (6667, 254452), (135512, 118435), (4621, 246256), (7179, 254964), (6667, 255476), (4621, 254448), (4619, 256500), (4621, 246258), (4621, 247282), (4621, 254450), (4108, 249843), (4108, 258035), (12296, 249847), (12296, 249843), (145746, 116397)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30541

theorem PEqualNP.Outside.L_lib_30541 : let N : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 14], [5, 6], [6, 15], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [6, 7], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30541.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
