import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30485

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 19], [7, 20], [8, 9], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 17 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 17, 0, 0, 18, 5, 17, 13, 17, 14, 17, 19, 20, 0, 21, 22, 15, 17, 23, 16, 17, 17]), (7, [2, 24, 25, 26, 27, 28, 28, 0, 0, 0, 29, 30, 31, 32, 33, 34, 35, 28, 28, 28, 28, 36]), (9, [0, 37, 38, 39, 40, 41, 42, 43, 44, 0, 0, 45, 46, 47, 48, 49, 50, 3, 51, 52, 53, 54]), (10, [0, 0, 55, 56, 57, 58, 58, 58, 58, 59, 0, 60, 61, 4, 62, 63, 64, 58, 58, 58, 58, 58]), (1, [65, 0, 0, 66, 67, 68, 69, 70, 69, 65, 69, 65, 71, 0, 72, 73, 74, 69, 75, 76, 69, 69]), (16, [77, 78, 77, 77, 0, 0, 78, 79, 78, 77, 78, 77, 80, 78, 77, 81, 0, 78, 6, 82, 78, 78]), (3, [83, 84, 83, 0, 0, 7, 84, 85, 84, 83, 84, 83, 86, 84, 83, 87, 0, 84, 10, 88, 84, 84]), (19, [89, 90, 91, 92, 93, 94, 0, 0, 95, 8, 96, 97, 98, 99, 100, 101, 102, 94, 9, 0, 103, 104]), (7, [105, 106, 107, 108, 109, 110, 111, 0, 0, 0, 112, 113, 114, 115, 116, 117, 118, 111, 119, 110, 111, 120]), (4, [121, 121, 121, 122, 0, 123, 124, 125, 126, 121, 127, 121, 128, 129, 121, 130, 131, 0, 0, 132, 133, 134]), (19, [89, 90, 91, 92, 93, 94, 0, 0, 95, 11, 96, 97, 98, 99, 100, 101, 102, 94, 12, 0, 103, 104]), (7, [135, 106, 136, 108, 137, 110, 111, 0, 0, 0, 112, 138, 139, 115, 140, 141, 118, 111, 142, 110, 111, 120]), (4, [121, 121, 121, 122, 0, 123, 124, 125, 126, 121, 127, 121, 128, 129, 121, 130, 131, 0, 0, 132, 133, 134]), (19, [143, 144, 145, 92, 146, 94, 0, 0, 147, 143, 148, 143, 149, 150, 151, 152, 102, 94, 153, 0, 154, 155]), (7, [156, 24, 25, 26, 27, 28, 28, 0, 0, 0, 29, 30, 31, 32, 33, 34, 35, 28, 28, 28, 28, 36]), (3, [157, 84, 157, 0, 0, 158, 84, 159, 84, 157, 84, 157, 160, 84, 157, 161, 0, 84, 162, 163, 84, 84]), (5, [164, 165, 166, 167, 168, 0, 0, 169, 170, 164, 171, 164, 172, 173, 174, 175, 176, 177, 178, 0, 179, 180])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(805565, 3286338), (608941, 3548498), (807613, 3288386), (805565, 3290434), (625325, 3564882), (608941, 3581266), (608941, 3548482), (1330005, 729258), (10755, 2081020), (10755, 2031864), (10755, 1966320), (10755, 1966304), (1330005, 730282), (12803, 2083068), (10755, 2085116), (1330007, 729256), (10755, 2081016), (10755, 2064632), (10755, 2031856), (1330005, 2827434), (598698, 3595605), (803516, 3292483), (787128, 3292483), (787120, 3292483), (524960, 3669343), (1049408, 1046719), (640, 4193663), (768, 2095359), (600746, 3593557), (602794, 3591509), (598696, 3595607), (803512, 3292483)]
private def lf_1 : List (Nat × Nat) := [(819896, 3292483), (852656, 3292483), (787104, 3407199), (524928, 3669375), (1049344, 1046783), (2097664, 2095359), (10755, 4179452), (10755, 4130296), (10755, 4064752), (10755, 4064736), (1536, 2095359), (12803, 4181500), (10755, 4183548), (10755, 4179448), (10755, 4163064), (10755, 4130288), (2563, 4187644), (592555, 3597652), (608941, 3540306), (527011, 3663196), (805565, 3278146), (2691, 4187516), (6659, 4187644), (608939, 3581268), (625323, 3564884), (592547, 3597660), (789155, 3401052), (526979, 3663228), (84493, 4072930), (805557, 3351882), (84621, 4072802), (88589, 4072930)]
private def lf_2 : List (Nat × Nat) := [(117261, 4072930), (608909, 3548514), (18957, 4072930), (805557, 3286346), (19085, 4072802), (23053, 4072930), (51725, 4072930), (543373, 3548514), (337610, 710709), (281309, 663586), (338635, 704564), (281303, 720936), (346831, 655408), (281311, 655392), (281309, 2762018), (281309, 664610), (340683, 706612), (338635, 708660), (281311, 663584), (363215, 671792), (346831, 688176), (281311, 720928), (281309, 3810594), (281309, 2761762), (534058, 1497301), (1330013, 663714), (535083, 1491156), (1330007, 721064), (543279, 1442000), (1330015, 655520), (805439, 1179840), (1330013, 664738)]
private def lf_3 : List (Nat × Nat) := [(537131, 1493204), (535083, 1495252), (1330015, 663712), (559663, 1458384), (543279, 1474768), (1330015, 721056), (543279, 1441984), (1330013, 2761890), (18967, 917536), (18975, 917536), (543413, 3614026), (19167, 917536), (19103, 917536), (19231, 917536), (19999, 917536), (23071, 917536), (27167, 917536), (51743, 917536), (84511, 917536), (543389, 3548514), (1067679, 917536), (2116127, 917536), (599594, 1497301), (600619, 1491156), (608815, 1442000), (602667, 1493204), (600619, 1495252), (625199, 1458384), (608815, 1474768), (608815, 1441984), (805437, 3286466), (281301, 729130)]
private def lf_4 : List (Nat × Nat) := [(10883, 1032252), (10883, 917552), (281301, 2827562), (281301, 730154), (10883, 1036348), (281303, 729128), (297687, 737320), (281303, 753704), (10883, 917536), (281301, 3876138), (281301, 2827306), (9730, 2087165), (18957, 4138482), (543405, 3614034), (19085, 4138354), (23053, 4138482), (51725, 4138482), (805549, 3351890), (543373, 3614066), (281149, 3810754), (281301, 204842), (535171, 507964), (281303, 196648), (535171, 393264), (281277, 3810626), (281301, 2303274), (281301, 205866), (535171, 512060), (281303, 204840), (297687, 213032), (281303, 229416), (281311, 196640)]
private def lf_5 : List (Nat × Nat) := [(281311, 131104), (535171, 393248), (281301, 3351850), (281301, 2303018)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30485

theorem PEqualNP.Outside.L_lib_30485 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [17, 18], [6, 19], [7, 20], [8, 9], [9, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30485.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
