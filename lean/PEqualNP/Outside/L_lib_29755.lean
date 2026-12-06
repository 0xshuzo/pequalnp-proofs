import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29755

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 5], [12, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [5, 6, 13], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 34, 14, 0, 0, 0, 34, 35, 36, 34, 37, 38, 39, 40, 19]), (13, [41, 2, 42, 5, 43, 0, 0, 44, 45, 7, 46, 47, 48, 0, 49]), (8, [50, 0, 0, 51, 3, 52, 50, 50, 0, 53, 54, 55, 56, 4, 57]), (11, [58, 59, 59, 0, 0, 60, 59, 61, 58, 59, 59, 0, 62, 63, 64]), (14, [0, 65, 66, 67, 68, 68, 0, 69, 70, 71, 72, 73, 68, 74, 0]), (11, [75, 75, 75, 0, 0, 76, 75, 75, 75, 75, 75, 0, 77, 6, 78]), (14, [0, 79, 80, 81, 68, 68, 0, 82, 83, 84, 72, 85, 68, 74, 0]), (1, [86, 0, 0, 87, 8, 88, 89, 90, 91, 0, 92, 93, 94, 95, 96]), (11, [97, 97, 97, 0, 0, 98, 97, 97, 97, 9, 97, 0, 99, 13, 100]), (6, [0, 0, 101, 102, 10, 103, 0, 104, 105, 101, 101, 101, 106, 107, 108]), (8, [59, 0, 0, 109, 59, 59, 110, 111, 0, 11, 112, 113, 59, 114, 59]), (9, [115, 116, 0, 0, 117, 12, 116, 118, 119, 0, 120, 121, 117, 122, 123]), (14, [0, 124, 80, 125, 126, 126, 0, 127, 128, 129, 130, 85, 126, 74, 0]), (14, [0, 131, 80, 81, 68, 68, 0, 132, 133, 84, 72, 85, 68, 74, 0]), (8, [134, 0, 0, 15, 134, 134, 17, 135, 0, 18, 136, 137, 134, 138, 134]), (13, [41, 51, 42, 16, 43, 0, 0, 139, 45, 140, 46, 47, 48, 0, 49]), (11, [75, 109, 109, 0, 0, 76, 109, 141, 75, 109, 109, 0, 77, 142, 78]), (13, [41, 50, 42, 143, 43, 0, 0, 144, 45, 110, 46, 47, 48, 0, 49]), (9, [145, 116, 0, 0, 145, 145, 116, 145, 119, 0, 146, 147, 145, 122, 145]), (5, [148, 20, 149, 24, 150, 0, 0, 151, 152, 26, 153, 154, 150, 155, 0]), (8, [156, 0, 0, 157, 21, 23, 156, 156, 0, 158, 159, 160, 161, 162, 163]), (11, [164, 59, 164, 0, 0, 22, 164, 164, 164, 59, 164, 0, 165, 166, 167]), (13, [168, 60, 42, 76, 43, 0, 0, 169, 170, 98, 46, 47, 48, 0, 171]), (13, [41, 52, 42, 172, 43, 0, 0, 173, 45, 174, 46, 47, 48, 0, 49]), (11, [175, 175, 175, 0, 0, 25, 175, 175, 175, 175, 175, 0, 176, 177, 178]), (13, [41, 60, 42, 76, 43, 0, 0, 179, 180, 98, 46, 47, 48, 0, 49]), (1, [181, 0, 0, 182, 27, 31, 181, 181, 181, 0, 183, 184, 185, 186, 187]), (9, [28, 188, 0, 0, 189, 189, 116, 190, 191, 0, 192, 193, 189, 194, 29]), (8, [195, 0, 0, 196, 197, 197, 195, 195, 0, 197, 198, 199, 197, 200, 201]), (13, [41, 202, 42, 203, 43, 0, 0, 204, 205, 30, 46, 47, 48, 0, 49]), (8, [195, 0, 0, 196, 123, 174, 195, 195, 0, 123, 206, 207, 123, 200, 201]), (13, [41, 32, 42, 208, 43, 0, 0, 44, 45, 88, 46, 47, 48, 0, 49])]
private def br_1 : List (Nat × List Nat) := [(8, [195, 0, 0, 196, 33, 53, 195, 195, 0, 53, 206, 207, 209, 200, 201]), (11, [210, 210, 210, 0, 0, 60, 210, 210, 210, 59, 210, 0, 165, 211, 212])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(21685, 586), (21813, 714), (21685, 842), (22709, 1610), (21685, 2634), (25781, 4682), (21685, 8778), (13461, 17002), (13332, 17387), (8208, 20463), (13460, 17259), (13588, 17131), (13328, 19439), (14352, 18415), (12304, 20463), (29845, 618), (13334, 449), (13334, 16873), (13334, 16865), (13334, 17385), (14358, 17897), (13334, 18921), (9238, 20961), (13334, 16833), (12826, 3525), (20785, 3654), (12826, 19941), (20785, 3782), (8730, 24037), (20785, 11846), (12826, 19909), (21558, 8641)]
private def lf_1 : List (Nat × Nat) := [(21556, 9163), (20536, 8641), (20528, 12239), (21686, 8513), (28976, 3791), (21048, 8641), (21552, 11215), (22576, 10191), (28720, 4047), (12312, 4039), (12312, 20455), (8216, 24551), (12312, 20423), (21050, 11717), (21556, 971), (20536, 12231), (21178, 11589), (21306, 11461), (21048, 11719), (22576, 1999), (12824, 451), (13844, 16875), (12824, 16867), (21685, 66), (21813, 194), (21685, 322), (14868, 17899), (13844, 18923), (25781, 4162), (21685, 8258), (12824, 16835), (12824, 3527)]
private def lf_2 : List (Nat × Nat) := [(12824, 19943), (8728, 24039), (12824, 19911), (20659, 3652), (13844, 16488), (12824, 16480), (20787, 3780), (20659, 3908), (24755, 4160), (20659, 11844), (12824, 16448), (20921, 3654), (12824, 449), (20913, 3654), (21937, 2630), (13844, 18921), (29105, 3654), (13073, 19566), (21685, 578), (12816, 19951), (21813, 706), (21685, 834), (13840, 18927), (21685, 2626), (21685, 8770), (29457, 3182), (20530, 4045), (20536, 4039), (20528, 4047), (20658, 3917), (20786, 3789), (21040, 3535)]
private def lf_3 : List (Nat × Nat) := [(21552, 3023), (20530, 12237), (20658, 12109), (20786, 11981), (20785, 3662), (20913, 3662), (21937, 2638), (22961, 1614), (29105, 3662), (13462, 16745), (13844, 16873), (20793, 3782), (20921, 11846), (12312, 449), (13462, 321), (21425, 3150), (22449, 2126), (23473, 1102), (5301, 16970), (5172, 17355), (4144, 20431), (5300, 17227), (5428, 17099), (5168, 19407), (6192, 18383), (12336, 20431), (5174, 449), (5174, 16841), (5174, 17353), (6198, 17865), (5174, 18889), (9270, 4545)]
private def lf_4 : List (Nat × Nat) := [(5174, 8641), (5174, 16833), (4666, 3525), (8762, 7621), (4666, 11717), (4666, 19909), (12561, 20078), (12688, 20078), (12560, 20207), (28945, 3694), (12312, 16865), (13462, 16737), (12824, 16865), (4152, 4039), (8248, 8135), (4152, 12231), (4152, 20423), (12954, 19813), (13082, 19685), (4664, 451), (5684, 16843), (6708, 17867), (5684, 18891), (8760, 4547), (4664, 8643), (4664, 16835), (4658, 19917), (4656, 19919), (4786, 19789), (4914, 19661), (5680, 18895), (6704, 17871)]
private def lf_5 : List (Nat × Nat) := [(12848, 19919), (4664, 449), (5684, 16841), (4913, 19534), (6065, 18510), (7089, 17486), (4664, 8641), (4664, 16833), (12306, 20461), (12312, 17347), (12434, 20333), (12562, 20205), (6708, 17865), (5684, 18889), (12312, 16867), (9238, 21481), (4664, 3527), (4664, 11719), (4664, 19911)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 34 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 34
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 13 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 1 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12824) (b := 451) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13844) (b := 16875) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 12824) (b := 16867) sub' (by decide)
  · exact good_sound (a := 21685) (b := 66) sub' (by decide)
  · exact good_sound (a := 21813) (b := 194) sub' (by decide)
  · exact good_sound (a := 21685) (b := 322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 14868) (b := 17899) sub' (by decide)
  · exact good_sound (a := 13844) (b := 18923) sub' (by decide)
  · exact good_sound (a := 25781) (b := 4162) sub' (by decide)
  · exact good_sound (a := 21685) (b := 8258) sub' (by decide)
  · exact good_sound (a := 12824) (b := 16835) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13461) (b := 17002) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 13332) (b := 17387) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 8208) (b := 20463) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13460) (b := 17259) sub' (by decide)
  · exact good_sound (a := 13588) (b := 17131) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 13328) (b := 19439) sub' (by decide)
  · exact good_sound (a := 14352) (b := 18415) sub' (by decide)
  · exact good_sound (a := 12304) (b := 20463) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29845) (b := 618) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 14 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 19 (extend g_0 3 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 21685) (b := 586) sub' (by decide)
  · exact sound deg 4 14 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 21685) (b := 586) sub' (by decide)
  · exact good_sound (a := 21813) (b := 714) sub' (by decide)
  · exact good_sound (a := 21685) (b := 842) sub' (by decide)
  · exact good_sound (a := 21685) (b := 586) sub' (by decide)
  · exact good_sound (a := 22709) (b := 1610) sub' (by decide)
  · exact good_sound (a := 21685) (b := 2634) sub' (by decide)
  · exact good_sound (a := 25781) (b := 4682) sub' (by decide)
  · exact good_sound (a := 21685) (b := 8778) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29755

theorem PEqualNP.Outside.L_lib_29755 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 5], [12, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [5, 6, 13], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29755.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
