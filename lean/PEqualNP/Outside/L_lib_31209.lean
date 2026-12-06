import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31209

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 15], [2, 4], [3, 5], [4, 7], [2, 20], [3, 6], [3, 4], [4, 8], [2, 9], [4, 10], [2, 11], [4, 12], [2, 13], [4, 14], [0, 2], [2, 16], [4, 17], [2, 18], [4, 19], [1, 2], [2, 21], [3, 22], [2, 23], [3, 24], [2, 25], [3, 26], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 27).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 27) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 27) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 27 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [8, 9, 9, 0, 0, 9, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1, 2, 23, 24, 25, 26, 27]), (4, [28, 29, 0, 30, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 0, 46, 47, 48, 49, 50, 51]), (20, [52, 53, 0, 54, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 0, 0, 3, 70, 71, 72, 73]), (21, [74, 75, 75, 0, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 74, 0, 0, 4, 91, 92, 93]), (22, [94, 95, 0, 96, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 94, 112, 0, 0, 5, 113, 114]), (23, [115, 116, 116, 0, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 115, 115, 132, 0, 0, 6, 133]), (24, [134, 135, 0, 136, 134, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 134, 134, 134, 152, 0, 0, 7]), (25, [153, 154, 154, 0, 153, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 153, 153, 153, 153, 170, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(32869, 133185434), (3145753, 102), (3145753, 32742), (3145753, 32614), (3145753, 32358), (3145753, 31846), (3145753, 30822), (3145753, 28774), (3145753, 24678), (3145753, 16486), (3145753, 1015910), (3145753, 983142), (3145753, 917606), (3145753, 786534), (3145753, 524390), (3145753, 130023526), (3145753, 125829222), (3145753, 117440614), (3145753, 100663398), (3145753, 67108966), (17, 133201902), (33165, 18), (25, 133169254), (113, 32654), (81, 32686), (145, 133169254), (785, 133169254), (529, 133169646), (3089, 133169646), (2065, 133171182), (12305, 133171182), (8209, 133177326)]
private def lf_1 : List (Nat × Nat) := [(16401, 133177326), (98321, 133201902), (65553, 133201902), (393233, 133201902), (262161, 133201902), (33165, 524306), (2097177, 1048678), (12582937, 1048678), (8388633, 7340134), (50331673, 7340134), (33554457, 32505958), (67108889, 32505958), (1048593, 132153326), (33165, 1048594), (1048601, 132120678), (1048689, 32654), (1048657, 32686), (1048721, 132120678), (1049361, 132120678), (1049105, 132121070), (1051665, 132121070), (1050641, 132122606), (1060881, 132122606), (1056785, 132128750), (1064977, 132128750), (1146897, 132153326), (1114129, 132153326), (1441809, 132153326), (1310737, 132153326), (33165, 1572882), (9437209, 6291558), (51380249, 6291558)]
private def lf_2 : List (Nat × Nat) := [(34603033, 31457382), (68157465, 31457382), (3145745, 32750), (13631513, 2097254), (3145841, 32654), (3145809, 32686), (13631513, 2129894), (13631513, 2129766), (3146257, 494), (3148817, 494), (3147793, 2030), (3158033, 2030), (3153937, 8174), (3162129, 8174), (3244049, 32750), (3211281, 32750), (3538961, 32750), (3407889, 32750), (13631513, 2621542), (13631513, 119537766), (13631513, 102760550), (13631513, 69206118), (5242897, 127959022), (33165, 7340050), (5242905, 127926374), (7340145, 32654), (7340113, 32686), (5243025, 127926374), (5243665, 127926374), (7340561, 494), (7343121, 494), (7342097, 2030)]
private def lf_3 : List (Nat × Nat) := [(7352337, 2030), (7348241, 8174), (7356433, 8174), (7438353, 32750), (7405585, 32750), (7733265, 32750), (7602193, 32750), (33165, 7864338), (7340049, 32750), (38797337, 27263078), (72351769, 27263078), (11534353, 32750), (55574553, 10485862), (15728753, 32654), (15728721, 32686), (55574553, 10518502), (55574553, 10518374), (15729169, 494), (15731729, 494), (15730705, 2030), (15740945, 2030), (15736849, 8174), (15745041, 8174), (15826961, 32750), (15794193, 32750), (16121873, 32750), (15990801, 32750), (55574553, 11010150), (15728657, 32750), (55574553, 77594726), (24117265, 32750), (33165, 32505874)]
private def lf_4 : List (Nat × Nat) := [(22020121, 111149158), (32505969, 32654), (32505937, 32686), (22020241, 111149158), (22020881, 111149158), (32506385, 494), (32508945, 494), (32507921, 2030), (32518161, 2030), (32514065, 8174), (32522257, 8174), (32604177, 32750), (32571409, 32750), (32899089, 32750), (32768017, 32750), (33165, 33030162), (32505873, 32750), (49283089, 32750), (89128985, 44040294), (66060401, 32654), (66060369, 32686), (89128985, 44072934), (89128985, 44072806), (66060817, 494), (66063377, 494), (66062353, 2030), (66072593, 2030), (66068497, 8174), (66076689, 8174), (66158609, 32750), (66125841, 32750), (66453521, 32750)]
private def lf_5 : List (Nat × Nat) := [(66322449, 32750), (89128985, 44564582), (66060305, 32750)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (27, [])
      decide (v < 27 ∧ (g v).length < 3) && (List.range 27).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 27) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 27, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 27, w ≠ v → w ∉ g v →
      (∀ u < 27, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (27, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 6 20) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 20 22) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1048593) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 33165) (b := 1048594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1048601) (b := 132120678) sub' (by decide)
  · exact good_sound (a := 1048593) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 1048689) (b := 32654) sub' (by decide)
  · exact good_sound (a := 1048657) (b := 32686) sub' (by decide)
  · exact good_sound (a := 1048721) (b := 132120678) sub' (by decide)
  · exact good_sound (a := 1049361) (b := 132120678) sub' (by decide)
  · exact good_sound (a := 1049105) (b := 132121070) sub' (by decide)
  · exact good_sound (a := 1051665) (b := 132121070) sub' (by decide)
  · exact good_sound (a := 1050641) (b := 132122606) sub' (by decide)
  · exact good_sound (a := 1060881) (b := 132122606) sub' (by decide)
  · exact good_sound (a := 1056785) (b := 132128750) sub' (by decide)
  · exact good_sound (a := 1064977) (b := 132128750) sub' (by decide)
  · exact good_sound (a := 1146897) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 1114129) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 1441809) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 1310737) (b := 132153326) sub' (by decide)
  · exact good_sound (a := 33165) (b := 1572882) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 9437209) (b := 6291558) sub' (by decide)
  · exact good_sound (a := 51380249) (b := 6291558) sub' (by decide)
  · exact good_sound (a := 34603033) (b := 31457382) sub' (by decide)
  · exact good_sound (a := 68157465) (b := 31457382) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32869) (b := 133185434) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 102) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 102) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3145753) (b := 102) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3145753) (b := 32742) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 32614) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 32358) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 31846) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 30822) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 28774) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 24678) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 16486) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 1015910) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 983142) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 917606) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 786534) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 524390) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 3145753) (b := 130023526) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 125829222) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 117440614) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 100663398) sub' (by decide)
  · exact good_sound (a := 3145753) (b := 67108966) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31209

theorem PEqualNP.Outside.L_lib_31209 : let N : List (List ℕ) := [[4, 15], [2, 4], [3, 5], [4, 7], [2, 20], [3, 6], [3, 4], [4, 8], [2, 9], [4, 10], [2, 11], [4, 12], [2, 13], [4, 14], [0, 2], [2, 16], [4, 17], [2, 18], [4, 19], [1, 2], [2, 21], [3, 22], [2, 23], [3, 24], [2, 25], [3, 26], [2, 3]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31209.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
