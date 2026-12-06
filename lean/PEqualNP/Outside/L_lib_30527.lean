import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30527

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[14, 15], [12, 13], [4, 5], [2, 16], [5, 17], [18, 19], [7, 20], [8, 9], [9, 21], [10, 22], [1, 11], [0, 1], [0, 3, 13], [0, 3], [3, 4, 15], [3, 4], [2, 4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10], [10, 11]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(20, [13, 1, 14, 2, 14, 8, 14, 0, 0, 15, 11, 16, 17, 18, 13, 19, 20, 14, 21, 22, 0, 12, 23]), (10, [24, 0, 25, 26, 27, 25, 27, 25, 25, 25, 0, 0, 28, 29, 24, 30, 31, 27, 25, 25, 27, 25, 25]), (10, [24, 0, 32, 3, 27, 32, 27, 32, 32, 32, 0, 0, 33, 34, 24, 30, 35, 27, 32, 32, 27, 32, 32]), (13, [0, 36, 36, 0, 37, 36, 37, 36, 36, 36, 36, 36, 36, 0, 38, 39, 4, 37, 36, 36, 37, 36, 36]), (21, [40, 41, 42, 5, 43, 42, 43, 42, 42, 0, 0, 44, 45, 46, 40, 47, 48, 43, 42, 42, 43, 0, 49]), (3, [50, 6, 0, 0, 51, 52, 53, 54, 55, 56, 57, 58, 59, 7, 50, 60, 0, 61, 62, 63, 64, 65, 66]), (11, [0, 0, 67, 68, 67, 67, 67, 67, 67, 67, 67, 0, 69, 70, 71, 72, 73, 67, 67, 67, 67, 67, 67]), (11, [0, 0, 74, 75, 74, 74, 74, 74, 74, 74, 74, 0, 69, 75, 76, 77, 78, 74, 74, 74, 74, 74, 74]), (2, [9, 79, 0, 80, 0, 0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]), (17, [98, 99, 100, 98, 98, 0, 0, 101, 102, 103, 104, 105, 106, 107, 98, 108, 98, 0, 109, 110, 10, 111, 112]), (6, [113, 114, 115, 116, 117, 115, 0, 0, 118, 119, 120, 121, 122, 123, 113, 124, 125, 117, 115, 115, 0, 126, 127]), (21, [40, 128, 129, 130, 131, 129, 131, 129, 129, 0, 0, 44, 45, 46, 40, 132, 48, 131, 129, 129, 131, 0, 49]), (8, [133, 134, 135, 136, 137, 135, 137, 135, 0, 0, 138, 139, 140, 141, 133, 142, 143, 137, 135, 135, 137, 0, 144])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1196113, 7159726), (348073, 1179732), (5392977, 2962862), (1198161, 7157678), (1200209, 7155630), (1204305, 7151534), (348073, 1212500), (1261649, 7094190), (610217, 1441876), (348073, 1704020), (5392465, 2963374), (3294545, 5061294), (1265755, 7079844), (1200211, 7145388), (4541097, 3278164), (1204307, 7149484), (1200211, 7153580), (4541097, 3310932), (1200211, 7145380), (1261657, 7079844), (3298641, 5057198), (3302737, 5053102), (3360081, 4995758), (1261657, 7094182), (4541097, 3290454), (4557481, 3306838), (4541097, 3323222), (3293521, 5062318), (3297619, 5047980), (1261657, 2884004), (345769, 3277140), (3295569, 5060270)]
private def lf_1 : List (Nat × Nat) := [(3297617, 5058222), (3301713, 5054126), (345769, 3309908), (3359057, 4996782), (7489873, 865966), (16393, 8339446), (1196121, 7159718), (4475561, 3355990), (1065033, 7290806), (4213385, 4142454), (2113801, 6242038), (4213257, 4142582), (17417, 8338422), (18441, 8337398), (20489, 8335350), (49161, 8339446), (1196105, 7159734), (1327177, 7028662), (1589321, 6766518), (1064969, 7290870), (2113545, 6242294), (4212745, 4143094), (20491, 8261620), (3298643, 5049004), (3302739, 5053100), (20491, 8335348), (36875, 8278004), (20491, 8294388), (20491, 8327156), (24585, 8261620), (3298643, 5057196), (40969, 8278004)]
private def lf_2 : List (Nat × Nat) := [(24585, 8294388), (24585, 8327156), (1327217, 77838), (1327217, 65548), (4475569, 3224910), (1327217, 6373262), (1327217, 6373134), (1327217, 4275726), (1327217, 80910), (1327217, 79886), (1327217, 77836), (1327217, 73740), (1343601, 81932), (1327217, 98316), (1327217, 65540), (4475569, 3355982), (1589361, 6635406), (1327217, 6897550), (4475633, 3224846), (1327217, 6372878), (1327217, 4275214), (213017, 1835108), (217115, 1835108), (1392745, 131092), (216985, 1835108), (216857, 1835108), (216601, 1835108), (216089, 1835108), (215065, 1835108), (217113, 1835108), (221209, 1835108), (245785, 1835108)]
private def lf_3 : List (Nat × Nat) := [(479129, 1572964), (741273, 1310820), (2313753, 1835108), (4409369, 1835108), (147537, 7159726), (1200017, 864366), (1265561, 786532), (1200017, 852076), (348073, 131156), (5393041, 2962798), (4344401, 2962862), (5393297, 865390), (149585, 7157678), (151633, 7155630), (155729, 7151534), (348073, 163924), (213073, 7094190), (5393297, 2962542), (4343889, 2963374), (1199185, 2961838), (1264729, 2884004), (1199185, 2949548), (347817, 3277140), (347817, 3309908), (1196369, 5062318), (3296849, 864686), (3362393, 786852), (3296849, 852396), (347817, 1179988), (7490129, 865710), (1198417, 5060270), (1200465, 5058222)]
private def lf_4 : List (Nat × Nat) := [(1204561, 5054126), (347817, 1212756), (1261905, 4996782), (5392721, 865966)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 20 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 20 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 8 (extend g_0 20 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 20 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 12 (extend g_0 20 21) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1196113) (b := 7159726) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 348073) (b := 1179732) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 348073) (b := 1179732) sub' (by decide)
  · exact sound deg 4 8 _ sub' cert_2
  · exact good_sound (a := 348073) (b := 1179732) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5392977) (b := 2962862) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 1198161) (b := 7157678) sub' (by decide)
  · exact good_sound (a := 1200209) (b := 7155630) sub' (by decide)
  · exact good_sound (a := 1204305) (b := 7151534) sub' (by decide)
  · exact good_sound (a := 1196113) (b := 7159726) sub' (by decide)
  · exact good_sound (a := 348073) (b := 1212500) sub' (by decide)
  · exact good_sound (a := 1261649) (b := 7094190) sub' (by decide)
  · exact good_sound (a := 348073) (b := 1179732) sub' (by decide)
  · exact good_sound (a := 610217) (b := 1441876) sub' (by decide)
  · exact good_sound (a := 348073) (b := 1704020) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 12 _ sub' cert_4
  · exact good_sound (a := 5392465) (b := 2963374) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30527

theorem PEqualNP.Outside.L_lib_30527 : let N : List (List ℕ) := [[14, 15], [12, 13], [4, 5], [2, 16], [5, 17], [18, 19], [7, 20], [8, 9], [9, 21], [10, 22], [1, 11], [0, 1], [0, 3, 13], [0, 3], [3, 4, 15], [3, 4], [2, 4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30527.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
