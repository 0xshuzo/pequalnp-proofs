import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30498

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [14, 1, 15, 2, 16, 3, 16, 7, 16, 0, 0, 17, 18, 19, 20, 16, 16, 0, 21, 13]), (19, [0, 0, 22, 23, 24, 25, 24, 25, 24, 25, 25, 26, 27, 28, 29, 24, 24, 24, 30, 0]), (14, [31, 31, 0, 0, 32, 31, 32, 31, 32, 31, 31, 31, 33, 34, 0, 32, 32, 32, 35, 36]), (16, [37, 38, 39, 40, 40, 4, 40, 0, 0, 41, 42, 43, 44, 45, 46, 40, 0, 6, 47, 48]), (4, [49, 50, 51, 52, 0, 0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 52, 5, 61, 62, 63]), (6, [64, 65, 66, 67, 68, 69, 0, 0, 70, 71, 72, 73, 74, 75, 76, 68, 0, 77, 78, 79]), (8, [80, 81, 82, 83, 84, 85, 84, 85, 0, 0, 86, 87, 88, 89, 90, 84, 84, 0, 91, 92]), (5, [93, 94, 95, 96, 8, 0, 0, 0, 97, 98, 99, 100, 101, 102, 103, 9, 104, 105, 106, 107]), (3, [108, 109, 110, 0, 0, 0, 111, 112, 112, 113, 114, 115, 116, 117, 118, 119, 120, 112, 121, 122]), (16, [37, 38, 39, 40, 40, 10, 40, 0, 0, 41, 42, 43, 44, 45, 46, 40, 0, 12, 47, 48]), (4, [49, 50, 51, 52, 0, 0, 0, 53, 53, 55, 56, 57, 58, 59, 60, 52, 11, 53, 62, 63]), (6, [123, 65, 124, 67, 68, 69, 0, 0, 125, 126, 127, 73, 74, 75, 76, 68, 0, 128, 129, 130]), (8, [80, 81, 82, 83, 84, 85, 84, 85, 0, 0, 86, 87, 88, 89, 90, 84, 84, 0, 91, 92]), (10, [0, 131, 132, 133, 134, 135, 134, 135, 134, 135, 0, 136, 137, 138, 139, 134, 134, 134, 140, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(534186, 235861), (11947, 229716), (11947, 229712), (13995, 231764), (11947, 233812), (20139, 237908), (11947, 246100), (534186, 498005), (273067, 755028), (525992, 254294), (273067, 755024), (525984, 254302), (275115, 757076), (273067, 759124), (534184, 246102), (542376, 237910), (788128, 254302), (20131, 229720), (264877, 779602), (32419, 229720), (28323, 229720), (290467, 229720), (552611, 229720), (131488, 129119), (131488, 122974), (131488, 98396), (131488, 98392), (131488, 917087), (131488, 654431), (131488, 129118), (131488, 127070), (131488, 122972)]
private def lf_1 : List (Nat × Nat) := [(131488, 114780), (131488, 916575), (131488, 653407), (65632, 63519), (65632, 57374), (65632, 32796), (65632, 32792), (65632, 982943), (65632, 982815), (65632, 851487), (65632, 588831), (65632, 63518), (65632, 61470), (65632, 57372), (65632, 49180), (65632, 982559), (65632, 850975), (65632, 587807), (131488, 63583), (8298, 1023893), (131488, 32860), (104, 1048471), (131488, 32856), (96, 1048479), (131424, 917151), (131488, 851551), (533610, 498581), (10346, 1021845), (12394, 1019797), (8296, 1040279), (16488, 1032087), (131168, 917407)]
private def lf_2 : List (Nat × Nat) := [(131488, 851039), (532586, 499605), (534186, 104789), (8618, 1023573), (11947, 98644), (424, 1048151), (11947, 98640), (416, 1048159), (533930, 498261), (10666, 1021525), (12714, 1019477), (8616, 1039959), (16808, 1031767), (534186, 366933), (532906, 499285), (10283, 229840), (8234, 1023957), (44, 229840), (40, 1048535), (664874, 367317), (11819, 229840), (11307, 229840), (10282, 1021909), (12330, 1019861), (8232, 1040343), (16424, 1032151), (730410, 301781), (664618, 367573), (272427, 229840), (534571, 229840), (48, 63503), (48, 57358)]
private def lf_3 : List (Nat × Nat) := [(48, 32780), (48, 1048527), (48, 982927), (48, 851471), (48, 588815), (48, 63502), (48, 61454), (48, 57356), (48, 49164), (48, 32776), (48, 1048463), (48, 850959), (48, 587791), (10347, 229776), (108, 229776), (664938, 367253), (11883, 229776), (11371, 229776), (664682, 367509), (272491, 229776), (534635, 229776), (9898, 760149), (273067, 230740), (1704, 784727), (273067, 230736), (1696, 784735), (11946, 758101), (13994, 756053), (9896, 776535), (18088, 768343), (263840, 784735)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30498

theorem PEqualNP.Outside.L_lib_30498 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30498.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
