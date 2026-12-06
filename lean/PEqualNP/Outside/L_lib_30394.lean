import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30394

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 17], [1, 2, 12], [1, 2], [2, 3], [3, 4], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 14 ∧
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
  a.testBit 5 && b.testBit 14 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [11, 1, 12, 2, 13, 3, 13, 6, 13, 0, 0, 14, 15, 9, 13, 0, 16, 10]), (17, [0, 0, 17, 18, 19, 20, 19, 20, 19, 20, 20, 21, 22, 23, 19, 19, 24, 0]), (13, [25, 25, 0, 0, 26, 25, 26, 25, 26, 25, 25, 25, 27, 0, 26, 26, 28, 29]), (4, [30, 31, 32, 33, 0, 0, 0, 34, 4, 35, 36, 37, 38, 39, 33, 5, 40, 41]), (6, [42, 43, 44, 45, 46, 47, 0, 0, 0, 48, 49, 50, 51, 52, 46, 53, 54, 55]), (8, [56, 57, 58, 59, 60, 61, 61, 62, 0, 0, 63, 64, 65, 66, 60, 0, 67, 68]), (4, [30, 31, 32, 33, 0, 0, 0, 69, 7, 35, 36, 37, 38, 39, 33, 8, 40, 41]), (6, [70, 71, 72, 73, 46, 74, 0, 0, 0, 75, 76, 77, 78, 79, 46, 80, 81, 82]), (7, [83, 84, 85, 86, 87, 88, 89, 0, 0, 0, 90, 91, 92, 93, 87, 87, 94, 95]), (1, [96, 0, 0, 97, 98, 96, 98, 96, 98, 96, 96, 96, 99, 0, 98, 98, 100, 101]), (10, [0, 102, 103, 104, 105, 106, 105, 106, 105, 106, 0, 107, 108, 109, 105, 105, 110, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(140970, 55637), (11947, 49492), (3759, 49488), (13995, 51540), (11947, 53588), (140970, 121173), (76459, 181588), (132776, 57686), (68271, 181584), (132768, 57694), (78507, 183636), (76459, 185684), (140968, 49494), (198304, 57694), (11939, 49496), (68269, 189778), (16035, 49496), (77475, 49496), (143011, 49496), (33248, 30751), (33248, 24606), (33248, 16412), (33248, 16408), (33120, 229023), (33248, 228895), (33248, 162847), (33248, 30750), (33248, 28702), (33248, 24604), (33248, 228383), (33248, 161823), (33184, 30815)]
private def lf_1 : List (Nat × Nat) := [(8298, 253717), (33184, 16476), (104, 261911), (33184, 16472), (96, 261919), (33184, 228959), (140394, 121621), (10346, 251669), (12394, 249621), (8296, 253719), (32864, 229151), (33184, 228447), (139370, 122645), (140970, 22869), (8682, 253461), (11947, 16724), (488, 261655), (3759, 16720), (352, 261663), (480, 261663), (140778, 121365), (10730, 251413), (12778, 249365), (8680, 253463), (140970, 88405), (139754, 122389), (173418, 88725), (2159, 49552), (110, 49552), (108, 49552), (104, 262039), (96, 262047)]
private def lf_2 : List (Nat × Nat) := [(3695, 49552), (3183, 49552), (2158, 49552), (4206, 49552), (8296, 253847), (173162, 88853), (67695, 49552), (133231, 49552), (141162, 55445), (8426, 253461), (12139, 49300), (232, 261655), (3951, 49296), (160, 261983), (224, 261663), (140522, 121365), (10474, 251413), (12522, 249365), (8424, 253463), (141162, 120981), (139498, 122389), (3747, 57692), (3755, 57684), (68269, 181586), (7843, 57692), (69283, 57692), (134819, 57692), (9898, 186709), (76459, 50516), (1704, 194903), (68271, 50512), (1696, 194911)]
private def lf_3 : List (Nat × Nat) := [(11946, 184661), (13994, 182613), (9896, 186711), (67232, 194911)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30394

theorem PEqualNP.Outside.L_lib_30394 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 17], [1, 2, 12], [1, 2], [2, 3], [3, 4], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30394.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
