import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30640

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 7], [7, 8], [18, 19], [9, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [8, 9, 19], [8, 9], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 18 ∧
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
  a.testBit 17 && b.testBit 18 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 9, 0, 0, 10, 4, 11, 5, 9, 6, 9, 12, 13, 9, 0, 14, 15, 16, 9, 17, 9, 7, 9]), (19, [2, 18, 19, 20, 21, 22, 22, 22, 0, 0, 23, 24, 25, 26, 27, 28, 29, 22, 30, 0, 31, 3, 32]), (21, [0, 33, 34, 35, 36, 37, 37, 37, 38, 38, 0, 39, 40, 41, 42, 43, 44, 37, 38, 37, 38, 0, 45]), (9, [46, 47, 48, 49, 50, 51, 51, 51, 52, 0, 0, 53, 54, 55, 56, 57, 58, 51, 59, 51, 52, 0, 60]), (3, [61, 62, 61, 0, 0, 0, 63, 64, 62, 61, 62, 61, 61, 65, 62, 61, 66, 67, 61, 68, 62, 61, 62]), (5, [69, 70, 71, 72, 73, 0, 0, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]), (19, [89, 18, 19, 20, 21, 22, 22, 22, 0, 0, 23, 24, 25, 26, 27, 28, 29, 22, 30, 0, 31, 90, 32]), (19, [89, 18, 19, 20, 21, 22, 22, 22, 0, 0, 23, 24, 25, 26, 27, 28, 29, 22, 91, 0, 31, 8, 32]), (9, [92, 47, 93, 94, 95, 96, 96, 96, 52, 0, 0, 97, 98, 99, 56, 100, 101, 96, 102, 96, 52, 0, 60])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2755309, 5530882), (2755245, 5596498), (2755245, 5530946), (2757357, 5532930), (2755309, 5534978), (2755245, 5629266), (2755245, 5596482), (5391682, 2988733), (5924162, 2464445), (663722, 7708501), (655596, 7634691), (655592, 7634691), (655600, 7634691), (655584, 7634691), (4859050, 3513173), (657644, 7632643), (659692, 7630595), (663784, 7626499), (671912, 7716695), (688360, 7634691), (721120, 7634691), (151395, 786432), (5907626, 2464597), (4858026, 3514197), (2761386, 5610837), (2753260, 5537027), (2753256, 5537027), (2753264, 5537027), (2753248, 5537027), (674019, 3408640), (2755308, 5534979), (2757356, 5532931)]
private def lf_1 : List (Nat × Nat) := [(2761448, 5528835), (665771, 3523412), (2786024, 5537027), (2818784, 5537027), (6955690, 1416533), (6956202, 1416021), (664234, 5610837), (656108, 5537027), (656104, 5537027), (656112, 5537027), (656096, 5537027), (2771171, 1311488), (658156, 5534979), (660204, 5532931), (664296, 5528835), (672424, 5619031), (688872, 5537027), (721632, 5537027), (1723875, 262656), (4858538, 1416533), (5916130, 2398733), (2788085, 5530890), (2788021, 5530954), (5391714, 2923149), (5916130, 2406925), (2788021, 5596490), (5383498, 2988725), (5391714, 2923021), (133165, 8152962), (139306, 8232917), (131116, 8159107), (131112, 8257495)]
private def lf_2 : List (Nat × Nat) := [(131120, 8159107), (5383466, 2988757), (2230829, 6055298), (4334634, 4037589), (141354, 8230869), (143402, 8228821), (139304, 8249303), (147496, 8241111), (163880, 8159107), (196640, 8159107), (131104, 8257503), (5916098, 2464317), (5907754, 2464469), (5383210, 2989013), (2230317, 6055810), (4333610, 4038613), (657645, 7628546), (2754797, 5531394), (143211, 786432), (658157, 7628034), (656108, 7634179), (656104, 7634179), (656112, 7634179), (656096, 7634179), (658156, 7632131), (660204, 7630083), (664296, 7625987), (688872, 7634179), (721632, 7634179), (1715691, 262656)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30640

theorem PEqualNP.Outside.L_lib_30640 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 7], [7, 8], [18, 19], [9, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [8, 9, 19], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30640.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
