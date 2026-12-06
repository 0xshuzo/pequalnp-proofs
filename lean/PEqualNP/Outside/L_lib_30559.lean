import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30559

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 18 ∧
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
  a.testBit 12 && b.testBit 18 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 6, 2, 6, 0, 0, 7, 4, 8, 5, 9, 10, 6, 6, 11, 12, 13, 0, 14, 15, 16, 17, 18]), (22, [0, 19, 20, 19, 21, 22, 22, 22, 22, 22, 0, 23, 19, 19, 24, 25, 26, 19, 22, 22, 22, 22, 0]), (14, [27, 28, 0, 0, 29, 27, 30, 27, 31, 27, 32, 27, 28, 33, 0, 34, 35, 3, 27, 36, 37, 38, 39]), (3, [40, 41, 42, 0, 0, 43, 44, 45, 46, 47, 48, 49, 41, 41, 50, 51, 52, 0, 53, 54, 55, 56, 57]), (5, [58, 59, 60, 59, 61, 0, 0, 0, 62, 63, 64, 65, 59, 59, 66, 67, 68, 59, 69, 70, 71, 72, 73]), (7, [74, 75, 76, 75, 77, 78, 78, 0, 0, 0, 79, 80, 75, 75, 81, 82, 83, 75, 78, 78, 78, 84, 85])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(143370, 8228853), (669002, 6654645), (144650, 8227573), (144394, 8227829), (2134709, 1994058), (159754, 8228853), (176138, 8196085), (208906, 8163317), (2134709, 1992010), (668938, 7703285), (1193226, 7178997), (2241546, 6130677), (4338698, 4033525), (4338346, 1936725), (143371, 8225780), (176143, 8127472), (176143, 8127456), (143371, 8227828), (143371, 8242164), (208911, 8160240), (176143, 8193008), (167948, 8155107), (20482, 8359933), (167948, 8155123), (554306, 6785725), (29954, 8358653), (29698, 8358909), (28674, 8359933), (200716, 8187891), (167948, 8220659), (554242, 7834365), (1078530, 7310077)]
private def lf_1 : List (Nat × Nat) := [(2126850, 6261757), (4224002, 4164605), (36877, 8284146), (12298, 8228853), (36876, 8286195), (2134701, 1992018), (537930, 6654645), (2134669, 1992050), (13578, 8227573), (2134541, 1992178), (13322, 8227829), (38924, 8284146), (28682, 8228853), (45066, 8196085), (77834, 8163317), (2134709, 1860938), (537866, 7703285), (1062154, 7178997), (2110474, 6130677), (4207626, 4033525), (144778, 362549), (143402, 8228821), (144778, 360500), (177550, 262192), (144682, 8227541), (144778, 6654517), (144426, 8227797), (144778, 362548), (159786, 8228821), (210318, 294960), (177550, 327728), (177550, 262176)]
private def lf_2 : List (Nat × Nat) := [(668970, 7703253), (1193258, 7178965), (2241578, 6130645), (4338730, 4033493), (2242058, 1935605), (143530, 8228693), (2241035, 1933556), (2273807, 1835248), (2273807, 1835232), (144554, 8227669), (2241035, 1935604), (159914, 8228693), (2306575, 1868016), (2273807, 1900784), (2241706, 6130517), (4338858, 4033365)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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

end PEqualNP.Outside.L_lib_30559

theorem PEqualNP.Outside.L_lib_30559 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30559.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
