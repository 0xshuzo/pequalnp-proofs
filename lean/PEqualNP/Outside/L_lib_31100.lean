import Mathlib

namespace PEqualNP.Outside.L_lib_31100

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [18, 21], [1, 22], [19, 23], [3, 24], [19, 25], [5, 26], [19, 27], [7, 28], [19, 29], [9, 30], [19, 31], [11, 32], [19, 33], [13, 34], [19, 35], [15, 36], [19, 37], [17, 38], [19, 39], [19, 20]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 40).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 40) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 40 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(0, [0,0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,1]), (1, [39,0,0,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,2,0]), (38, [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,0,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,0,0])]]

def leaves : List (List (Nat × Nat)) := [
  [(824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (549758959618, 549752668157), (549758959618, 549752668157), (824635031554, 137435414525), (824635031554, 137437511677), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525), (824635031554, 137435414525)],
  [(824635031554, 137435414525), (824635031554, 137435414525), (549758959618, 549752668157), (549758959618, 549752668157), (3, 1099511103484), (10, 1099511627749), (50, 1099511627653), (34, 1099511627677), (194, 1099511627293), (130, 1099511627389), (770, 1099511625853), (514, 1099511626237), (3074, 1099511620093), (2050, 1099511621629), (12290, 1099511597053), (8194, 1099511603197), (49154, 1099511504893), (32770, 1099511529469), (196610, 1099511398397), (131074, 1099511496701), (786435, 1099510710268), (524291, 1099511103484), (3145730, 1099508482045), (2097154, 1099509530621), (4718595, 1099496423420), (8388618, 824641847301), (17301507, 1099460771836), (33554466, 824667013149), (67633155, 1099309776892), (134217858, 824767676541), (268959747, 1098705797116), (536871426, 825170330109)],
  [(1074266115, 1096289878012), (2147485698, 826780944381), (4295491587, 1086626201596), (8589942786, 833223401469), (17180393475, 1047971495932), (34359771138, 858993229821), (68720001027, 893352673276), (137439084546, 962072543229), (549756338178, 549755289597), (274877906946, 824633720829), (549756338179, 549752143868), (274877906954, 824633720805), (274877906994, 824633720709), (274877906978, 824633720733), (274877907138, 824633720349), (274877907074, 824633720445), (274877907714, 824633718909), (274877907458, 824633719293), (274877910018, 824633713149), (274877908994, 824633714685), (274877919234, 824633690109), (274877915138, 824633696253), (274877956098, 824633597949), (274877939714, 824633622525), (274878103554, 687194537981), (274878038018, 687194636285), (274878169090, 687194374141), (274879217666, 687191228413), (274880004098, 824631623677), (549751619586, 549757911037), (274886295562, 549763940357), (274928238626, 549763940357)],
  [(274911461410, 549789106205), (275079233666, 549789106205), (275012124802, 549889769597), (275683213826, 549889769597), (275414778370, 550292423165), (278099134466, 550292423165), (277025392642, 551903037437), (287762817026, 551903037437), (283467849730, 558345494525), (326417547266, 558345494525), (309237678082, 584115322877), (481036468226, 584115322877), (412316991490, 687194636285)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (40, []) = entry at hc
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
private theorem cert_root : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 g_0 sub cert_root

end PEqualNP.Outside.L_lib_31100

theorem PEqualNP.Outside.L_lib_31100 : let N : List (List ℕ) := [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [18, 21], [1, 22], [19, 23], [3, 24], [19, 25], [5, 26], [19, 27], [7, 28], [19, 29], [9, 30], [19, 31], [11, 32], [19, 33], [13, 34], [19, 35], [15, 36], [19, 37], [17, 38], [19, 39], [19, 20]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31100.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
