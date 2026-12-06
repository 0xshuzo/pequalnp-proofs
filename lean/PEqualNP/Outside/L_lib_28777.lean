import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28777

abbrev Graph := ℕ → List ℕ

def Walks (m : Graph) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧
    (∀ i j, p i ≠ q j)

def Closed (g : Graph) (s : List ℕ) : Prop :=
  ∀ v ∈ s, ∃ w ∈ g v, w ∈ s

instance (g : Graph) (s : List ℕ) : Decidable (Closed g s) := by
  unfold Closed
  infer_instance

theorem stay {g : Graph} {s : List ℕ} {x : ℕ} (hx : x ∈ s) (h : Closed g s) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i+1) ∈ g (p i)) ∧ ∀ i, p i ∈ s := by
  classical
  let step (v : {v // v ∈ s}) : {w // w ∈ s} :=
    ⟨(h v v.property).choose, (h v v.property).choose_spec.2⟩
  let f : ℕ → {v // v ∈ s} := Nat.rec ⟨x, hx⟩ (fun _ => step)
  refine ⟨fun i => (f i).val, rfl, ?_, fun i => (f i).property⟩
  intro i
  change (h (f i).val (f i).property).choose ∈ g (f i).val
  exact (h (f i).val (f i).property).choose_spec.1

inductive Cert where
  | leaf (a b : ℕ)
  | split (v : ℕ) (branches : List (ℕ × Cert))

def vertices (mask : ℕ) := (List.range 11).filter mask.testBit

def extend (g : Graph) (v w : ℕ) : Graph :=
  fun u => if u = v then w :: g u else g u

def rest (v : ℕ) (bs : List (ℕ × Cert)) :=
  (List.range 11).filter (fun w => w != v && !(bs.map Prod.fst).contains w)

def valid : ℕ → Graph → Cert → Bool
  | 0, _, _ => false
  | _+1, g, .leaf a b =>
    let s := vertices a
    let t := vertices b
    decide (0 ∈ s ∧ 10 ∈ t ∧ (∀ v ∈ s, v ∉ t) ∧ Closed g s ∧ Closed g t)
  | n+1, g, .split v bs =>
    decide (v < 11 ∧ (rest v bs).length ≤ 2) &&
      bs.all (fun e => valid n (extend g v e.1) e.2)

theorem sound {m : Graph}
    (hm : ∀ v, v < 11 → (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (n : ℕ) (g : Graph) (c : Cert) (hg : ∀ v w, w ∈ g v → w ∈ m v)
    (hc : valid n g c = true) : Walks m := by
  induction n generalizing c g with
  | zero => cases hc
  | succ n ih =>
    cases c with
    | leaf a b =>
      obtain ⟨hs, ht, hd, ha, hb⟩ := of_decide_eq_true hc
      obtain ⟨p, hp, ep, sp⟩ := stay hs ha
      obtain ⟨q, hq, eq', sq⟩ := stay ht hb
      exact ⟨p, q, hp, hq, fun i => ⟨hg _ _ (ep i), hg _ _ (eq' i)⟩,
        fun i j h => hd _ (sp i) (h ▸ sq j)⟩
    | split v bs =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hv, hr⟩, hall⟩ := hc
      obtain ⟨hw, hcard⟩ := hm v hv
      have hit : ∃ e ∈ bs, e.1 ∈ m v := by
        by_contra! h
        have sub : (m v).toFinset ⊆ (rest v bs).toFinset := by
          intro w hmem
          have he := List.mem_toFinset.mp hmem
          obtain ⟨hlt, hne⟩ := hw w he
          have hn : w ∉ bs.map Prod.fst := by
            intro hm'
            obtain ⟨e, heb, rfl⟩ := List.mem_map.mp hm'
            exact h e heb he
          simp [rest, hlt, hne, hn]
        have hle := Finset.card_le_card sub
        have hlen := List.toFinset_card_le (rest v bs)
        omega
      obtain ⟨e, heb, he⟩ := hit
      apply ih _ _ _ (hall e heb)
      intro u w h
      by_cases hu : u = v
      · subst u
        rcases (by simpa [extend] using h : w = e.1 ∨ w ∈ g v) with rfl | hw'
        · exact he
        · exact hg _ _ hw'
      · exact hg _ _ (by simpa [extend, hu] using h)

def node0 : Cert := .split 6 [(1, .leaf 273 1774), (2, .leaf 273 1774), (3, .leaf 273 1774), (4, .leaf 551 1240), (5, .leaf 273 1774), (7, .leaf 273 1774), (9, .leaf 273 1774), (10, .leaf 273 1774)]
def node1 : Cert := .split 2 [(0, node0), (1, .leaf 81 1966), (3, .leaf 81 1966), (5, .leaf 81 1966), (7, .leaf 81 1966), (8, .leaf 81 1966), (9, .leaf 81 1966), (10, .leaf 81 1966)]
def node2 : Cert := .split 3 [(0, .leaf 9 2038), (1, .leaf 709 1306), (2, .leaf 77 1970), (4, .leaf 709 1306), (6, .leaf 73 1974), (8, .leaf 709 1306), (9, .leaf 589 1458), (10, .leaf 709 1306)]
def node3 : Cert := .split 6 [(1, .leaf 257 1790), (2, .leaf 257 1790), (3, .leaf 257 1790), (4, .leaf 257 1790), (5, .leaf 257 1790), (7, .leaf 257 1790), (9, .leaf 257 1790), (10, .leaf 257 1790)]
def node4 : Cert := .split 8 [(2, .leaf 3 2044), (3, .leaf 3 2044), (4, .leaf 3 2044), (5, .leaf 3 2044), (6, .leaf 3 2044), (7, .leaf 3 2044), (9, .leaf 3 2044), (10, .leaf 3 2044)]
def node5 : Cert := .split 6 [(1, .leaf 409 1638), (2, .leaf 409 1638), (3, .leaf 7 1784), (4, .leaf 7 1784), (5, .leaf 7 1784), (7, .leaf 7 1784), (9, .leaf 7 1784), (10, .leaf 7 1784)]
def node6 : Cert := .split 2 [(0, node5), (1, .leaf 217 1830), (3, .leaf 627 1420), (5, .leaf 217 1830), (7, .leaf 627 1420), (8, .leaf 217 1830), (9, .leaf 217 1830), (10, .leaf 217 1830)]
def node7 : Cert := .split 9 [(0, .leaf 547 1500), (1, .leaf 547 1500), (3, .leaf 553 1494), (4, node6), (5, .leaf 547 1500), (6, .leaf 611 1436), (7, .leaf 649 1398), (8, .leaf 803 1180)]
def node8 : Cert := .split 4 [(0, .leaf 153 1894), (1, .leaf 155 1892), (2, node7), (3, .leaf 71 1720), (5, .leaf 71 1720), (7, .leaf 71 1720), (9, .leaf 71 1720), (10, .leaf 71 1720)]
def node9 : Cert := .split 6 [(1, .leaf 393 1654), (2, .leaf 393 1654), (3, .leaf 803 1244), (4, .leaf 393 1654), (5, .leaf 393 1654), (7, .leaf 803 1244), (9, .leaf 393 1654), (10, .leaf 393 1654)]
def node10 : Cert := .split 9 [(0, .leaf 547 1500), (1, .leaf 547 1500), (3, .leaf 553 1494), (4, .leaf 563 1484), (5, .leaf 547 1500), (6, .leaf 611 1436), (7, .leaf 649 1398), (8, node9)]
def node11 : Cert := .split 4 [(0, node10), (1, .leaf 393 1590), (2, .leaf 393 1590), (3, .leaf 71 1720), (5, .leaf 71 1720), (7, .leaf 71 1720), (9, .leaf 71 1720), (10, .leaf 71 1720)]
def node12 : Cert := .split 7 [(0, .leaf 137 1910), (1, .leaf 139 1908), (2, .leaf 205 1842), (3, .leaf 137 1910), (4, node8), (5, .leaf 163 1876), (6, .leaf 201 1846), (8, node11)]
def node13 : Cert := .split 6 [(1, .leaf 393 1654), (2, .leaf 393 1654), (3, .leaf 263 1784), (4, .leaf 263 1784), (5, .leaf 263 1784), (7, .leaf 263 1784), (9, .leaf 263 1784), (10, .leaf 263 1784)]
def node14 : Cert := .split 7 [(0, .leaf 137 1910), (1, .leaf 139 1908), (2, .leaf 205 1842), (3, .leaf 137 1910), (4, .leaf 217 1830), (5, .leaf 163 1876), (6, .leaf 201 1846), (8, node13)]
def node15 : Cert := .split 7 [(0, .leaf 137 1910), (1, .leaf 139 1908), (2, .leaf 205 1842), (3, .leaf 137 1910), (4, .leaf 217 1830), (5, .leaf 163 1876), (6, .leaf 201 1846), (8, .leaf 393 1574)]
def node16 : Cert := .split 2 [(0, .leaf 7 2040), (1, .leaf 7 2040), (3, .leaf 45 2000), (5, .leaf 39 2008), (7, .leaf 647 1360), (8, node14), (9, .leaf 519 1528), (10, node15)]
def node17 : Cert := .split 8 [(2, node12), (3, .leaf 71 1976), (4, .leaf 71 1976), (5, .leaf 71 1976), (6, node16), (7, .leaf 71 1976), (9, .leaf 71 1976), (10, .leaf 71 1976)]
def node18 : Cert := .split 5 [(0, .leaf 41 2006), (1, .leaf 717 1330), (2, node17), (3, .leaf 41 2006), (4, .leaf 717 1330), (6, .leaf 105 1942), (8, .leaf 717 1330), (10, .leaf 717 1330)]
def node19 : Cert := .split 6 [(1, .leaf 393 1654), (2, .leaf 393 1654), (3, .leaf 807 1240), (4, .leaf 393 1654), (5, .leaf 393 1654), (7, .leaf 807 1240), (9, .leaf 393 1654), (10, .leaf 393 1654)]
def node20 : Cert := .split 7 [(0, .leaf 137 1910), (1, .leaf 139 1908), (2, .leaf 205 1842), (3, .leaf 137 1910), (4, .leaf 217 1830), (5, .leaf 163 1876), (6, .leaf 201 1846), (8, node19)]
def node21 : Cert := .split 2 [(0, .leaf 551 1496), (1, .leaf 551 1496), (3, .leaf 67 1708), (5, .leaf 67 1708), (7, .leaf 67 1708), (8, node20), (9, .leaf 67 1708), (10, .leaf 67 1708)]
def node22 : Cert := .split 8 [(2, .leaf 67 1980), (3, .leaf 67 1980), (4, .leaf 67 1980), (5, .leaf 67 1980), (6, node21), (7, .leaf 67 1980), (9, .leaf 67 1980), (10, .leaf 67 1980)]
def node23 : Cert := .split 5 [(0, .leaf 41 2006), (1, .leaf 717 1330), (2, .leaf 109 1938), (3, .leaf 41 2006), (4, .leaf 717 1330), (6, .leaf 105 1942), (8, .leaf 717 1330), (10, .leaf 717 1330)]
def node24 : Cert := .split 1 [(0, node4), (2, node18), (4, .leaf 621 1426), (6, node22), (7, .leaf 621 1426), (8, .leaf 621 1426), (9, node23), (10, .leaf 621 1426)]
def node25 : Cert := .split 0 [(2, .leaf 69 1978), (4, node1), (5, .leaf 613 1434), (6, .leaf 65 1982), (7, node2), (8, node3), (9, .leaf 581 1466), (10, node24)]

end PEqualNP.Outside.L_lib_28777

open PEqualNP.Outside.L_lib_28777

theorem PEqualNP.Outside.L_lib_28777 : (let N : List (List ℕ) := [[1, 3], [3, 5], [4, 6], [5, 7], [6, 8], [7, 9], [0, 8], [9, 10], [0, 1], [2, 10], [2, 4]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  apply sound (m := fun v => M.getD v []) (fun v hv => (h v hv).2)
    10 (fun v => N.getD v []) node25
  · intro v w hw
    by_cases hv : v < 11
    · exact (h v hv).1 w hw
    · have hn : N.length ≤ v := by change 11 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hw
  · decide +kernel
