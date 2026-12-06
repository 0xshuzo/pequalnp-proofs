import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring

open Finset

namespace PEqualNP.Outside.L_lib_2085

private abbrev Vertex (n : ℕ) := Finset (Fin n)

private def pairs (n : ℕ) : Finset (Vertex n) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

private def bottoms {n : ℕ} (p : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => Disjoint x p)

private def tops {n : ℕ} (p : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => p ⊆ x)

private theorem pairSum {n : ℕ} (F : Vertex n → ℕ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F {i,j}) =
      ∑ p ∈ pairs n, F p := by
  classical
  let indices := (Finset.univ : Finset (Fin n × Fin n)).filter (fun z => z.1 < z.2)
  calc
    _ = ∑ z ∈ indices, F {z.1,z.2} := by
      simp [indices, Finset.sum_filter, Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_bij (fun z _ => {z.1,z.2})
      · intro z hz
        have h : z.1 < z.2 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h.ne⟩
      · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
        have h₁ : a < b := (Finset.mem_filter.mp hab).2
        have h₂ : c < d := (Finset.mem_filter.mp hcd).2
        have ha : a = c ∨ a = d := by
          simpa using (show a ∈ ({c,d} : Vertex n) from h ▸ Finset.mem_insert_self _ _)
        have hb : b = c ∨ b = d := by
          simpa using (show b ∈ ({c,d} : Vertex n) from h ▸ Finset.mem_insert_of_mem (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
      · intro p hp
        obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩
        · exact ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, by
            ext x
            simp [or_comm]⟩
      · intro z hz
        rfl

private theorem sumByTop {n : ℕ} (p : Vertex n) (F : Vertex n → ℕ) :
    (∑ x ∈ bottoms p, F (x ∪ p)) = ∑ y ∈ tops p, F y := by
  apply Finset.sum_bij (fun x _ => x ∪ p)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩
  · intro x hx y hy e
    have h₁ := Finset.disjoint_left.mp (Finset.mem_filter.mp hx).2
    have h₂ := Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2
    ext z
    have ez := Finset.ext_iff.mp e z
    simp only [Finset.mem_union] at ez
    by_cases hz : z ∈ p
    · have hnx : z ∉ x := fun h => h₁ h hz
      have hny : z ∉ y := fun h => h₂ h hz
      simp [hnx, hny]
    · simpa [hz] using ez
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨y \ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact Finset.disjoint_left.mpr fun z hz hp => (Finset.mem_sdiff.mp hz).2 hp
    · exact Finset.sdiff_union_of_subset hy'
  · intro x hx
    rfl

private theorem sumByBottomVertex {n : ℕ} (F : Vertex n → ℕ) :
    (∑ p ∈ pairs n, ∑ x ∈ bottoms p, F x) =
      ∑ x : Vertex n, (n - x.card).choose 2 * F x := by
  classical
  simp only [bottoms, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have sets : (pairs n).filter (fun p => Disjoint x p) =
      ((Finset.univ : Vertex n) \ x).powersetCard 2 := by
    ext p
    simp only [mem_filter, pairs, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc, hd⟩
      exact ⟨fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp hd h hz⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hc, disjoint_left.mpr fun z hx hp => (mem_sdiff.mp (hs hp)).2 hx⟩
  rw [sets]
  simp [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ x)]

private theorem sumByTopVertex {n : ℕ} (F : Vertex n → ℕ) :
    (∑ p ∈ pairs n, ∑ x ∈ bottoms p, F (x ∪ p)) =
      ∑ x : Vertex n, x.card.choose 2 * F x := by
  classical
  simp only [sumByTop, tops, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have sets : (pairs n).filter (fun p => p ⊆ x) = x.powersetCard 2 := by
    ext p
    simp [pairs, and_comm]
  rw [sets]
  simp [Finset.card_powersetCard]

private theorem degreeBalance (a b n : ℕ) (hn : 2 ≤ n) (h : a+b=n) :
    b.choose 2 * (n-2+2*a) + a.choose 2 * (n-2+2*b) = (n-2)*n.choose 2 := by
  have hc : (a : ℚ) + (b : ℚ) = (n : ℚ) := by exact_mod_cast h
  apply_mod_cast (show
    (b.choose 2 : ℚ) * ((n-2 : ℕ) + 2*(a : ℚ)) +
      (a.choose 2 : ℚ) * ((n-2 : ℕ) + 2*(b : ℚ)) =
        ((n-2 : ℕ) : ℚ) * (n.choose 2 : ℚ) from by
    rw [Nat.cast_sub hn, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, ← hc]
    ring)

private theorem chargeEq (a b : ℕ) :
    4 * min a b + Nat.dist a b = a + b + 2 * min a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_max_sub_min, min_eq_left h, max_eq_right h]
    omega
  · rw [Nat.dist_eq_max_sub_min, min_eq_right h, max_eq_left h]
    omega

private def charge {n : ℕ} (w : Vertex n → ℕ) (p : Vertex n) : ℕ :=
  ∑ x ∈ bottoms p, (4 * min (w x) (w (x ∪ p)) + Nat.dist (w x) (w (x ∪ p)))

private theorem chargeBound {n : ℕ} (hn : 3 ≤ n) (w : Vertex n → ℕ) :
    (∑ p ∈ pairs n, charge w p) ≤ n.choose 2 * ∑ x, w x := by
  let d := n-2
  -- The other coordinates split between the bottom and the complement of the top.
  -- Each class supplies that many copies of its endpoint to bound the minimum.
  have weight (p : Vertex n) (hp : p ∈ pairs n) (x : Vertex n) (hx : x ∈ bottoms p) :
      d * (4 * min (w x) (w (x ∪ p)) + Nat.dist (w x) (w (x ∪ p))) ≤
        (d+2*x.card)*w x + (d+2*(n-(x ∪ p).card))*w (x ∪ p) := by
    have hp' : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hc : (x ∪ p).card = x.card + 2 := by
      rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hx).2, hp']
    have hle : (x ∪ p).card ≤ n := by simpa using Finset.card_le_univ (x ∪ p)
    have hd : d = x.card + (n - (x ∪ p).card) := by dsimp [d]; omega
    have hM : d * min (w x) (w (x ∪ p)) ≤
        x.card * w x + (n - (x ∪ p).card) * w (x ∪ p) := by
      rw [hd, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
        (Nat.mul_le_mul_left _ (min_le_right _ _))
    rw [chargeEq]
    calc
      _ = d * (w x + w (x ∪ p)) + 2 * (d * min (w x) (w (x ∪ p))) := by ring
      _ ≤ d * (w x + w (x ∪ p)) +
          2 * (x.card * w x + (n - (x ∪ p).card) * w (x ∪ p)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hM) _
      _ = _ := by ring
  have h : d * (∑ p ∈ pairs n, charge w p) ≤ d * (n.choose 2 * ∑ x, w x) := calc
    _ ≤ ∑ p ∈ pairs n, ∑ x ∈ bottoms p,
          ((d+2*x.card)*w x + (d+2*(n-(x ∪ p).card))*w (x ∪ p)) := by
      simp only [charge, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun x hx => weight p hp x hx
    _ = (∑ x : Vertex n, (n-x.card).choose 2 * ((d+2*x.card)*w x)) +
        ∑ x : Vertex n, x.card.choose 2 * ((d+2*(n-x.card))*w x) := by
      simp only [Finset.sum_add_distrib]
      rw [sumByBottomVertex, sumByTopVertex (fun x => (d+2*(n-x.card))*w x)]
    _ = d * (n.choose 2 * ∑ x, w x) := by
      -- At a fixed vertex the bottom and top coefficients have the same total at every rank.
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hx : x.card ≤ n := by simpa using Finset.card_le_univ x
      have eq := degreeBalance x.card (n-x.card) n (by omega) (by omega)
      simp only [d]
      rw [← mul_assoc, ← mul_assoc, ← add_mul, eq, mul_assoc]
  exact Nat.le_of_mul_le_mul_left h (by dsimp [d]; omega)

open scoped Sym2

private def cubeGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := (x ⊆ y ∧ y.card = x.card + 2) ∨ (y ⊆ x ∧ x.card = y.card + 2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; simp⟩

private theorem reachSmall {n : ℕ} (x : Vertex n) :
    ∃ z : Vertex n, z.card = x.card % 2 ∧ (cubeGraph n).Reachable x z := by
  suffices desc : ∀ k, ∀ x : Vertex n, x.card = k →
      ∃ z, z.card = k % 2 ∧ (cubeGraph n).Reachable x z from desc _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hcard
    by_cases small : k < 2
    · exact ⟨x, by omega, .rfl⟩
    · obtain ⟨p, hp, hp2⟩ := Finset.exists_subset_card_eq (show 2 ≤ x.card by omega)
      let y := x \ p
      have hy : y.card = k - 2 := by rw [Finset.card_sdiff_of_subset hp, hp2, hcard]
      have step : (cubeGraph n).Adj x y :=
        .inr ⟨Finset.sdiff_subset, by omega⟩
      obtain ⟨z, hz, r⟩ := ih (k-2) (by omega) y hy
      exact ⟨z, by omega, step.reachable.trans r⟩

private theorem reachSingletons {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cubeGraph n).Reachable ({i} : Vertex n) {j} := by
  by_cases e : i = j
  · subst j
    exact .rfl
  have size : ({i,j} : Vertex n).card < (Finset.univ : Vertex n).card := by
    simp [Finset.card_pair e, show 2 < n by omega]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  let t : Vertex n := insert k {i,j}
  have hcard : t.card = 3 := by
    rw [Finset.card_insert_of_notMem hk, Finset.card_pair e]
  have si : (cubeGraph n).Adj {i} t :=
    .inl ⟨by simp [t], by simp [hcard]⟩
  have sj : (cubeGraph n).Adj {j} t :=
    .inl ⟨by simp [t], by simp [hcard]⟩
  exact si.reachable.trans sj.reachable.symm

private theorem reachParity {n : ℕ} (hn : 3 ≤ n) (x y : Vertex n)
    (h : x.card % 2 = y.card % 2) : (cubeGraph n).Reachable x y := by
  obtain ⟨a, ha, hx⟩ := reachSmall x
  obtain ⟨b, hb, hy⟩ := reachSmall y
  have cardEqual : a.card = b.card := ha.trans (h.trans hb.symm)
  have small : a.card ≤ 1 := by omega
  have between : (cubeGraph n).Reachable a b := by
    by_cases zero : a.card = 0
    · have h₁ := Finset.card_eq_zero.mp zero
      have h₂ := Finset.card_eq_zero.mp (cardEqual.symm.trans zero)
      rw [h₁,h₂]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show b.card = 1 by omega)
      exact reachSingletons hn i j
  exact hx.trans (between.trans hy.symm)

private def faceEdge {n : ℕ} (z : Σ _p : Vertex n, Vertex n) : Sym2 (Vertex n) :=
  s(z.2, z.2 ∪ z.1)

private theorem faceEdgeInj (n : ℕ) :
    Set.InjOn (@faceEdge n) ↑((pairs n).sigma bottoms) := by
  rintro ⟨p,x⟩ hp ⟨q,y⟩ hq eq
  have hp' := Finset.mem_sigma.mp hp
  have hq' := Finset.mem_sigma.mp hq
  have cp := (Finset.mem_powersetCard.mp hp'.1).2
  have cq := (Finset.mem_powersetCard.mp hq'.1).2
  have dx := (Finset.mem_filter.mp hp'.2).2
  have dy := (Finset.mem_filter.mp hq'.2).2
  change s(x, x ∪ p) = s(y, y ∪ q) at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl, e⟩ | ⟨e₁,e₂⟩
  · have a : (x ∪ p) \ x = p := Finset.union_sdiff_cancel_left dx
    have b : (x ∪ q) \ x = q := Finset.union_sdiff_cancel_left dy
    have hpq := a.symm.trans ((congrArg (fun s : Vertex n => s \ x) e).trans b)
    subst q
    rfl
  · have h₁ : x.card = (y ∪ q).card := congrArg Finset.card e₁
    have h₂ : (x ∪ p).card = y.card := congrArg Finset.card e₂
    rw [Finset.card_union_of_disjoint dy, cq] at h₁
    rw [Finset.card_union_of_disjoint dx, cp] at h₂
    change x.card = y.card + 2 at h₁
    change x.card + 2 = y.card at h₂
    exact False.elim (by omega)

private theorem memFaceEdges {n : ℕ} {e : Sym2 (Vertex n)}
    (h : e ∈ (cubeGraph n).edgeSet) :
    e ∈ ((pairs n).sigma bottoms).image faceEdge := by
  classical
  induction e using Sym2.inductionOn with
  | hf x y =>
    have build {u v : Vertex n} (hs : u ⊆ v) (hc : v.card = u.card+2) :
        s(u,v) ∈ ((pairs n).sigma bottoms).image faceEdge := by
      let p := v \ u
      have hp : p ∈ pairs n := Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_sdiff_of_subset hs, hc]; omega⟩
      have hu : u ∈ bottoms p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_left.mpr fun z hz hp => (Finset.mem_sdiff.mp hp).2 hz⟩
      refine Finset.mem_image.mpr ⟨⟨p,u⟩, Finset.mem_sigma.mpr ⟨hp,hu⟩, ?_⟩
      change s(u,u ∪ p) = s(u,v)
      rw [Finset.union_comm, Finset.sdiff_union_of_subset hs]
    change (x ⊆ y ∧ y.card = x.card + 2) ∨ (y ⊆ x ∧ x.card = y.card + 2) at h
    rcases h with ⟨hs,hc⟩ | ⟨hs,hc⟩
    · exact build hs hc
    · rw [Sym2.eq_swap]
      exact build hs hc

private def edgeWeight {n : ℕ} (w : Vertex n → ℕ) : Sym2 (Vertex n) → ℕ :=
  Sym2.lift ⟨fun x y => Nat.dist (w x) (w y), fun _ _ => Nat.dist_comm _ _⟩

private theorem walkWeight {n : ℕ} (w : Vertex n → ℕ) {x y : Vertex n}
    (p : (cubeGraph n).Walk x y) (nodup : p.edges.Nodup) :
    Nat.dist (w x) (w y) ≤ ∑ e ∈ p.edges.toFinset, edgeWeight w e := by
  classical
  induction p with
  | nil => simp [Nat.dist]
  | @cons u v z adj tail ih =>
    simp only [SimpleGraph.Walk.edges_cons] at nodup
    have nd := List.nodup_cons.mp nodup
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    rw [Finset.sum_insert (fun h => nd.1 (List.mem_toFinset.mp h))]
    exact (Nat.dist.triangle_inequality _ _ _).trans (Nat.add_le_add_left (ih nd.2) _)

private def spread {n : ℕ} (w : Vertex n → ℕ) : ℕ :=
  ∑ p ∈ pairs n, ∑ x ∈ bottoms p, Nat.dist (w x) (w (x ∪ p))

private theorem paritySpread {n : ℕ} (hn : 3 ≤ n) (w : Vertex n → ℕ)
    (x y : Vertex n) (h : x.card % 2 = y.card % 2) : Nat.dist (w x) (w y) ≤ spread w := by
  classical
  -- A simple path uses each face diagonal at most once.
  obtain ⟨p, hp⟩ := (reachParity hn x y h).exists_isPath
  have sub : p.edges.toFinset ⊆ ((pairs n).sigma bottoms).image faceEdge := by
    intro e he
    apply memFaceEdges
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  calc
    _ ≤ ∑ e ∈ p.edges.toFinset, edgeWeight w e := walkWeight w p hp.isTrail.edges_nodup
    _ ≤ ∑ e ∈ ((pairs n).sigma bottoms).image faceEdge, edgeWeight w e :=
      Finset.sum_le_sum_of_subset sub
    _ = _ := by
      rw [Finset.sum_image (faceEdgeInj n), Finset.sum_sigma]
      rfl

private theorem pairBottoms {n : ℕ} (i j : Fin n) :
    (Finset.univ.filter (fun x : Vertex n => i ∉ x ∧ j ∉ x)) = bottoms {i,j} := by
  ext x
  simp [bottoms, Finset.disjoint_right]

private theorem pairTop {n : ℕ} (x : Vertex n) (i j : Fin n) :
    insert i (insert j x) = x ∪ {i,j} := by
  ext z
  simp

end PEqualNP.Outside.L_lib_2085

open PEqualNP.Outside.L_lib_2085

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_2085 : (
  ∀ n : Nat, 3 ≤ n →
    let W := Finset (Fin n)
    ∀ w : W → Nat,
      let faces := fun (i j : Fin n) => Finset.univ.filter (fun x : W => i ∉ x ∧ j ∉ x)
      let top := fun (x : W) (i j : Fin n) => insert i (insert j x)
      let mass := ∑ x, w x
      let charge := fun (i j : Fin n) => ∑ x ∈ faces i j,
        (4 * min (w x) (w (top x i j)) + Nat.dist (w x) (w (top x i j)))
      let cap := fun (i j : Fin n) => ∑ x ∈ faces i j,
        min (min (w x) (w (top x i j))) (w (insert i x) + w (insert j x))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), charge i j) ≤
        n.choose 2 * mass ∧
      (∀ k : Nat, (∀ i j : Fin n, i < j → k ≤ cap i j) →
        4*k ≤ mass ∧ ∀ x y : W, x.card % 2 = y.card % 2 →
          Nat.dist (w x) (w y) ≤ n.choose 2 * (mass - 4*k))
  ) := by
  intro n hn
  dsimp only
  intro w
  have total : (∑ p ∈ pairs n, charge w p) ≤ n.choose 2 * ∑ x, w x := chargeBound hn w
  constructor
  · simp only [pairBottoms, pairTop]
    change (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      charge w {i,j}) ≤ _
    rw [pairSum]
    exact total
  intro k hcap
  -- Every charge pays for four times the capacity and for the endpoint difference.
  have localBound (p : Vertex n) (hp : p ∈ pairs n) :
      4*k + (∑ x ∈ bottoms p, Nat.dist (w x) (w (x ∪ p))) ≤ charge w p := by
    have fromOrdered (i j : Fin n) (hij : i < j) : k ≤
        ∑ x ∈ bottoms {i,j}, min (w x) (w (x ∪ {i,j})) := by
      have hc := hcap i j hij
      simp only [pairBottoms, pairTop] at hc
      exact hc.trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    have bound : k ≤ ∑ x ∈ bottoms {i,j}, min (w x) (w (x ∪ {i,j})) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact fromOrdered i j h
      · have swap : ({j,i} : Vertex n) = {i,j} := by ext x; simp [or_comm]
        simpa [swap] using fromOrdered j i h
    rw [charge, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 bound) _
  have hs := Finset.sum_le_sum (fun p hp => localBound p hp)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have pairCard : (pairs n).card = n.choose 2 := by simp [pairs, Finset.card_powersetCard]
  rw [pairCard] at hs
  change n.choose 2 * (4*k) + spread w ≤ _ at hs
  have combined := hs.trans total
  have hc : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hmass : 4*k ≤ ∑ x, w x := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans combined) hc
  refine ⟨hmass, ?_⟩
  intro x y heq
  have balance := Nat.mul_sub_left_distrib (n.choose 2) (∑ x, w x) (4*k)
  exact (paritySpread hn w x y heq).trans (by omega)
