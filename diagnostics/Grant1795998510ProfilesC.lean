import Mathlib
import PEqualNP.Outside.L_meta_33636

namespace TimedAdaptiveMatching.Dual

open Finset
variable {n : Nat}
abbrev Vertex (n : Nat) := Fin n
abbrev Edge (n : Nat) := Fin n × Fin n

def ends (e : Edge n) : Finset (Vertex n) := {e.1,e.2}

structure IsMatching (M : Finset (Edge n)) : Prop where
  ordered : ∀ e ∈ M, e.1 < e.2
  disjoint : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

lemma IsMatching.subset {M N : Finset (Edge n)} (h : IsMatching M) (sub : N ⊆ M) :
    IsMatching N := ⟨fun e he => h.ordered e (sub he),
      fun e he f hf => h.disjoint e (sub he) f (sub hf)⟩

lemma twoEnds {M : Finset (Edge n)} (h : IsMatching M) :
    (M.biUnion ends).card = M.card * 2 := by
  rw [Finset.card_biUnion]
  · calc
      ∑ e ∈ M, (ends e).card = ∑ _e ∈ M, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        simp [ends, ne_of_lt (h.ordered e he)]
      _ = _ := by simp
  · intro e he f hf hef
    exact h.disjoint e he f hf hef

def inside (M : Finset (Edge n)) (S : Finset (Vertex n)) :=
  M.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

lemma capacity {M : Finset (Edge n)} (h : IsMatching M) (S : Finset (Vertex n)) :
    (inside M S).card ≤ S.card / 2 := by
  have sub : (inside M S).biUnion ends ⊆ S := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    have sides := (mem_filter.mp he).2
    rcases (show v = e.1 ∨ v = e.2 by simpa [ends] using hv) with rfl | rfl
    · exact sides.1
    · exact sides.2
  have c := card_le_card sub
  have m : IsMatching (inside M S) := h.subset (filter_subset _ M)
  rw [twoEnds m] at c
  omega

lemma payVertices {M : Finset (Edge n)} (h : IsMatching M) (y : Vertex n → ℤ)
    (pos : ∀ v, 0 ≤ y v) :
    ∑ e ∈ M, (y e.1 + y e.2) ≤ ∑ v, y v := by
  calc
    _ = ∑ v ∈ M.biUnion ends, y v := by
      rw [sum_biUnion]
      · apply sum_congr rfl
        intro e he
        simp [ends, ne_of_lt (h.ordered e he)]
      · intro e he f hf hne
        exact h.disjoint e he f hf hne
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro v _ _
      exact pos v)

def cover (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (e : Edge n) : ℤ := ∑ S ∈ B, if e.1 ∈ S ∧ e.2 ∈ S then z S else 0

lemma paySets {M : Finset (Edge n)} (h : IsMatching M)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (pos : ∀ S ∈ B, 0 ≤ z S) :
    ∑ e ∈ M, cover B z e ≤ ∑ S ∈ B, (S.card / 2 : Nat) * z S := by
  unfold cover
  rw [sum_comm]
  apply sum_le_sum
  intro S hS
  have eq : (∑ e ∈ M, if e.1 ∈ S ∧ e.2 ∈ S then z S else 0) =
      ((inside M S).card : ℤ) * z S := by
    rw [← sum_filter]
    simp [inside, nsmul_eq_mul]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast capacity h S) (pos S hS)

def upper (s : Nat) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ) : ℤ :=
  s * d + (∑ v, y v) + ∑ S ∈ B, (S.card / 2 : Nat) * z S

theorem upperBound {A M : Finset (Edge n)} (h : IsMatching M) (sub : M ⊆ A)
    (w : Edge n → ℤ) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ A, w e ≤ d + (y e.1 + y e.2) + cover B z e) :
    ∑ e ∈ M, w e ≤ upper M.card d y B z := by
  calc
    _ ≤ ∑ e ∈ M, (d + (y e.1 + y e.2) + cover B z e) :=
      sum_le_sum (fun e he => cost e (sub he))
    _ = (M.card : ℤ) * d + (∑ e ∈ M, (y e.1 + y e.2)) + ∑ e ∈ M, cover B z e := by
      simp [sum_add_distrib, nsmul_eq_mul]
    _ ≤ _ := add_le_add (add_le_add (le_refl _) (payVertices h y hy)) (paySets h B z hz)

theorem certify {A Q : Finset (Edge n)} (w : Edge n → ℤ) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ A, w e ≤ d + (y e.1 + y e.2) + cover B z e)
    (tight : upper Q.card d y B z = ∑ e ∈ Q, w e) :
    ∀ M ⊆ A, IsMatching M → M.card = Q.card → ∑ e ∈ M, w e ≤ ∑ e ∈ Q, w e := by
  intro M hM hm hc
  have b := upperBound hm hM w d y B z hy hz cost
  simpa only [hc,tight] using b

end TimedAdaptiveMatching.Dual

namespace TimedAdaptiveMatching.Physical

open PEqualNP.Outside.L_meta_33636
open PEqualNP.Outside.L_meta_33636.Math
open Finset
open TimedAdaptiveMatching.Dual
abbrev Sample (k : Nat) (c : Bool) := (Fin (nr k c) → Bool) × (Fin (nc k c) → Bool)
abbrev Soft (k : Nat) (c : Bool) := Sample k c × Bool

theorem observed {k c} (hk : 2 ≤ k) (hc : c = true → 7 ≤ k)
    {f : Fn k c} (hf : eligible k c f) : IsMatching (probe k c f) := by
  obtain ⟨Q,sub,hQ,eq,_⟩ := classify_obs hk hc hf
  rw [eq]
  refine ⟨fun e he => ?_,hQ⟩
  exact (TM.Packed.pairs_mem e).mp (List.mem_toFinset.mp (sub he))

theorem attainableBelow {k c} (hk : 2 ≤ k) (hc : c = true → 7 ≤ k)
    {hard : List (Sample k c)} (ok : hardBad k c hard = false)
    {f : Fn k c} (fit : fits k c hard f) {s : Nat} (hs : s ≤ (probe k c f).card) :
    ∃ g, fits k c hard g ∧ (probe k c g).card = s ∧ probe k c g ⊆ probe k c f := by
  obtain ⟨U,sub,hu⟩ := Finset.exists_subset_card_eq hs
  have m := (observed hk hc fit.1).subset sub
  obtain ⟨g,hg,eq⟩ := exists_fits hk ok
    (sub.trans ((fits_iff_allowed hk hc ok fit.1).mp fit)) m.disjoint
  exact ⟨g,hg,eq.symm ▸ hu,eq.symm ▸ sub⟩

theorem physicalAbsent {k c} (hk : 2 ≤ k) (hc : c = true → 7 ≤ k)
    {hard : List (Sample k c)} (ok : hardBad k c hard = false)
    (y : Fin k → ℤ) (B : Finset (Finset (Fin k))) (z : Finset (Fin k) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ allowedEdges k c hard, (1 : ℤ) ≤
      0 + (y e.1 + y e.2) + cover B z e)
    (s : Nat) (b : upper s 0 y B z < s) :
    ¬ ∃ g, fits k c hard g ∧ (probe k c g).card = s := by
  rintro ⟨g,fit,hc'⟩
  have p := upperBound (observed hk hc fit.1) ((fits_iff_allowed hk hc ok fit.1).mp fit)
    (fun _ => (1 : ℤ)) 0 y B z hy hz cost
  simpa [hc'] using (not_le_of_gt b (by simpa [hc'] using p) : False)

theorem onLeaf {k c} (hk : 2 ≤ k) (hc : c = true → 7 ≤ k)
    (soft : List (Soft k c)) (leaf : Fn k c → Prop) (A : Finset (Edge k))
    (elig : ∀ g, leaf g → eligible k c g)
    (sub : ∀ g, leaf g → probe k c g ⊆ A)
    (w : Edge k → ℤ) (offset : ℤ)
    (affine : ∀ g, leaf g → (score k c soft g : ℤ) = offset + ∑ e ∈ probe k c g, w e)
    {f : Fn k c} (hf : leaf f)
    (d : ℤ) (y : Fin k → ℤ) (B : Finset (Finset (Fin k))) (z : Finset (Fin k) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ A, w e ≤ d + (y e.1 + y e.2) + cover B z e)
    (tight : upper (probe k c f).card d y B z + offset = score k c soft f) :
    ∀ g, leaf g → (probe k c g).card = (probe k c f).card →
      score k c soft g ≤ score k c soft f := by
  intro g hg heq
  have b := upperBound (observed hk hc (elig g hg)) (sub g hg) w d y B z hy hz cost
  rw [heq] at b
  have result : (score k c soft g : ℤ) ≤ (score k c soft f : ℤ) := calc
    _ = offset + (probe k c g).sum w := affine g hg
    _ ≤ offset + upper (probe k c f).card d y B z := add_le_add (le_refl _) b
    _ = _ := (add_comm _ _).trans tight
  exact_mod_cast result

end TimedAdaptiveMatching.Physical

namespace TimedAdaptiveMatching.Profile
open Finset
open TimedAdaptiveMatching.Dual
open TimedAdaptiveMatching.Physical
open PEqualNP.Outside.L_meta_33636
open PEqualNP.Outside.L_meta_33636.Math

structure Bank (k : Nat) where
  forced : Finset (Edge k)
  allowed : Finset (Edge k)
  weights : Edge k → ℤ
  constant : ℤ
  scale : ℤ
  cardinalityPrice : ℤ
  vertices : Fin k → ℤ
  sets : Finset (Finset (Fin k))
  prices : Finset (Fin k) → ℤ

def Bank.cost {k : Nat} (D : Bank k) (s : Nat) : ℤ :=
  D.scale * D.constant +
    upper (s - D.forced.card) D.cardinalityPrice D.vertices D.sets D.prices

structure Valid {k : Nat} (D : Bank k) : Prop where
  positive : 0 < D.scale
  vertices : ∀ x, 0 ≤ D.vertices x
  sets : ∀ S ∈ D.sets, 0 ≤ D.prices S
  edges : ∀ e ∈ D.allowed, D.scale * D.weights e ≤
    D.cardinalityPrice + (D.vertices e.1 + D.vertices e.2) + cover D.sets D.prices e

theorem leafCap {k c} (hk : 2 ≤ k) (hc : c=true → 7≤k) (D : Bank k) (hv : Valid D)
    (soft : List (Soft k c)) {g : Fn k c} (h : eligible k c g)
    (hp : D.forced ⊆ probe k c g)
    (ha : probe k c g \ D.forced ⊆ D.allowed)
    (hs : (score k c soft g : ℤ) = D.constant + (probe k c g \ D.forced).sum D.weights) :
    D.scale * (score k c soft g : ℤ) ≤ D.cost (probe k c g).card := by
  let M := probe k c g \ D.forced
  have matchM : IsMatching M := (observed hk hc h).subset (sdiff_subset)
  have sizeM : M.card = (probe k c g).card - D.forced.card := card_sdiff_of_subset hp
  have b := upperBound matchM ha (fun e => D.scale * D.weights e)
    D.cardinalityPrice D.vertices D.sets D.prices hv.vertices hv.sets hv.edges
  rw [← Finset.mul_sum, sizeM] at b
  rw [hs, mul_add]
  exact add_le_add (le_refl _) b

theorem wholeSlot {k c} (hk : 2≤k) (hc : c=true → 7≤k)
    (hard : List (Sample k c)) (soft : List (Soft k c)) (route : Fn k c → List Bool)
    (s : Nat) (leaves : Finset (List Bool)) (D : List Bool → Bank k)
    (covering : ∀ g, fits k c hard g → route g ∈ leaves)
    (valid : ∀ a ∈ leaves, Valid (D a))
    (models : ∀ g, fits k c hard g → (probe k c g).card = s →
      let b := D (route g)
      b.forced ⊆ probe k c g ∧ probe k c g \ b.forced ⊆ b.allowed ∧
      (score k c soft g : ℤ) = b.constant + (probe k c g \ b.forced).sum b.weights)
    (f : Fn k c) (fit : fits k c hard f) (size : (probe k c f).card = s)
    (caps : ∀ a ∈ leaves, (D a).cost s ≤ (D a).scale * (score k c soft f : ℤ)) :
    fits k c hard f ∧ (probe k c f).card = s ∧
      ∀ g, fits k c hard g → (probe k c g).card = s → score k c soft g ≤ score k c soft f := by
  refine ⟨fit,size,?_⟩
  intro g hg hcard
  have member := covering g hg
  have hv := valid _ member
  obtain ⟨hp,ha,hs⟩ := models g hg hcard
  have x := leafCap hk hc _ hv soft hg.1 hp ha hs
  rw [hcard] at x
  have hscaled := x.trans (caps _ member)
  by_contra! con
  have strict : (score k c soft f : ℤ) < (score k c soft g : ℤ) := by exact_mod_cast con
  have bad := mul_lt_mul_of_pos_left strict hv.positive
  omega

end TimedAdaptiveMatching.Profile
