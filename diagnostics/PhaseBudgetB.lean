import PEqualNP.Defs

namespace PEqualNP.Outside.Match3410.DualProgress
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]

def objective (h : K → ℕ) (Y z : K → ℤ) : ℤ :=
  ∑ k, (Y k+(h k : ℤ)*z k)

def direction (outer inner : Finset K) (k : K) : ℤ :=
  (if k∈inner then 1 else 0)-(if k∈outer then 1 else 0)

theorem dirSum (outer inner : Finset K) :
    ∑ k, direction outer inner k = (inner.card : ℤ)-(outer.card : ℤ) := by
  simp [direction,Finset.sum_sub_distrib]

-- Each contracted top-level block has 2*h+1 vertices.
-- On a singleton h=0, the second update hypothesis holds for any new z.
theorem dual_step (h : K → ℕ) (Y z Y' z' : K → ℤ) (outer inner : Finset K)
    (δ : ℤ) (roots : ℕ) (matched_blocks : outer.card=inner.card+roots)
    (vertex_change : ∀ k, Y' k-Y k=(2*(h k : ℤ)+1)*δ*direction outer inner k)
    (blossom_change : ∀ k, (h k : ℤ)*(z' k-z k) = -2*(h k : ℤ)*δ*direction outer inner k) :
    objective h Y' z' + δ*(roots : ℤ) = objective h Y z := by
  have perBlock (k : K) :
      Y' k + (h k : ℤ)*z' k = Y k+(h k : ℤ)*z k + δ*direction outer inner k := by
    have a := vertex_change k
    have b := blossom_change k
    linear_combination a + b
  have size : (outer.card : ℤ) = (inner.card : ℤ) + (roots : ℤ) := by exact_mod_cast matched_blocks
  unfold objective
  simp_rw [perBlock]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,dirSum,size]
  ring

theorem rootCount (outer inner roots : Finset K) (sub : roots⊆outer)
    (pair : ↥inner ≃ ↥(outer \ roots)) : outer.card=inner.card+roots.card := by
  have c : inner.card=(outer \ roots).card := by simpa only [Fintype.card_coe] using Fintype.card_congr pair
  rw [c,Finset.card_sdiff_add_card_eq_card sub]

-- Other transitions may retain the objective, including augmentations and tree edits.
theorem total_updates (p : ℕ → ℤ) (d : ℕ → ℕ) (roots : ℕ → ℕ) (steps : ℕ)
    (change : ∀ i<steps, p (i+1)+(d i : ℤ)*(roots i : ℤ)=p i)
    (exposed : ∀ i<steps, 0<d i → 0<roots i)
    (nonneg : 0≤p steps) :
    ((Finset.range steps).filter (fun i => 0<d i)).card ≤ (p 0).toNat := by
  have term (i) (hi : i<steps) : (if 0<d i then (1 : ℤ) else 0) ≤ (d i : ℤ)*(roots i : ℤ) := by
    split
    next pos =>
      have one : (1 : ℤ) ≤ d i := by exact_mod_cast pos
      have root : (1 : ℤ) ≤ roots i := by exact_mod_cast exposed i hi pos
      exact le_trans (by norm_num : (1:ℤ) ≤ 1*1)
        (mul_le_mul one root (by decide) (by positivity))
    next _ => positivity
  have telescopes (k) (hk : k≤steps) :
      p k + ∑ i ∈ Finset.range k, ((d i : ℤ)*(roots i : ℤ))=p 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have a := ih (by omega)
      have b := change k (by omega)
      linarith
  have summed := Finset.sum_le_sum (fun i hi => term i (Finset.mem_range.mp hi))
  have value := telescopes steps le_rfl
  have card : (∑ i ∈ Finset.range steps, if 0<d i then (1 : ℤ) else 0) =
      (((Finset.range steps).filter fun i => 0<d i).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [card] at summed
  omega

end PEqualNP.Outside.Match3410.DualProgress
namespace PEqualNP.Outside.Match3410.DualProgress
open scoped BigOperators
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

-- O stores the primitive vertices presently in an outer top-level blossom.
-- E stores the phase-start blossoms already expanded.
theorem zeroAndPositiveBound
    (O : ℕ → Finset V) (E : ℕ → Finset C) (initial : Finset C) (rounds : ℕ)
    (original : E rounds ⊆ initial)
    (outer_mono : ∀ j < rounds, O j ⊆ O (j+1))
    (expanded_mono : ∀ j < rounds, E j ⊆ E (j+1))
    (events : ∀ j < rounds, O j ⊂ O (j+1) ∨ E j ⊂ E (j+1)) :
    rounds+(O 0).card+(E 0).card ≤ Fintype.card V + initial.card := by
  have progress (k) (hk : k ≤ rounds) :
      k + (O 0).card + (E 0).card ≤ (O k).card + (E k).card := by
    induction k with
    | zero => simp
    | succ j ih =>
      have before := ih (by omega)
      have ho := Finset.card_le_card (outer_mono j (by omega))
      have he := Finset.card_le_card (expanded_mono j (by omega))
      rcases events j (by omega) with a|b
      · have h := Finset.card_lt_card a
        omega
      · have h := Finset.card_lt_card b
        omega
  have h := progress rounds le_rfl
  have ho := Finset.card_le_univ (O rounds)
  have he := Finset.card_le_card original
  omega

end PEqualNP.Outside.Match3410.DualProgress
