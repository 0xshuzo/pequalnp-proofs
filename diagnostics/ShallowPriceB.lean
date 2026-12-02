import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.ShallowPrice
open Finset
inductive Gate
  | join | meet | leftDiff | rightDiff

variable {X J U : Type} [DecidableEq X] [DecidableEq J] [DecidableEq U]

def val : Gate → Finset X → Finset X → Finset X
  | .join, a, b => a ∪ b
  | .meet, a, b => a ∩ b
  | .leftDiff, a, b => a \ b
  | .rightDiff, a, b => b \ a

/-- All sets here are tables on raw singleton probes. -/
def admitted (T S : Finset X) (aux : Prop) : Prop :=
  (S ∩ T).card ≤ 1 ∨ (aux ∧ ∃ g a b, S=val g a b ∧
    (a∩T).card≤1 ∧ (b∩T).card≤1)

theorem two {T S : Finset X} {aux : Prop} (h : admitted T S aux) : (S∩T).card≤2 := by
  rcases h with one|⟨_,g,a,b,rfl,ha,hb⟩
  · omega
  have ab : val g a b ⊆ a ∪ b := by
    intro x hx
    cases g with
    | join => exact hx
    | meet => exact mem_union_left _ (mem_inter.mp hx).1
    | leftDiff => exact mem_union_left _ (mem_sdiff.mp hx).1
    | rightDiff => exact mem_union_right _ (mem_sdiff.mp hx).1
  have sub : val g a b ∩ T ⊆ (a∩T) ∪ (b∩T) := by
    intro x hx
    obtain ⟨hv,ht⟩ := mem_inter.mp hx
    exact (mem_union.mp (ab hv)).elim (fun ha => mem_union_left _ (mem_inter.mpr ⟨ha,ht⟩))
      (fun hb => mem_union_right _ (mem_inter.mpr ⟨hb,ht⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem unionHead {T L R : Finset X} {a b : Prop} (big : 2<T.card)
    (hL : admitted T L a) (hR : admitted T R b) (g : Gate) (defn : T=val g L R) :
    T=L∪R := by
  have noL (sub : T ⊆ L) : False := by
    have := two hL
    rw [inter_eq_right.mpr sub] at this
    omega
  have noR (sub : T ⊆ R) : False := by
    have := two hR
    rw [inter_eq_right.mpr sub] at this
    omega
  cases g with
  | join => exact defn
  | meet => exact False.elim (noL (defn ▸ inter_subset_left))
  | leftDiff => exact False.elim (noL (defn ▸ sdiff_subset))
  | rightDiff => exact False.elim (noR (defn ▸ sdiff_subset))

/-- The selected root operands whose entire singleton table lies inside T
    and carries two distinct raw pins. -/
def privateSet (S : U → Finset X) (T : Finset X) (l r : U) : Finset U :=
  ({l,r} : Finset U).filter fun z => S z ⊆ T ∧ 1<(S z).card

theorem charge (S : U → Finset X) (aux : Finset U) (T : Finset X) (l r : U)
    (hL : admitted T (S l) (l∈aux)) (hR : admitted T (S r) (r∈aux))
    (g : Gate) (defn : T=val g (S l) (S r)) :
    T.card-2 ≤ (privateSet S T l r).card ∧ privateSet S T l r ⊆ aux := by
  classical
  constructor
  · by_cases big : 2<T.card
    · have eq := unionHead big hL hR g defn
      have sl : S l ⊆ T := eq ▸ subset_union_left
      have sr : S r ⊆ T := eq ▸ subset_union_right
      have hl := two hL
      have hr := two hR
      rw [inter_eq_left.mpr sl] at hl
      rw [inter_eq_left.mpr sr] at hr
      have card := card_union_le (S l) (S r)
      rw [←eq] at card
      have ne : l≠r := by
        rintro rfl
        simp at eq
        rw [eq] at big
        omega
      have left (a : 1<(S l).card) : l∈privateSet S T l r := mem_filter.mpr ⟨by simp,sl,a⟩
      have right (b : 1<(S r).card) : r∈privateSet S T l r := mem_filter.mpr ⟨by simp,sr,b⟩
      by_cases a : 1<(S l).card
      · by_cases b : 1<(S r).card
        · have use : 1<(privateSet S T l r).card := one_lt_card.mpr ⟨l,left a,r,right b,ne⟩
          omega
        · have use : 0<(privateSet S T l r).card := card_pos.mpr ⟨l,left a⟩
          omega
      · by_cases b : 1<(S r).card
        · have use : 0<(privateSet S T l r).card := card_pos.mpr ⟨r,right b⟩
          omega
        · omega
    · omega
  · intro z hz
    obtain ⟨mem,sub,large⟩ := mem_filter.mp hz
    have used (v : U) (h : admitted T (S v) (v∈aux)) (s : S v ⊆ T) (sz : 1<(S v).card) : v∈aux := by
      rcases h with small|⟨ok,_⟩
      · rw [inter_eq_left.mpr s] at small
        omega
      · exact ok
    rcases mem_insert.mp mem with e|e
    · subst z; exact used l hL sub large
    · obtain rfl := mem_singleton.mp e
      exact used z hR sub large

theorem bankPrice (H : Finset J) (target : J → Finset X) (S : U → Finset X) (aux : Finset U)
    (linear : ∀ i∈H, ∀ j∈H, i≠j → ((target i)∩(target j)).card≤1)
    (l r : J → U) (g : J → Gate)
    (hL : ∀ j∈H, admitted (target j) (S (l j)) (l j∈aux))
    (hR : ∀ j∈H, admitted (target j) (S (r j)) (r j∈aux))
    (sem : ∀ j∈H, target j=val (g j) (S (l j)) (S (r j))) :
    ∑ j ∈ H, ((target j).card-2) ≤ aux.card := by
  classical
  let P (j : J) := privateSet S (target j) (l j) (r j)
  have pay (j : J) (hj : j∈H) := charge S aux (target j) (l j) (r j) (hL j hj) (hR j hj) (g j) (sem j hj)
  have dis : (H : Set J).PairwiseDisjoint P := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro t ht hs
    obtain ⟨_,a,many⟩ := mem_filter.mp ht
    obtain ⟨_,b,_⟩ := mem_filter.mp hs
    have sub : S t ⊆ target i ∩ target j := by
      intro x hx
      exact mem_inter.mpr ⟨a hx,b hx⟩
    have := (card_le_card sub).trans (linear i hi j hj ne)
    omega
  calc
    _ ≤ ∑ j ∈ H, (P j).card := sum_le_sum fun j hj => (pay j hj).1
    _ = (H.biUnion P).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card (by
      intro t ht
      obtain ⟨j,hj,hp⟩ := mem_biUnion.mp ht
      exact (pay j hj).2 hp)
end PEqualNP.Outside.L_meta_9838.ShallowPrice
