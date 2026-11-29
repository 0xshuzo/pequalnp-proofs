import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17440.RegularObstruction
open Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def portion (E : Finset A) (f : A → B) (S : Finset B) := E.filter fun e => f e∈S

theorem sides (E : Finset A) (f : A → B) (S : Finset B) :
    (portion E f S).card=∑ b∈S,(E.filter (fun e => f e=b)).card := by
  rw [card_eq_sum_card_fiberwise (f:=f) (s:=portion E f S) (t:=S)
    (fun e he => mem_coe.mpr (mem_filter.mp (mem_coe.mp he)).2)]
  apply sum_congr rfl
  intro b hb
  congr 1
  ext e
  simp only [portion,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hb⟩,h.2⟩⟩

theorem bound {P L : Type} [DecidableEq P] [DecidableEq L] (E : Finset (P×L))
    (R : Finset P) (C : Finset L) (X : Finset P) (Y : Finset L) (k d excess : Nat)
    (rows : R.card=k) (cols : C.card=k) (cover : ∀ e∈E, e.1∈X ∨ e.2∈Y)
    (degR : ∀ r∈R,d≤(E.filter fun e => e.1=r).card)
    (degC : ∀ c∈C,d≤(E.filter fun e => e.2=c).card)
    (capacity : (∑ x∈X,(E.filter fun e => e.1=x).card)+
      (∑ y∈Y,(E.filter fun e => e.2=y).card)≤k*d+excess) :
    (E \ portion E Prod.fst R).card≤excess ∧ (E \ portion E Prod.snd C).card≤excess := by
  have cr : k*d≤(portion E Prod.fst R).card := by
    rw [sides,←rows]; simpa using (sum_le_sum degR : (∑ _∈R,d)≤_)
  have cc : k*d≤(portion E Prod.snd C).card := by
    rw [sides,←cols]; simpa using (sum_le_sum degC : (∑ _∈C,d)≤_)
  have full : E⊆portion E Prod.fst X ∪ portion E Prod.snd Y := by
    intro e he
    exact mem_union.mpr ((cover e he).imp (fun a => mem_filter.mpr ⟨he,a⟩) (fun b => mem_filter.mpr ⟨he,b⟩))
  have upper := (card_le_card full).trans (card_union_le _ _)
  rw [sides,sides] at upper
  rw [card_sdiff_of_subset (filter_subset _ _),card_sdiff_of_subset (filter_subset _ _)]
  omega

end PEqualNP.Outside.L_meta_17440.RegularObstruction
