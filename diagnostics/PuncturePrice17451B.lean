import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17451
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.TopForm

abbrev Board (a b : ℕ) := Finset (Fin a × Fin b)

def Match {a b : ℕ} (T : Board a b) : Prop :=
  Set.InjOn Prod.fst (↑T : Set (Fin a × Fin b)) ∧ Set.InjOn Prod.snd (↑T : Set (Fin a × Fin b))

def Fit {a b : ℕ} (E : Board a b) (C : Circuit) : Prop :=
  IsAO2 (a+b) C ∧ ∀ x, circuitFun (a+b) C x =
    decide (∃ i j, (i,j) ∈ E ∧ x (Fin.castAdd b i) = true ∧ x (Fin.natAdd a j) = true)

def Earlier {a b : ℕ} (E : Board a b) : Prop :=
  ∀ F ⊂ E, ∀ T ⊆ F, Match T → ∀ D : Circuit, Fit F D → F.card + T.card ≤ D.size + 1

theorem puncturePrice {a b : ℕ} {E A T : Board a b} (h : Earlier E)
    (an : A.Nonempty) (ae : A ⊆ E) (te : T ⊆ E) (mt : Match T)
    {D : Circuit} (rep : Fit (E \ A) D) :
    E.card + T.card ≤ D.size + 1 + A.card + (T ∩ A).card := by
  classical
  have ep : E \ A ⊂ E := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro rev
    obtain ⟨x,hx⟩ := an
    exact (Finset.mem_sdiff.mp (rev (ae hx))).2 hx
  have tf : T \ A ⊆ E \ A := by
    intro x hx
    obtain ⟨xt,xa⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨te xt,xa⟩
  have sub : (↑(T \ A) : Set (Fin a × Fin b)) ⊆ (↑T : Set (Fin a × Fin b)) := by
    intro x hx
    have hh : x ∈ T \ A := hx
    exact (Finset.mem_sdiff.mp hh).1
  have kept := h _ ep _ tf ⟨mt.1.mono sub, mt.2.mono sub⟩ D rep
  have ce := Finset.card_sdiff_add_card_eq_card ae
  have ci := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : T ∩ A ⊆ T)
  have dif : T \ (T ∩ A) = T \ A := by ext u; simp; tauto
  rw [dif] at ci
  omega

theorem twoDisjointPrices {a b : ℕ} {E A T U : Board a b} (h : Earlier E)
    (an : A.Nonempty) (ae : A ⊆ E) (te : T ⊆ E) (ue : U ⊆ E)
    (mt : Match T) (mu : Match U) (dis : Disjoint T U) (equal : T.card = U.card)
    {C D : Circuit} {r : ℕ} (price : C.size + r + 1 ≤ E.card + T.card)
    (rep : Fit (E \ A) D) :
    2 * (C.size + r) ≤ 2 * (D.size + A.card) + A.card := by
  classical
  have ht := puncturePrice h an ae te mt rep
  have hu := puncturePrice h an ae ue mu rep
  have di : Disjoint (T ∩ A) (U ∩ A) :=
    dis.mono Finset.inter_subset_left Finset.inter_subset_left
  have both : T ∩ A ∪ (U ∩ A) ⊆ A := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have count := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint di] at count
  omega

end PEqualNP.Outside.L_meta_17451
