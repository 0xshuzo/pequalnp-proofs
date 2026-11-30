import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20586

open Finset
structure Bank where
  m : Nat
  R : Nat → Finset Nat
  L : Nat → Finset Nat
  a : Nat → Nat
  b : Nat → Nat
  out : Nat → Nat
  ar : ∀ j < m, a j < 256+j
  br : ∀ j < m, b j < 256+j
  right : ∀ j < m, R (256+j) = R (a j) ∪ R (b j)
  left : ∀ j < m, L (256+j) = L (a j) ∪ L (b j)
  rawR : ∀ w < 256, (R w).card ≤ 1
  rawL : ∀ w < 256, (L w).card ≤ (if (R w).Nonempty then 0 else 1)
  bound : ∀ i < 128, out i < 256+m
  mixed : ∀ i < 128, (R (out i)).Nonempty
  reads : ∀ x < 128, ∃ i < 128, x ∈ L (out i)

def rich (D : Bank) (j : Nat) : Prop := (D.R (D.a j)).Nonempty ∧ (D.R (D.b j)).Nonempty
open Classical in
noncomputable def leftBudget (D : Bank) (q : Nat) : Nat := ∑ j ∈ range q, if rich D j then 0 else 1

open Classical in
lemma paidLeft (D : Bank) : 128 ≤ leftBudget D D.m := by
  classical
  have inv (q : Nat) (hq : q ≤ D.m) : ∃ C : Finset Nat, C.card ≤ leftBudget D q ∧
      ∀ w < 256+q, (D.L w \ C).card ≤ if (D.R w).Nonempty then 0 else 1 := by
    induction q with
    | zero =>
      exact ⟨∅,by simp [leftBudget],fun w hw => by simpa using D.rawL w (by omega)⟩
    | succ q ih =>
      have hq' : q < D.m := by omega
      obtain ⟨C,nc,good⟩ := ih (by omega)
      have ha := good (D.a q) (D.ar q hq')
      have hb := good (D.b q) (D.br q hq')
      let U := D.L (256+q) \ C
      let t := if (D.R (256+q)).Nonempty then 0 else 1
      let price := if rich D q then 0 else 1
      have Ueq : U = (D.L (D.a q) \ C) ∪ (D.L (D.b q) \ C) := by
        ext x; simp only [U,D.left q hq',mem_sdiff,mem_union]; tauto
      have cv : U.card ≤ (D.L (D.a q) \ C).card + (D.L (D.b q) \ C).card := by
        rw [Ueq]; exact card_union_le _ _
      have ror : (D.R (256+q)).Nonempty ↔ (D.R (D.a q)).Nonempty ∨ (D.R (D.b q)).Nonempty := by
        rw [D.right q hq']; simp
      have small : U.card ≤ t + price := by
        dsimp only [t,price]
        by_cases a : (D.R (D.a q)).Nonempty <;> by_cases b : (D.R (D.b q)).Nonempty <;> simp only [ror,rich,a,b,true_or,or_true,false_or,or_false,true_and,and_true,false_and,and_false,ite_true,ite_false] at ha hb ⊢ <;> omega
      have acc : leftBudget D (q+1) = leftBudget D q + price := by simp [leftBudget,price,sum_range_succ]
      by_cases enough : U.card ≤ t
      · refine ⟨C,by omega,?_⟩
        intro w hw
        by_cases eqw : w=256+q
        · subst w; exact enough
        · exact good w (by omega)
      · have hpos : 0 < U.card := by omega
        obtain ⟨x,hx⟩ := card_pos.mp hpos
        have one : price = 1 := by dsimp only [price] at *; split_ifs at * <;> omega
        have eq : D.L (256+q) \ insert x C = U.erase x := by
          ext v; simp only [U,mem_sdiff,mem_insert,mem_erase]; tauto
        refine ⟨insert x C,?_,?_⟩
        · have ineq := card_insert_le x C; omega
        · intro w hw
          by_cases eqw : w=256+q
          · subst w
            rw [eq,card_erase_of_mem hx]
            change U.card - 1 ≤ t
            omega
          · apply le_trans (card_le_card ?_) (good w (by omega))
            intro a ha
            simp only [mem_sdiff,mem_insert] at *
            tauto
  obtain ⟨C,n,good⟩ := inv D.m le_rfl
  have covered : range 128 ⊆ C := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := D.reads x (mem_range.mp hx)
    have b := good (D.out i) (D.bound i hi)
    rw [if_pos (D.mixed i hi)] at b
    by_contra hn
    have nz := card_pos.mpr (show (D.L (D.out i) \ C).Nonempty from ⟨x, mem_sdiff.mpr ⟨hx',hn⟩⟩)
    omega
  simpa using (card_le_card covered).trans n


end PEqualNP.Outside.L_meta_20586
