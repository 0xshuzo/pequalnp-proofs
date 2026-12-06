import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25800_aux

open Finset

private abbrev Col := ZMod 3

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 6000 in
private theorem local_sum : ∀ (x y z a b c d : Fin 3),
    y ≠ a → z ≠ a → x ≠ b → z ≠ b → x ≠ c → y ≠ c → x ≠ d → y ≠ d →
    a ≠ b → a ≠ d → b ≠ c → x+y+z=0 := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide +kernel

private def Gd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z f a b =>
  (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
  (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
  (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)

private theorem law (c : ℕ → Col) (x y z f : ℕ)
    (H : ∀ a b,Gd x y z f a b → c a ≠ c b) : c x+c y+c z=0 := by
  exact local_sum (c x) (c y) (c z) (c f) (c (f+1)) (c (f+2)) (c (f+3))
    (H y f (Or.inl ⟨rfl,rfl⟩))
    (H z f (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    (H x (f+1) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    (H z (f+1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    (H x (f+2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))
    (H y (f+2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))
    (H x (f+3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))
    (H y (f+3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))
    (H f (f+1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))
    (H f (f+3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))))
    (H (f+1) (f+2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))))))))

private def pick (a b : ℕ → ℕ) (v : ℕ) (j : Bool) := if j then b v else a v

private theorem cover_sum (n : ℕ) (a b : ℕ → ℕ)
    (bounds : ∀ i : Fin n, a i.val < 2*n ∧ b i.val < 2*n)
    (onto : ∀ e : Fin (2*n),∃ i : Fin n,a i.val=e.val ∨ b i.val=e.val)
    (f : ℕ → Col) :
    (∑ i : Fin n,(f (a i.val)+f (b i.val)))=∑ i : Fin (2*n),f i.val := by
  classical
  let F (x : Fin n×Bool) : Fin (2*n) := ⟨pick a b x.1.val x.2,by
    cases x.2
    · exact (bounds x.1).1
    · exact (bounds x.1).2⟩
  have surj : Function.Surjective F := by
    intro t
    obtain ⟨i,h|h⟩ := onto t
    · exact ⟨(i,false),Fin.ext h⟩
    · exact ⟨(i,true),Fin.ext h⟩
  have e : Fintype.card (Fin n×Bool)=Fintype.card (Fin (2*n)) := by
    simp [Fintype.card_prod,Nat.mul_comm]
  let equiv := Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,e⟩)
  calc
    _ = ∑ s : Fin n×Bool,f (F s).val := by
      simp only [Fintype.sum_prod_type,Fintype.sum_bool]
      apply sum_congr rfl
      intro x _
      change f (a x.val)+f (b x.val)=_
      exact add_comm _ _
    _ = _ := Equiv.sum_comp equiv (fun (i : Fin (2*n)) => f i.val)

end PEqualNP.Outside.L_lib_25800_aux

theorem PEqualNP.Outside.L_lib_25800 :
    ∀ (nb : ℕ) (oa ob ia ib : ℕ → ℕ) (chg cc : ℕ), 1 ≤ nb → chg < nb → (cc = 1 ∨ cc = 2) →
  (∀ v : ℕ, v < nb → oa v < ob v ∧ ob v < 2 * nb ∧ ia v < ib v ∧ ib v < 2 * nb) →
  (∀ e : ℕ, e < 2 * nb → (∃ v : ℕ, v < nb ∧ (oa v = e ∨ ob v = e)) ∧ (∃ v : ℕ, v < nb ∧ (ia v = e ∨ ib v = e))) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧
      (oa a = ia b ∨ oa a = ib b ∨ ob a = ia b ∨ ob a = ib b ∨ oa b = ia a ∨ oa b = ib a ∨ ob b = ia a ∨ ob b = ib a)) u v) →
  let S := 11 * nb
  let t0 := S + 10
  let t1 := S + 11
  let Gd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z f a b =>
    (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
    (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
    (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)
  let B : ℕ → ℕ → Prop := fun a b =>
    (a = t0 ∧ b = t1) ∨
    (∃ v : ℕ, v < nb ∧
      (Gd (oa v) (ob v) (2 * nb + 9 * v) (2 * nb + 9 * v + 1) a b ∨
       (v ≠ chg ∧ Gd (ia v) (ib v) (2 * nb + 9 * v) (2 * nb + 9 * v + 5) a b) ∨
       (v = chg ∧ Gd S (ib v) (2 * nb + 9 * v) (2 * nb + 9 * v + 5) a b))) ∨
    Gd S (if cc = 1 then t0 else t1) (S + 1) (S + 2) a b ∨
    Gd (ia chg) (if cc = 1 then t1 else t0) (S + 1) (S + 6) a b
  ¬ ∃ col : ℕ → Fin 3, ∀ a b : ℕ, B a b → col a ≠ col b := by
  intro nb oa ob ia ib chg cc _ hchg _ bound covers _ S t0 t1 Gd B
  rintro ⟨c,hc⟩
  let col : ℕ → ZMod 3 := c
  let ch : Fin nb := ⟨chg,hchg⟩
  let W (v : Fin nb) := if v=ch then col S-col (ia chg) else 0
  have out : (∑ v : Fin nb,(col (oa v.val)+col (ob v.val)))=∑ i : Fin (2*nb),col i.val :=
    L_lib_25800_aux.cover_sum nb oa ob
      (fun i => ⟨(bound _ i.isLt).1.trans (bound _ i.isLt).2.1,(bound _ i.isLt).2.1⟩)
      (fun e => by obtain ⟨i,hi,he⟩ := (covers e.val e.isLt).1; exact ⟨⟨i,hi⟩,he⟩) col
  have ins : (∑ v : Fin nb,(col (ia v.val)+col (ib v.val)))=∑ i : Fin (2*nb),col i.val :=
    L_lib_25800_aux.cover_sum nb ia ib
      (fun i => ⟨(bound _ i.isLt).2.2.1.trans (bound _ i.isLt).2.2.2,(bound _ i.isLt).2.2.2⟩)
      (fun e => by obtain ⟨i,hi,he⟩ := (covers e.val e.isLt).2; exact ⟨⟨i,hi⟩,he⟩) col
  have row (v : Fin nb) : col (oa v.val)+col (ob v.val)=col (ia v.val)+col (ib v.val)+W v := by
    let hub := 2*nb+9*v.val
    have o : col (oa v.val)+col (ob v.val)+col hub=0 :=
      L_lib_25800_aux.law col _ _ _ (hub+1) (fun a b e =>
        hc a b (Or.inr (Or.inl ⟨v.val,v.isLt,Or.inl e⟩)))
    by_cases ev : v=ch
    · have hv : v.val=chg := congrArg Fin.val ev
      have i : col S+col (ib v.val)+col hub=0 :=
        L_lib_25800_aux.law col _ _ _ (hub+5) (fun a b e =>
          hc a b (Or.inr (Or.inl ⟨v.val,v.isLt,Or.inr (Or.inr ⟨hv,e⟩)⟩)))
      simp only [W,if_pos ev,hv] at o i ⊢
      linear_combination o-i
    · have hv : v.val ≠ chg := fun h => ev (Fin.ext h)
      have i : col (ia v.val)+col (ib v.val)+col hub=0 :=
        L_lib_25800_aux.law col _ _ _ (hub+5) (fun a b e =>
          hc a b (Or.inr (Or.inl ⟨v.val,v.isLt,Or.inr (Or.inl ⟨hv,e⟩)⟩)))
      simp only [W,if_neg ev,add_zero]
      linear_combination o-i
  have e : (∑ v : Fin nb,(col (oa v.val)+col (ob v.val))) =
      ∑ v : Fin nb,(col (ia v.val)+col (ib v.val)+W v) :=
    Finset.sum_congr rfl (fun v _ => row v)
  have E : (∑ v : Fin nb,(col (oa v.val)+col (ob v.val))) =
      (∑ v : Fin nb,(col (ia v.val)+col (ib v.val)))+(∑ v : Fin nb,W v) :=
    e.trans Finset.sum_add_distrib
  rw [out,ins] at E
  have zero : (∑ v : Fin nb,W v)=0 := add_left_cancel (E.symm.trans (add_zero _).symm)
  have bw : col S=col (ia chg) := by
    have Q : (∑ v : Fin nb,W v)=col S-col (ia chg) := by simp [W]
    exact sub_eq_zero.mp (Q.symm.trans zero)
  have E₀ : col S+col (if cc=1 then t0 else t1)+col (S+1)=0 :=
    L_lib_25800_aux.law col _ _ _ (S+2) (fun a b e => hc a b (Or.inr (Or.inr (Or.inl e))))
  have E₁ : col (ia chg)+col (if cc=1 then t1 else t0)+col (S+1)=0 :=
    L_lib_25800_aux.law col _ _ _ (S+6) (fun a b e => hc a b (Or.inr (Or.inr (Or.inr e))))
  rw [bw] at E₀
  have ne : col t0 ≠ col t1 := hc _ _ (Or.inl ⟨rfl,rfl⟩)
  apply ne
  by_cases hh : cc=1
  · simp only [if_pos hh] at E₀ E₁
    linear_combination E₀-E₁
  · simp only [if_neg hh] at E₀ E₁
    linear_combination E₁-E₀
