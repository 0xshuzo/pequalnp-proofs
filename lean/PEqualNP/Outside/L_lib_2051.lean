import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2051

private noncomputable def cost (r v E : Nat) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if r-2*v ≤ E then 2*E+1-(r-2*v) else 0

private def Enough {m : Nat} (e : Nat) (r : Fin m → Nat) (q : Nat) :=
  ∀ v : Fin m → Nat, (∀ i, 2*v i ≤ r i) → ∑ i, v i ≤ e →
    ∑ i, cost (r i) (v i) (e-∑ j, v j) ≤ q

private def batch {m : Nat} (A : Finset (Fin m)) (e : Nat) (i : Fin m) :=
  if i ∈ A then e+1 else 0

private theorem cardC {m} (A : Finset (Fin m)) : Aᶜ.card = m-A.card := by
  simp [Finset.card_compl]

private theorem upper {m e : Nat} (A : Finset (Fin m)) :
    Enough e (batch A e) ((m-A.card)*(2*e+1)+(e-2*(m-A.card))) := by
  intro v hv hV
  let V := ∑ i, v i
  let s := m-A.card
  let f := fun i => cost (batch A e i) (v i) (e-V)
  change ∑ i, f i ≤ s*(2*e+1)+(e-2*s)
  rw [← Finset.sum_add_sum_compl A]
  have hc : ∑ i ∈ Aᶜ, f i = s*(2*(e-V)+1) := by
    calc
      _ = ∑ _i ∈ Aᶜ, (2*(e-V)+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, cost, batch, Finset.mem_compl.mp hi]
      _ = _ := by simp [cardC, s]
  rw [hc]
  have vi (i) : v i ≤ V := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
  change V ≤ e at hV
  by_cases h : ∃ i ∈ A, e+1-2*v i ≤ e-V
  · obtain ⟨a,ha,hit⟩ := h
    have ha' := hv a
    simp [batch,ha] at ha'
    have hun : ∑ i ∈ A, f i = f a := by
      apply Finset.sum_eq_single a _ (by simp [ha])
      intro b hb hba
      have pair : v b + v a ≤ V := by
        rw [← Finset.sum_pair hba]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
      have miss : ¬ e+1-2*v b ≤ e-V := by omega
      simp only [f,cost,batch,ite_eq_left hb,ite_eq_right miss]
    rw [hun]
    have hf : f a ≤ e := by
      simp only [f,cost,batch,ite_eq_left ha,ite_eq_left hit]
      have := vi a
      omega
    have hpos : 1 ≤ V := by have := vi a; omega
    have hmul := Nat.mul_le_mul_left s (show 2*(e-V)+1+2 ≤ 2*e+1 by omega)
    rw [Nat.mul_add] at hmul
    omega
  · have hz : ∑ i ∈ A, f i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have miss : ¬ e+1-2*v i ≤ e-V := fun hh => h ⟨i, hi, hh⟩
      simp only [f,cost,batch,ite_eq_left hi,ite_eq_right miss]
    have := Nat.mul_le_mul_left s (show 2*(e-V)+1 ≤ 2*e+1 by omega)
    omega

private theorem sharp {m e q : Nat} (A : Finset (Fin m)) (hA : A.Nonempty)
    (he : 0 < e) (h : Enough e (batch A e) q) :
    (m-A.card)*(2*e+1)+(e-2*(m-A.card)) ≤ q := by
  obtain ⟨a,ha⟩ := hA
  have test (v : Fin m → Nat) (hv : ∀ i, 2*v i ≤ batch A e i) (hs : ∑ i, v i ≤ e) :
      cost (batch A e a) (v a) (e-∑ i, v i) +
      (m-A.card)*(2*(e-∑ i, v i)+1) ≤ q := by
    let f := fun i => cost (batch A e i) (v i) (e-∑ i, v i)
    have hq := h v hv hs
    change ∑ i, f i ≤ q at hq
    rw [← Finset.sum_add_sum_compl A] at hq
    have hc : ∑ i ∈ Aᶜ, f i = (m-A.card)*(2*(e-∑ i, v i)+1) := by
      calc
        _ = ∑ _i ∈ Aᶜ, (2*(e-∑ i, v i)+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [f,cost,batch,Finset.mem_compl.mp hi]
        _ = _ := by simp [cardC]
    have hsingle : f a ≤ ∑ i ∈ A, f i := Finset.single_le_sum (by intros; omega) ha
    change f a + _ ≤ q
    omega
  by_cases hs : e ≤ 2*(m-A.card)
  · have hz := test (fun _ => 0) (by simp) (by simp)
    simpa [cost,batch,ha,Nat.sub_eq_zero_of_le hs] using hz
  · let v := fun i : Fin m => if i = a then 1 else 0
    have hsum : ∑ i, v i = 1 := by simp [v]
    have hv (i) : 2*v i ≤ batch A e i := by
      by_cases hi : i = a
      · subst i; simp [v,batch,ha]; omega
      · simp [v,hi]
    have hq := test v hv (by omega)
    rw [hsum] at hq
    simp [cost,batch,ha,v] at hq
    have eqn : 2*e+1 = (2*(e-1)+1)+2 := by omega
    rw [eqn,Nat.mul_add]
    omega

private theorem classify {m t e q : Nat} (ht : t ≤ m) (r : Fin m → Nat)
    (hr : ∑ i, r i = t*(e+1)) (hq : Enough e r q) :
    (∃ A : Finset (Fin m), A.card = t ∧ r = batch A e) ∨
    (m-t)*(2*e+1)+e ≤ q := by
  let A := Finset.univ.filter (fun i => e+1 ≤ r i)
  have mem (i) : i ∈ A ↔ e+1 ≤ r i := by simp [A]
  have low (i) (hi : i ∈ Aᶜ) : r i ≤ e := by
    have hn := Finset.mem_compl.mp hi
    rw [mem] at hn
    omega
  have high : A.card*(e+1) ≤ ∑ i ∈ A, r i := by
    simpa using Finset.sum_le_sum (s := A) (fun i hi => (mem i).mp hi)
  have tot := A.sum_add_sum_compl r
  rw [hr] at tot
  have hc : A.card ≤ t := by
    have : A.card*(e+1) ≤ t*(e+1) := by omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  by_cases eqc : A.card = t
  · left
    refine ⟨A,eqc,funext fun i => ?_⟩
    rw [eqc] at high
    by_cases hi : i ∈ A
    · simp only [batch,ite_eq_left hi]
      have hle := (mem i).mp hi
      by_contra hn
      have stric := Finset.sum_lt_sum (s := A) (fun j hj => (mem j).mp hj)
        ⟨i,hi,show e+1 < r i by omega⟩
      simp [eqc] at stric
      omega
    · simp only [batch,ite_eq_right hi]
      have hle : r i ≤ ∑ j ∈ Aᶜ, r j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_compl.mpr hi)
      omega
  · right
    let H := 2*e+1
    let f := fun i => cost (r i) 0 e
    have hz := hq (fun _ => 0) (by simp) (by simp)
    have hf : ∑ i, f i ≤ q := by simpa [f] using hz
    have hpart := A.sum_add_sum_compl f
    have hb : (∑ i ∈ Aᶜ, f i) + (∑ i ∈ Aᶜ, r i) = (m-A.card)*H := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _i ∈ Aᶜ, H := by
          apply Finset.sum_congr rfl
          intro i hi
          have hri := low i hi
          simp [f,cost,hri,H]
          omega
        _ = _ := by simp [cardC]
    let d := t-A.card
    have ht' : t = A.card+d := by dsimp [d]; omega
    have hm' : m-A.card = (m-t)+d := by omega
    rw [hm',Nat.add_mul] at hb
    rw [ht',Nat.add_mul] at tot
    have hd : 0 < d := by omega
    have he' : e ≤ d*e := by simpa using Nat.mul_le_mul_right e hd
    have hdH : d*H = d*e + d*(e+1) := by dsimp [H]; ring
    change (m-t)*H+e ≤ q
    omega

end PEqualNP.Outside.L_lib_2051

theorem PEqualNP.Outside.L_lib_2051 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m t e : Nat, 0 < t → t ≤ m → 0 < e →
let I := Fin m
let p := t*(e+1)
let s := m-t
let Q := s*(2*e+1)+(e-2*s)
let enough := fun (r : I → Nat) (q : Nat) =>
  ∀ v : I → Nat, (∀ i, 2*v i ≤ r i) → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let gap := fun i => r i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+1-gap i else 0) ≤ q
(∀ q : Nat, (∃ r : I → Nat, Finset.univ.sum r = p ∧ enough r q) ↔ Q ≤ q) ∧
(t < m → ∀ r : I → Nat, Finset.univ.sum r = p → enough r Q →
  (∀ i, r i = 0 ∨ r i = e+1) ∧
  ((Finset.univ : Finset I).filter (fun i => r i = e+1)).card = t)) := by
  classical
  intro m t e ht hm he
  dsimp only
  constructor
  · intro q
    constructor
    · rintro ⟨r,hr,hq⟩
      rcases L_lib_2051.classify hm r hr hq with ⟨A,ha,rfl⟩ | h
      · rw [← ha]
        exact L_lib_2051.sharp A (Finset.card_pos.mp (by omega)) he hq
      · omega
    · intro h
      obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin m))
        (n := t) (by simpa using hm)
      refine ⟨L_lib_2051.batch A e, ?_, ?_⟩
      · change ∑ i, (if i ∈ A then e+1 else 0) = _
        simp [Finset.sum_ite_mem,ha]
      · intro v hv hs
        have hu := L_lib_2051.upper A (e := e) v hv hs
        rw [ha] at hu
        exact le_trans hu h
  · intro htm r hr hq
    rcases L_lib_2051.classify hm r hr hq with ⟨A,ha,rfl⟩ | h
    · constructor
      · intro i
        by_cases hi : i ∈ A <;> simp [L_lib_2051.batch,hi]
      · calc
          _ = A.card := by
            congr 1
            ext i
            by_cases hi : i ∈ A <;> simp [L_lib_2051.batch,hi]
          _ = t := ha
    · omega
