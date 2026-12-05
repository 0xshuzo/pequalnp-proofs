import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_306_aux
open Finset
def Y (i j : Fin 25) : Bool := decide (i ≠ j ∧ (i.val + 1) % 25 ≠ j.val ∧ (j.val + 1) % 25 ≠ i.val)
def N (i j : Fin 25) : Bool := decide (i ≠ j ∧ (i.val / 5 ≠ j.val / 5 ∨
    ((i.val + 1) % 5 ≠ j.val % 5 ∧ (j.val + 1) % 5 ≠ i.val % 5)))
def Mq (i j : Fin 25) : ℚ := ((if i = j then 1 else if i.val / 5 ≠ j.val / 5 then 29 / 65
      else if N i j = true then 8 / 13 else 0) : ℚ) / 25
def V (k i : Fin 25) : ℚ := if i.val / 5 = k.val / 5 then
  ((if i = k then 3 else 0) + (if i.val % 5 = (k.val % 5 + 2) % 5 then 2 else 0) +
   (if i.val % 5 = (k.val % 5 + 3) % 5 then 2 else 0) - 7/5) else 0

theorem clique_Y : ∃ s : Finset (Fin 25), s.card = 11 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Y i j = true :=
  ⟨{0,2,4,6,8,10,12,14,16,18,20}, by decide, by decide⟩

theorem triple : ∀ a b c : Fin 25, a.val / 5 = b.val / 5 → a.val / 5 = c.val / 5 → a ≠ b → a ≠ c → b ≠ c →
    N a b = true → N a c = true → N b c = true → False := by decide

theorem not_clique_N : ¬ ∃ s : Finset (Fin 25), s.card = 11 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → N i j = true := by
  rintro ⟨s, hs, hcl⟩
  obtain ⟨t, -, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (t := (univ : Finset (Fin 5))) (f := fun i : Fin 25 => (⟨i.val / 5, by omega⟩ : Fin 5)) (n := 2)
    (fun _ _ => mem_univ _) (by simp [hs])
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp ht
  simp only [mem_filter, Fin.ext_iff] at ha hb hc
  exact triple a b c (by omega) (by omega) hab hac hbc (hcl a ha.1 b hb.1 hab) (hcl a ha.1 c hc.1 hac)
    (hcl b hb.1 c hc.1 hbc)

theorem spanning_N : ∃ b : Fin 25 → Fin 5,
    (∀ t : Fin 5, (Finset.univ.filter (fun i : Fin 25 => b i = t)).card = 5) ∧
    ∀ i j : Fin 25, b i ≠ b j → N i j = true :=
  ⟨fun i => ⟨i.val / 5, by omega⟩, by decide, by decide⟩

theorem Y_step : ∀ n : Fin 24, Y n.castSucc n.succ = false := by decide

theorem not_spanning_Y : ¬ ∃ b : Fin 25 → Fin 5,
    (∀ t : Fin 5, (Finset.univ.filter (fun i : Fin 25 => b i = t)).card = 5) ∧
    ∀ i j : Fin 25, b i ≠ b j → Y i j = true := by
  rintro ⟨b, hcard, hb⟩
  have key : ∀ n (h : n < 25), b ⟨n, h⟩ = b 0 := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [← ih (by omega)]
      by_contra hne
      have h1 := hb ⟨n, by omega⟩ ⟨n + 1, h⟩ (Ne.symm hne)
      have h2 := Y_step ⟨n, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  have : (Finset.univ.filter (fun i : Fin 25 => b i = b 0)) = univ := by
    ext i; simp [key i.val i.isLt]
  have := hcard (b 0); rw [‹univ.filter _ = univ›] at this; simp at this

theorem sym : ∀ i j : Fin 25, Mq i j = Mq j i := by decide +kernel
theorem zero : ∀ i j : Fin 25, i ≠ j → N i j = false → Mq i j = 0 := by decide +kernel
theorem tr : Finset.univ.sum (fun i : Fin 25 => Mq i i) = 1 := by decide +kernel
theorem tot : Finset.univ.sum (fun i : Fin 25 => Finset.univ.sum (fun j : Fin 25 => Mq i j)) = 145 / 13 := by decide +kernel
theorem gram : ∀ i j : Fin 25, Mq i j = 29/65/25 + 1/13/25 * Finset.univ.sum (fun k => V k i * V k j) := by decide +kernel

theorem psd {n : ℕ} (M V : Fin n → Fin n → ℚ) (c0 c1 : ℚ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (h : ∀ i j, M i j = c0 + c1 * ∑ k, V k i * V k j) (z : Fin n → ℚ) :
    0 ≤ ∑ i, ∑ j, z i * M i j * z j := by
  have e1 : ∀ i j, z i * M i j * z j =
      c0 * (z i * z j) + c1 * ∑ k, (V k i * z i) * (V k j * z j) := by
    intro i j
    rw [h]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have e : ∑ i, ∑ j, z i * M i j * z j =
      c0 * (∑ i, z i) ^ 2 + c1 * ∑ k, (∑ i, V k i * z i) ^ 2 := by
    rw [show (∑ i, ∑ j, z i * M i j * z j) = ∑ i, ∑ j, (c0 * (z i * z j) +
        c1 * ∑ k, (V k i * z i) * (V k j * z j)) from
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e1 i j))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∀ k, (∑ i, V k i * z i) ^ 2 = ∑ i, ∑ j, (V k i * z i) * (V k j * z j) := fun k => by
      rw [sq, Finset.sum_mul_sum]
    have hA : (∑ i, z i * ∑ j, z j) = (∑ i, z i) ^ 2 := by rw [sq, Finset.sum_mul]
    have hB : (∑ i, ∑ j, ∑ k, (V k i * z i) * (V k j * z j)) = ∑ k, (∑ i, V k i * z i) ^ 2 := by
      simp only [h3]
      calc (∑ i, ∑ j, ∑ k, (V k i * z i) * (V k j * z j))
          = ∑ i, ∑ k, ∑ j, (V k i * z i) * (V k j * z j) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hA, hB]
  rw [e]; positivity

theorem exists_perm {n m : ℕ} (x y : Fin m → Fin n) (hx : Function.Injective x)
    (hy : Function.Injective y) : ∃ σ : Equiv.Perm (Fin n), ∀ p, σ (x p) = y p := by
  classical
  let f : Fin n → Fin n := fun a => if h : ∃ p, x p = a then y h.choose else a
  have hf : ∀ p, f (x p) = y p := by
    intro p
    have h : ∃ q, x q = x p := ⟨p, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact congrArg y (hx h.choose_spec)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (univ : Finset (Fin n))) (s := univ.image x) (f := f) (by simp) (by simp) (by
      rintro a ha b hb hab
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      rw [hf, hf] at hab
      rw [hy hab])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _)), fun p => ?_⟩
  rw [← hf p, ← hg (x p) (by simp)]
  rfl

theorem fiber_card {n m : ℕ} (x : Fin m → Fin n) (hx : Function.Injective x)
    (y : Fin m → Fin n) (hy : Function.Injective y) :
    (univ.filter (fun e : Equiv.Perm (Fin n) => (fun p => e (x p)) = y)).card =
    (univ.filter (fun e : Equiv.Perm (Fin n) => (fun p => e (x p)) = x)).card := by
  obtain ⟨σ, hσ⟩ := exists_perm x y hx hy
  refine Finset.card_bij (fun e _ => σ⁻¹ * e) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext p
    have := congrFun he' p
    rw [Equiv.Perm.mul_apply, this, ← hσ p]; simp
  · intro a _ b _ hab
    exact mul_left_cancel hab
  · intro e he
    refine ⟨σ * e, ?_, by simp⟩
    have he' := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext p
    have := congrFun he' p
    rw [Equiv.Perm.mul_apply, this, hσ p]

theorem mass_eq {n m : ℕ} (x : Fin m → Fin n) (hx : Function.Injective x)
    (G : (Fin m → Fin n) → Bool) :
    (univ.filter (fun e : Equiv.Perm (Fin n) => G (fun p => e (x p)) = true)).card =
    (univ.filter (fun e : Equiv.Perm (Fin n) => (fun p => e (x p)) = x)).card *
    (univ.filter (fun y : Fin m → Fin n => Function.Injective y ∧ G y = true)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Equiv.Perm (Fin n) => fun p => e (x p))
    (t := univ.filter (fun y : Fin m → Fin n => Function.Injective y ∧ G y = true))]
  · rw [Finset.sum_const_nat (m := (univ.filter (fun e : Equiv.Perm (Fin n) => (fun p => e (x p)) = x)).card)]
    · ring
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← fiber_card x hx y hy.1, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro e _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hy.2, h⟩
  · intro e he
    have he' := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact ⟨fun p q hpq => hx (e.injective hpq), he'⟩

theorem mass_congr {n m : ℕ} (x : Fin m → Fin n) (hx : Function.Injective x)
    (G1 G2 : (Fin m → Fin n) → Bool)
    (h : (univ.filter (fun y : Fin m → Fin n => Function.Injective y ∧ G1 y = true)).card =
      (univ.filter (fun y : Fin m → Fin n => Function.Injective y ∧ G2 y = true)).card) :
    (univ.filter (fun e : Equiv.Perm (Fin n) => G1 (fun p => e (x p)) = true)).card =
    (univ.filter (fun e : Equiv.Perm (Fin n) => G2 (fun p => e (x p)) = true)).card := by
  rw [mass_eq x hx G1, mass_eq x hx G2, h]

theorem card_cons {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (P : (Fin (m+1) → α) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a : α, (univ.filter (fun y : Fin m → α => P (Fin.cons a y))).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ (fun _ => rfl)).symm

theorem inj2 {α : Type} [DecidableEq α] (a b : α) : Function.Injective (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → α) ↔ a ≠ b := by
  simp [Fin.cons_injective_iff, Fin.exists_fin_succ, eq_comm, Function.injective_of_subsingleton]
theorem inj3 {α : Type} [DecidableEq α] (a b c : α) : Function.Injective (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → α) ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  simp [Fin.cons_injective_iff, Fin.exists_fin_succ, eq_comm, Function.injective_of_subsingleton]
  tauto
theorem inj4 {α : Type} [DecidableEq α] (a b c d : α) : Function.Injective (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → α) ↔ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  simp [Fin.cons_injective_iff, Fin.exists_fin_succ, eq_comm, Function.injective_of_subsingleton]
  tauto
theorem card_fin0 {α : Type} [Fintype α] (P : (Fin 0 → α) → Prop) [DecidablePred P] :
    (univ.filter P).card = if P Fin.elim0 then 1 else 0 := by
  rw [Finset.card_filter]
  rw [Fintype.sum_unique]
  congr 1

def massF (p : Equiv.Perm (Fin 25) → Bool) : ℕ := (univ.filter (fun e => p e = true)).card

theorem mass2 (i j : Fin 25) (hij : i ≠ j) (G1 G2 : Fin 25 → Fin 25 → Bool)
    (h : (∑ a : Fin 25, ∑ b : Fin 25, if G1 a b = true ∧ a ≠ b then 1 else 0 : ℕ) =
      ∑ a : Fin 25, ∑ b : Fin 25, if G2 a b = true ∧ a ≠ b then 1 else 0) :
    massF (fun e => G1 (e i) (e j)) = massF (fun e => G2 (e i) (e j)) := by
  have hx : Function.Injective (Fin.cons i (Fin.cons j Fin.elim0) : Fin 2 → Fin 25) := (inj2 i j).2 hij
  have hc : ∀ G : Fin 25 → Fin 25 → Bool,
      (univ.filter (fun y : Fin 2 → Fin 25 => Function.Injective y ∧ G (y 0) (y 1) = true)).card =
      ∑ a : Fin 25, ∑ b : Fin 25, if G a b = true ∧ a ≠ b then 1 else 0 := by
    intro G
    simp only [card_cons, card_fin0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact if_congr ((and_congr (inj2 a b) Iff.rfl).trans and_comm) rfl rfl
  exact mass_congr _ hx (fun y => G1 (y 0) (y 1)) (fun y => G2 (y 0) (y 1)) (by rw [hc, hc, h])

theorem mass3 (i j k : Fin 25) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (G1 G2 : Fin 25 → Fin 25 → Fin 25 → Bool)
    (h : (∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25,
        if G1 a b c = true ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0 : ℕ) =
      ∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25,
        if G2 a b c = true ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0) :
    massF (fun e => G1 (e i) (e j) (e k)) = massF (fun e => G2 (e i) (e j) (e k)) := by
  have hx : Function.Injective (Fin.cons i (Fin.cons j (Fin.cons k Fin.elim0)) : Fin 3 → Fin 25) :=
    (inj3 i j k).2 ⟨hij, hik, hjk⟩
  have hc : ∀ G : Fin 25 → Fin 25 → Fin 25 → Bool,
      (univ.filter (fun y : Fin 3 → Fin 25 =>
        Function.Injective y ∧ G (y 0) (y 1) (y 2) = true)).card =
      ∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25,
        if G a b c = true ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0 := by
    intro G
    simp only [card_cons, card_fin0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    exact if_congr ((and_congr (inj3 a b c) Iff.rfl).trans and_comm) rfl rfl
  exact mass_congr _ hx (fun y => G1 (y 0) (y 1) (y 2)) (fun y => G2 (y 0) (y 1) (y 2))
    (by rw [hc, hc, h])

theorem mass4 (i j k l : Fin 25) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l)
    (G1 G2 : Fin 25 → Fin 25 → Fin 25 → Fin 25 → Bool)
    (h : (∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
        if G1 a b c d = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0 : ℕ) =
      ∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
        if G2 a b c d = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0) :
    massF (fun e => G1 (e i) (e j) (e k) (e l)) = massF (fun e => G2 (e i) (e j) (e k) (e l)) := by
  have hx : Function.Injective
      (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l Fin.elim0))) : Fin 4 → Fin 25) :=
    (inj4 i j k l).2 ⟨hij, hik, hil, hjk, hjl, hkl⟩
  have hc : ∀ G : Fin 25 → Fin 25 → Fin 25 → Fin 25 → Bool,
      (univ.filter (fun y : Fin 4 → Fin 25 =>
        Function.Injective y ∧ G (y 0) (y 1) (y 2) (y 3) = true)).card =
      ∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
        if G a b c d = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0 := by
    intro G
    simp only [card_cons, card_fin0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    exact if_congr ((and_congr (inj4 a b c d) Iff.rfl).trans and_comm) rfl rfl
  exact mass_congr _ hx (fun y => G1 (y 0) (y 1) (y 2) (y 3)) (fun y => G2 (y 0) (y 1) (y 2) (y 3))
    (by rw [hc, hc, h])

theorem Yrefl : ∀ a : Fin 25, Y a a = false := by decide
theorem Nrefl : ∀ a : Fin 25, N a a = false := by decide

theorem massF_or (p q : Equiv.Perm (Fin 25) → Bool) :
    massF (fun e => p e || q e) + massF (fun e => p e && q e) = massF p + massF q := by
  unfold massF
  simp only [Bool.or_eq_true, Bool.and_eq_true, Finset.filter_or, Finset.filter_and]
  exact Finset.card_union_add_card_inter _ _

def S4 (G : Fin 25 → Fin 25 → Bool) (a : Fin 25) : ℕ :=
  ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
    if (G a b && G c d) = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0

theorem c4_0 : S4 Y 0 = S4 N 0 := by decide +kernel
theorem c4_1 : S4 Y 1 = S4 N 1 := by decide +kernel
theorem c4_2 : S4 Y 2 = S4 N 2 := by decide +kernel
theorem c4_3 : S4 Y 3 = S4 N 3 := by decide +kernel
theorem c4_4 : S4 Y 4 = S4 N 4 := by decide +kernel
theorem c4_5 : S4 Y 5 = S4 N 5 := by decide +kernel
theorem c4_6 : S4 Y 6 = S4 N 6 := by decide +kernel
theorem c4_7 : S4 Y 7 = S4 N 7 := by decide +kernel
theorem c4_8 : S4 Y 8 = S4 N 8 := by decide +kernel
theorem c4_9 : S4 Y 9 = S4 N 9 := by decide +kernel
theorem c4_10 : S4 Y 10 = S4 N 10 := by decide +kernel
theorem c4_11 : S4 Y 11 = S4 N 11 := by decide +kernel
theorem c4_12 : S4 Y 12 = S4 N 12 := by decide +kernel
theorem c4_13 : S4 Y 13 = S4 N 13 := by decide +kernel
theorem c4_14 : S4 Y 14 = S4 N 14 := by decide +kernel
theorem c4_15 : S4 Y 15 = S4 N 15 := by decide +kernel
theorem c4_16 : S4 Y 16 = S4 N 16 := by decide +kernel
theorem c4_17 : S4 Y 17 = S4 N 17 := by decide +kernel
theorem c4_18 : S4 Y 18 = S4 N 18 := by decide +kernel
theorem c4_19 : S4 Y 19 = S4 N 19 := by decide +kernel
theorem c4_20 : S4 Y 20 = S4 N 20 := by decide +kernel
theorem c4_21 : S4 Y 21 = S4 N 21 := by decide +kernel
theorem c4_22 : S4 Y 22 = S4 N 22 := by decide +kernel
theorem c4_23 : S4 Y 23 = S4 N 23 := by decide +kernel
theorem c4_24 : S4 Y 24 = S4 N 24 := by decide +kernel

theorem c4a (a : Fin 25) : S4 Y a = S4 N a := by
  fin_cases a
  exacts [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10, c4_11, c4_12, c4_13, c4_14, c4_15, c4_16, c4_17, c4_18, c4_19, c4_20, c4_21, c4_22, c4_23, c4_24]

theorem c4 : (∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
        if (Y a b && Y c d) = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0 : ℕ) =
      ∑ a : Fin 25, ∑ b : Fin 25, ∑ c : Fin 25, ∑ d : Fin 25,
        if (N a b && N c d) = true ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then 1 else 0 :=
  Finset.sum_congr rfl fun a _ => c4a a

theorem mass_single (i j : Fin 25) :
    massF (fun e => Y (e i) (e j)) = massF (fun e => N (e i) (e j)) := by
  by_cases hij : i = j
  · subst hij; simp [massF, Yrefl, Nrefl]
  · exact mass2 i j hij Y N (by decide +kernel)

theorem mass_and (i j k l : Fin 25) :
    massF (fun e => Y (e i) (e j) && Y (e k) (e l)) =
      massF (fun e => N (e i) (e j) && N (e k) (e l)) := by
  by_cases hij : i = j
  · subst hij; simp [massF, Yrefl, Nrefl]
  by_cases hkl : k = l
  · subst hkl; simp [massF, Yrefl, Nrefl]
  by_cases hki : k = i
  · rw [hki] at hkl ⊢
    by_cases hlj : l = j
    · rw [hlj]
      exact mass2 i j hij (fun a b => Y a b && Y a b) (fun a b => N a b && N a b) (by decide +kernel)
    · exact mass3 i j l hij hkl (Ne.symm hlj) (fun a b c => Y a b && Y a c)
        (fun a b c => N a b && N a c) (by decide +kernel)
  by_cases hkj : k = j
  · rw [hkj] at hkl ⊢
    by_cases hli : l = i
    · rw [hli]
      exact mass2 i j hij (fun a b => Y a b && Y b a) (fun a b => N a b && N b a) (by decide +kernel)
    · exact mass3 i j l hij (Ne.symm hli) hkl (fun a b c => Y a b && Y b c)
        (fun a b c => N a b && N b c) (by decide +kernel)
  by_cases hli : l = i
  · rw [hli]
    exact mass3 i j k hij (Ne.symm hki) (Ne.symm hkj) (fun a b c => Y a b && Y c a)
      (fun a b c => N a b && N c a) (by decide +kernel)
  by_cases hlj : l = j
  · rw [hlj]
    exact mass3 i j k hij (Ne.symm hki) (Ne.symm hkj) (fun a b c => Y a b && Y c b)
      (fun a b c => N a b && N c b) (by decide +kernel)
  exact mass4 i j k l hij (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj) hkl
    (fun a b c d => Y a b && Y c d) (fun a b c d => N a b && N c d) c4

theorem mass_all : ∀ i j k l : Fin 25,
    massF (fun e => Y (e i) (e j)) = massF (fun e => N (e i) (e j)) ∧
    massF (fun e => Y (e i) (e j) && Y (e k) (e l)) =
      massF (fun e => N (e i) (e j) && N (e k) (e l)) ∧
    massF (fun e => Y (e i) (e j) || Y (e k) (e l)) =
      massF (fun e => N (e i) (e j) || N (e k) (e l)) := by
  intro i j k l
  have h1 := mass_single i j
  have h2 := mass_single k l
  have h3 := mass_and i j k l
  have hy := massF_or (fun e => Y (e i) (e j)) (fun e => Y (e k) (e l))
  have hn := massF_or (fun e => N (e i) (e j)) (fun e => N (e k) (e l))
  refine ⟨h1, h3, ?_⟩
  omega

end PEqualNP.Outside.L_clb_306_aux

theorem PEqualNP.Outside.L_clb_306 : (
  let yes := fun (i j : Fin 25) =>
    decide (i ≠ j ∧ (i.val + 1) % 25 ≠ j.val ∧ (j.val + 1) % 25 ≠ i.val)
  let no := fun (i j : Fin 25) =>
    decide (i ≠ j ∧ (i.val / 5 ≠ j.val / 5 ∨
      ((i.val + 1) % 5 ≠ j.val % 5 ∧ (j.val + 1) % 5 ≠ i.val % 5)))
  let clique := fun (g : Fin 25 → Fin 25 → Bool) =>
    ∃ s : Finset (Fin 25), s.card = 11 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j = true
  let spanning := fun (g : Fin 25 → Fin 25 → Bool) =>
    ∃ b : Fin 25 → Fin 5,
      (∀ t : Fin 5, (Finset.univ.filter (fun i : Fin 25 => b i = t)).card = 5) ∧
      ∀ i j : Fin 25, b i ≠ b j → g i j = true
  let mass := fun (p : Equiv.Perm (Fin 25) → Bool) =>
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 25) => p e = true)).card
  let m := fun (i j : Fin 25) =>
    ((if i = j then 1 else if i.val / 5 ≠ j.val / 5 then 29 / 65
      else if no i j = true then 8 / 13 else 0) : ℚ) / 25
  clique yes ∧ ¬ clique no ∧ spanning no ∧ ¬ spanning yes ∧
    (∀ i j k l : Fin 25,
      mass (fun e => yes (e i) (e j)) = mass (fun e => no (e i) (e j)) ∧
      mass (fun e => yes (e i) (e j) && yes (e k) (e l)) =
        mass (fun e => no (e i) (e j) && no (e k) (e l)) ∧
      mass (fun e => yes (e i) (e j) || yes (e k) (e l)) =
        mass (fun e => no (e i) (e j) || no (e k) (e l))) ∧
    (∀ i j : Fin 25, m i j = m j i) ∧
    (∀ i j : Fin 25, i ≠ j → no i j = false → m i j = 0) ∧
    Finset.univ.sum (fun i : Fin 25 => m i i) = 1 ∧
    Finset.univ.sum (fun i : Fin 25 => Finset.univ.sum (fun j : Fin 25 => m i j)) = 145 / 13 ∧
    (∀ z : Fin 25 → ℚ, 0 ≤ Finset.univ.sum (fun i : Fin 25 =>
      Finset.univ.sum (fun j : Fin 25 => z i * m i j * z j)))
  ) := by
  intro yes no clique spanning mass m
  exact ⟨PEqualNP.Outside.L_clb_306_aux.clique_Y, PEqualNP.Outside.L_clb_306_aux.not_clique_N, PEqualNP.Outside.L_clb_306_aux.spanning_N,
    PEqualNP.Outside.L_clb_306_aux.not_spanning_Y, PEqualNP.Outside.L_clb_306_aux.mass_all, PEqualNP.Outside.L_clb_306_aux.sym, PEqualNP.Outside.L_clb_306_aux.zero,
    PEqualNP.Outside.L_clb_306_aux.tr, PEqualNP.Outside.L_clb_306_aux.tot,
    fun z => PEqualNP.Outside.L_clb_306_aux.psd PEqualNP.Outside.L_clb_306_aux.Mq PEqualNP.Outside.L_clb_306_aux.V _ _ (by norm_num) (by norm_num)
      PEqualNP.Outside.L_clb_306_aux.gram z⟩
