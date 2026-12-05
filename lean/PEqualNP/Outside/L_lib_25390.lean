import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25390

def B : List Bool := [false, true]
def F3 : List (Fin 3) := List.finRange 3
def bf (x0 x1 : Fin 3) : Bool → Fin 3 := fun a => if a then x1 else x0
def bf2 (p00 p01 p10 p11 : Fin 3) : Bool → Bool → Fin 3 :=
  fun a b => if a then (if b then p11 else p10) else (if b then p01 else p00)
def third (p q : Fin 3) : Fin 3 := -(p + q)

def fM (x y : Bool → Fin 3) (a b : Bool) : Fin 3 :=
  if y b = x (!a) then third (x false) (x true) else x (!a)
def mOKb (M : Bool → Bool → Fin 3) (x y : Bool → Fin 3) : Bool :=
  B.all (fun a => B.all (fun b => M a b != x a && M a b != y b)) && B.all (fun b => M false b != M true b)
def crossb (c : Bool) (M N : Bool → Bool → Fin 3) : Bool :=
  B.all fun a => B.all fun b => B.all fun g => B.all fun d =>
    !(xor (xor a b) (xor g d) == !c) || M a b != N g d
def concl (c : Bool) (x y z w : Bool → Fin 3) : Bool :=
  F3.any (fun k => B.all fun t => x t != k && y t != k && z t != k && w t != k) &&
    (((x false == y false) == (z false == w false)) == !c)

def chkU : Bool := F3.all fun x0 => F3.all fun x1 => F3.all fun y0 => F3.all fun y1 =>
  F3.all fun p00 => F3.all fun p01 => F3.all fun p10 => F3.all fun p11 =>
    !(x0 != x1 && y0 != y1 && mOKb (bf2 p00 p01 p10 p11) (bf x0 x1) (bf y0 y1)) ||
      (B.all fun a => B.all fun b => bf2 p00 p01 p10 p11 a b == fM (bf x0 x1) (bf y0 y1) a b)

def chk1 : Bool := B.all fun c => F3.all fun x0 => F3.all fun x1 => F3.all fun y0 => F3.all fun y1 => F3.all fun z0 => F3.all fun z1 => F3.all fun w0 => F3.all fun w1 =>
  !(x0 != x1 && y0 != y1 && z0 != z1 && w0 != w1 &&
      crossb c (fM (bf x0 x1) (bf y0 y1)) (fM (bf z0 z1) (bf w0 w1))) ||
    concl c (bf x0 x1) (bf y0 y1) (bf z0 z1) (bf w0 w1)

def chk2 : Bool := B.all fun c => F3.all fun x0 => F3.all fun x1 => F3.all fun y0 => F3.all fun y1 => F3.all fun z0 => F3.all fun z1 => F3.all fun w0 => F3.all fun w1 =>
  !(x0 != x1 && y0 != y1 && z0 != z1 && w0 != w1 && concl c (bf x0 x1) (bf y0 y1) (bf z0 z1) (bf w0 w1)) ||
    (mOKb (fM (bf x0 x1) (bf y0 y1)) (bf x0 x1) (bf y0 y1) && mOKb (fM (bf z0 z1) (bf w0 w1)) (bf z0 z1) (bf w0 w1) &&
      crossb c (fM (bf x0 x1) (bf y0 y1)) (fM (bf z0 z1) (bf w0 w1)))

theorem chkU_t : chkU = true := by decide +kernel
theorem chk1_t : chk1 = true := by decide +kernel
theorem chk2_t : chk2 = true := by decide +kernel

theorem allB {p : Bool → Bool} (h : B.all p = true) (b : Bool) : p b = true := by
  simp only [B, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

theorem allF3 {p : Fin 3 → Bool} (h : F3.all p = true) (x : Fin 3) : p x = true :=
  List.all_eq_true.1 h x (List.mem_finRange x)

theorem bf_eta (x : Bool → Fin 3) : bf (x false) (x true) = x := by
  funext a; cases a <;> rfl

theorem bf2_eta (M : Bool → Bool → Fin 3) :
    bf2 (M false false) (M false true) (M true false) (M true true) = M := by
  funext a b; cases a <;> cases b <;> rfl

theorem mOKb_iff (M : Bool → Bool → Fin 3) (x y : Bool → Fin 3) : mOKb M x y = true ↔
    (∀ a b, M a b ≠ x a ∧ M a b ≠ y b) ∧ ∀ b, M false b ≠ M true b := by
  simp [mOKb, B, Bool.forall_bool]

theorem crossb_iff (c : Bool) (M N : Bool → Bool → Fin 3) : crossb c M N = true ↔
    ∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → M a b ≠ N g d := by
  cases c <;> simp [crossb, B, Bool.forall_bool]

theorem concl_iff (c : Bool) (x y z w : Bool → Fin 3) : concl c x y z w = true ↔
    (∃ k, ∀ t, x t ≠ k ∧ y t ≠ k ∧ z t ≠ k ∧ w t ≠ k) ∧
      ((x false = y false ↔ z false = w false) ↔ c = false) := by
  cases c <;> simp [concl, B, F3, Bool.forall_bool, and_assoc] <;> tauto

theorem uniq (M : Bool → Bool → Fin 3) (x y : Bool → Fin 3) (hx : x false ≠ x true)
    (hy : y false ≠ y true) (hM : mOKb M x y = true) : M = fM x y := by
  have H := allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 chkU_t (x false)) (x true)) (y false))
    (y true)) (M false false)) (M false true)) (M true false)) (M true true)
  beta_reduce at H
  rw [bf2_eta, bf_eta, bf_eta] at H
  have hc : (x false != x true && y false != y true && mOKb M x y) = true := by simp [hx, hy, hM]
  rw [hc, Bool.not_true, Bool.false_or] at H
  funext a b
  have := allB (allB H a) b
  simpa using this

theorem part1 (c : Bool) (l : Fin 4 → Bool → Fin 3) (m n : Bool → Bool → Fin 3)
    (hl : ∀ i : Fin 4, l i false ≠ l i true)
    (h : (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
      (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
      (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d)) :
    (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) ∧
      (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := uniq m (l 0) (l 1) (hl 0) (hl 1)
    ((mOKb_iff _ _ _).2 ⟨fun a b => ⟨(h1 a b).1, (h1 a b).2.1⟩, fun b => (h2 b).1⟩)
  have hn := uniq n (l 2) (l 3) (hl 2) (hl 3)
    ((mOKb_iff _ _ _).2 ⟨fun a b => ⟨(h1 a b).2.2.1, (h1 a b).2.2.2⟩, fun b => (h2 b).2⟩)
  have hcr : crossb c (fM (l 0) (l 1)) (fM (l 2) (l 3)) = true := by
    rw [crossb_iff, ← hm, ← hn]; exact h3
  have H := allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allB chk1_t c) (l 0 false)) (l 0 true))
    (l 1 false)) (l 1 true)) (l 2 false)) (l 2 true)) (l 3 false)) (l 3 true)
  beta_reduce at H
  rw [bf_eta, bf_eta, bf_eta, bf_eta] at H
  have hc : (l 0 false != l 0 true && l 1 false != l 1 true && l 2 false != l 2 true && l 3 false != l 3 true &&
      crossb c (fM (l 0) (l 1)) (fM (l 2) (l 3))) = true := by
    simp [hl 0, hl 1, hl 2, hl 3, hcr]
  rw [hc, Bool.not_true, Bool.false_or, concl_iff] at H
  obtain ⟨⟨k, hk⟩, hpar⟩ := H
  refine ⟨⟨k, fun i t => ?_⟩, hpar⟩
  fin_cases i
  · exact (hk t).1
  · exact (hk t).2.1
  · exact (hk t).2.2.1
  · exact (hk t).2.2.2

theorem part2 (c : Bool) (l : Fin 4 → Bool → Fin 3) (hl : ∀ i : Fin 4, l i false ≠ l i true)
    (hk : ∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k)
    (hpar : ((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) :
    ∃ m n : Bool → Bool → Fin 3,
    (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
    (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d) := by
  have hcon : concl c (l 0) (l 1) (l 2) (l 3) = true := by
    rw [concl_iff]
    obtain ⟨k, hk⟩ := hk
    exact ⟨⟨k, fun t => ⟨hk 0 t, hk 1 t, hk 2 t, hk 3 t⟩⟩, hpar⟩
  have H := allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allF3 (allB chk2_t c) (l 0 false)) (l 0 true))
    (l 1 false)) (l 1 true)) (l 2 false)) (l 2 true)) (l 3 false)) (l 3 true)
  beta_reduce at H
  rw [bf_eta, bf_eta, bf_eta, bf_eta] at H
  have hc : (l 0 false != l 0 true && l 1 false != l 1 true && l 2 false != l 2 true && l 3 false != l 3 true &&
      concl c (l 0) (l 1) (l 2) (l 3)) = true := by
    simp [hl 0, hl 1, hl 2, hl 3, hcon]
  rw [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, mOKb_iff, mOKb_iff, crossb_iff] at H
  obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hcr⟩ := H
  exact ⟨fM (l 0) (l 1), fM (l 2) (l 3), fun a b => ⟨(hm1 a b).1, (hm1 a b).2, (hn1 a b).1, (hn1 a b).2⟩,
    fun b => ⟨hm2 b, hn2 b⟩, hcr⟩

theorem part3 (nb ne d : ℕ) (inc : ℕ → Fin d → ℕ) (x : ℕ → ZMod 2)
    (hin : ∀ v : ℕ, v < nb → ∀ i : Fin d, inc v i < ne)
    (h2 : ∀ j : ℕ, j < ne →
      ((Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j)).card = 2) :
    ∑ v ∈ Finset.range nb, ∑ i : Fin d, x (inc v i) = 0 := by
  rw [← Finset.sum_product' (f := fun v i => x (inc v i))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range ne) (g := fun p : ℕ × Fin d => inc p.1 p.2) (by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_range.2 (hin _ hp.1 _))]
  apply Finset.sum_eq_zero
  intro j hj
  have e : ∀ p ∈ (Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j),
      x (inc p.1 p.2) = x j := fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, h2 j (Finset.mem_range.1 hj)]
  generalize x j = a
  revert a
  decide

end PEqualNP.Outside.L_lib_25390

theorem PEqualNP.Outside.L_lib_25390 : (
  (∀ (c : Bool) (l : Fin 4 → Bool → Fin 3) (m n : Bool → Bool → Fin 3),
    (∀ i : Fin 4, l i false ≠ l i true) →
    (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
    (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d) →
    (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) ∧ (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false)) ∧ (∀ (c : Bool) (l : Fin 4 → Bool → Fin 3),
    (∀ i : Fin 4, l i false ≠ l i true) → (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) → (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) →
    ∃ m n : Bool → Bool → Fin 3,
    (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
    (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d)) ∧ (∀ (nb ne d : ℕ) (inc : ℕ → Fin d → ℕ) (x : ℕ → ZMod 2),
    (∀ v : ℕ, v < nb → ∀ i : Fin d, inc v i < ne) →
    (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j)).card = 2) →
    ∑ v ∈ Finset.range nb, ∑ i : Fin d, x (inc v i) = 0)
  ) := by
  refine ⟨fun c l m n hl h => PEqualNP.Outside.L_lib_25390.part1 c l m n hl h,
    fun c l hl hk hpar => PEqualNP.Outside.L_lib_25390.part2 c l hl hk hpar,
    fun nb ne d inc x hin h2 => PEqualNP.Outside.L_lib_25390.part3 nb ne d inc x hin h2⟩
