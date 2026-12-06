import PEqualNP.Defs
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.Outside.L_lib_27663

def up (a b : Fin 3) : ℤ := if a + 1 = b then 1 else 0

def arc (a b : Fin 3) : ℤ := 2 * up a b - 1

def jump (a b : Fin 3) : ℤ := if a = b then 0 else -2 * arc a b

private theorem twoStep : ∀ a b c : Fin 3, a ≠ b → b ≠ c →
    jump a c = arc a b + arc b c := by decide +kernel

variable {n : ℕ} [NeZero n]

def wind (r : Fin n → Fin 3) : ℤ := ∑ i, jump (r (i - 1)) (r (i + 1))

def steps (r s : Fin n → Fin 3) : ℤ := ∑ i, arc (r i) (s (i + 1))

def linked {α : Type} (p : α → α → Prop) (r s : Fin n → α) : Prop :=
  ∀ i, p (r (i - 1)) (s i) ∧ p (s i) (r (i + 1))

private theorem splitWind {r s : Fin n → Fin 3} (h : linked (· ≠ ·) r s) :
    wind r = steps r s + steps s r := by
  unfold wind steps
  simp only [twoStep _ _ _ (h _).1 (h _).2, Finset.sum_add_distrib]
  congr 1
  simpa using (Equiv.subRight (1 : Fin n)).sum_comp (fun i => arc (r i) (s (i + 1)))

private theorem transport {r s : Fin n → Fin 3} (h : linked (· ≠ ·) r s) :
    wind r = wind s := by
  have rev : linked (· ≠ ·) s r := by
    intro i
    exact ⟨by simpa using (h (i - 1)).2, by simpa using (h (i + 1)).1⟩
  rw [splitWind h, splitWind rev, add_comm]

def adjacent (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

instance (E : List (ℕ × ℕ)) : DecidableRel (adjacent E) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance (p : ℕ → ℕ → Prop) [DecidableRel p] (r s : Fin n → ℕ) :
    Decidable (linked p r s) := inferInstanceAs (Decidable (∀ _, _ ∧ _))

def climb (p : ℕ → ℕ → Prop) (a : ℕ) (r : Fin n → ℕ) :
    List (Fin n → ℕ) → Prop
  | [] => linked p r (fun _ => a)
  | s :: ss => linked p r s ∧ climb p a s ss

instance decClimb (p : ℕ → ℕ → Prop) [DecidableRel p] (a : ℕ) (r : Fin n → ℕ) :
    (rs : List (Fin n → ℕ)) → Decidable (climb p a r rs)
  | [] => inferInstanceAs (Decidable (linked p r _))
  | s :: ss =>
    letI := decClimb p a s ss
    inferInstanceAs (Decidable (linked p r s ∧ climb p a s ss))

private theorem flat {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (g : ∀ e ∈ E, col e.1 ≠ col e.2) {a : ℕ} {r : Fin n → ℕ}
    {rs : List (Fin n → ℕ)} (h : climb (adjacent E) a r rs) :
    wind (col ∘ r) = 0 := by
  have liftLink {u v : Fin n → ℕ} (l : linked (adjacent E) u v) :
      linked (· ≠ ·) (col ∘ u) (col ∘ v) := by
    have edge {x y} : adjacent E x y → col x ≠ col y :=
      fun w => w.elim (g (x,y)) (fun m => (g (y,x) m).symm)
    exact fun i => ⟨edge (l i).1, edge (l i).2⟩
  induction rs generalizing r with
  | nil =>
    rw [transport (liftLink h)]
    simp [wind, jump]
  | cons s ss ih => exact (transport (liftLink h.1)).trans (ih h.2)

theorem impossible (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (g : ∀ e ∈ E, col e.1 ≠ col e.2) (r : Fin n → ℕ)
    (rs : List (Fin n → ℕ)) (a : ℕ) (odd : n % 2 = 1)
    (b : linked (adjacent E) r r) (h : climb (adjacent E) a r rs) : False := by
  let c := col ∘ r
  have edge {x y} : adjacent E x y → col x ≠ col y :=
    fun w => w.elim (g (x,y)) (fun m => (g (y,x) m).symm)
  have bot : linked (· ≠ ·) c c := fun i => ⟨edge (b i).1, edge (b i).2⟩
  have hz := flat g h
  change wind c = 0 at hz

  rw [splitWind bot] at hz
  simp only [steps, arc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hz
  omega

end PEqualNP.Outside.L_lib_27663

open PEqualNP.Outside.L_lib_27663

theorem PEqualNP.Outside.L_lib_27663 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 40), (0, 42), (1, 3), (1, 17), (1, 37), (1, 41), (2, 16), (2, 17), (2, 39), (3, 8), (3, 28), (3, 44), (4, 16), (4, 31), (4, 39), (5, 21), (5, 23), (5, 27), (5, 29), (5, 43), (5, 53), (6, 8), (6, 31), (6, 39), (7, 10), (7, 18), (7, 22), (7, 35), (8, 26), (8, 38), (9, 32), (9, 33), (9, 36), (9, 46), (10, 16), (10, 31), (10, 55), (11, 15), (11, 43), (11, 51), (11, 53), (12, 39), (12, 41), (12, 45), (13, 34), (13, 39), (13, 40), (13, 42), (14, 34), (14, 38), (14, 47), (14, 54), (15, 24), (15, 25), (15, 50), (16, 35), (17, 20), (17, 35), (18, 30), (18, 48), (18, 55), (19, 21), (19, 29), (19, 47), (19, 54), (20, 39), (20, 41), (21, 32), (22, 37), (22, 48), (22, 49), (23, 42), (23, 46), (24, 36), (24, 39), (24, 54), (25, 29), (25, 53), (25, 54), (26, 31), (26, 44), (26, 55), (27, 32), (27, 46), (28, 37), (28, 38), (28, 49), (30, 39), (30, 45), (32, 47), (33, 34), (33, 47), (33, 50), (34, 51), (35, 37), (36, 50), (36, 52), (39, 48), (39, 49), (39, 52), (40, 43), (40, 51), (41, 44), (42, 52), (44, 45), (45, 55), (46, 52), (50, 51)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, g⟩
  by_cases eq : col 39 = col 14
  · have diff : col 39 ≠ col 38 := eq ▸ (g (14,38) (by decide +kernel))
    apply impossible ((39,38) :: _) col (List.forall_mem_cons.mpr ⟨diff, g⟩)
      (![1,3,44,26,55,10,7,35,37] : Fin 9 → ℕ)
      [![28,41,8,45,31,18,16,22,17], ![20,38,12,6,30,4,48,2,49]] 39
    all_goals decide +kernel
  · apply impossible ((39,14) :: _) col (List.forall_mem_cons.mpr ⟨eq, g⟩)
      (![14,34,33,50,36,24,39] : Fin 7 → ℕ)
      [![13,47,51,9,15,52,54], ![19,40,32,11,46,25,42], ![0,21,43,27,53,23,29]] 5
    all_goals decide +kernel
