import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27556_aux

def delta (a b : Fin 3) : ℤ :=
  if b.val = (a.val+1)%3 then 1 else -1

lemma square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    delta a b + delta b c = delta a d + delta d c := by decide +kernel

lemma backtrack : ∀ a b : Fin 3, a ≠ b → delta a b + delta b a = 0 := by
  decide +kernel

section Ring

variable {I : Type*} [Fintype I]

def loop (σ : Equiv.Perm I) (A : I → Fin 3) : ℤ :=
  Finset.univ.sum (fun i => delta (A i) (A (σ i)))

def band (σ : Equiv.Perm I) (A B : I → Fin 3) : ℤ :=
  Finset.univ.sum (fun i => delta (A i) (B (σ i))) +
  Finset.univ.sum (fun i => delta (B i) (A (σ i)))

lemma rotate (σ : Equiv.Perm I) (f : I → ℤ) :
    Finset.univ.sum (fun i => f (σ i)) = Finset.univ.sum f :=
  Equiv.sum_comp σ f

lemma chunks (σ : Equiv.Perm I) (A B : I → Fin 3) :
    band σ A B = Finset.univ.sum
      (fun i => delta (A i) (B (σ i)) + delta (B (σ i)) (A (σ (σ i)))) := by
  rw [Finset.sum_add_distrib]
  exact congrArg (_ + ·) (rotate σ (fun i => delta (B i) (A (σ i)))).symm

lemma first_band (σ : Equiv.Perm I) (A B : I → Fin 3)
    (ha : ∀ i, A i ≠ A (σ i))
    (hab : ∀ i, A i ≠ B (σ i) ∧ B i ≠ A (σ i)) :
    band σ A B = 2*loop σ A := by
  rw [chunks]
  calc
    _ = Finset.univ.sum
          (fun i => delta (A i) (A (σ i)) + delta (A (σ i)) (A (σ (σ i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact square _ _ _ _ (hab i).1 (hab (σ i)).2 (ha i) (ha (σ i))
    _ = 2*loop σ A := by
      rw [Finset.sum_add_distrib,rotate σ (fun i => delta (A i) (A (σ i))),loop]
      ring

lemma deform (σ : Equiv.Perm I) (A B C : I → Fin 3)
    (hab : ∀ i, B i ≠ A (σ i) ∧ A i ≠ B (σ i))
    (hac : ∀ i, A i ≠ C (σ i) ∧ C i ≠ A (σ i)) :
    band σ B A = band σ A C := by
  rw [show band σ B A = band σ A B by unfold band; exact add_comm _ _,chunks,chunks]
  apply Finset.sum_congr rfl
  intro i _
  exact square _ _ _ _ (hab i).2 (hab (σ i)).1 (hac i).1 (hac (σ i)).2

lemma cap_band (σ : Equiv.Perm I) (A B : I → Fin 3) (c : Fin 3)
    (h : ∀ i, B i ≠ c)
    (hab : ∀ i, A i ≠ B (σ i) ∧ B i ≠ A (σ i)) :
    band σ A B = 0 := by
  rw [deform σ B A (fun _ => c) hab (fun i => ⟨h i,(h (σ i)).symm⟩)]
  unfold band
  rw [← rotate σ (fun i => delta (B i) c), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  exact backtrack _ _ (h (σ i))

lemma odd_loop (σ : Equiv.Perm I) (A : I → Fin 3) (hc : Odd (Fintype.card I)) :
    loop σ A ≠ 0 := by
  let g : I → ℤ := fun i => if (A (σ i)).val=((A i).val+1)%3 then 0 else -1
  have he : loop σ A = 2*(Finset.univ.sum g)+(Fintype.card I : ℤ) := by
    unfold loop
    calc
      _ = Finset.univ.sum (fun i => 2*g i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold delta g
        split <;> norm_num
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  obtain ⟨n,hn⟩ := hc
  have hi := congrArg (fun x : ℕ => (x : ℤ)) hn
  push_cast at hi
  intro h
  omega

theorem impossible (σ : Equiv.Perm I) (odd : Odd (Fintype.card I))
    (A : ℕ → I → Fin 3) (r : ℕ) (hr : 0<r) (c : Fin 3)
    (bottom : ∀ i, A 0 i ≠ A 0 (σ i))
    (adj : ∀ r' < r, ∀ i, A r' i ≠ A (r'+1) (σ i) ∧ A (r'+1) i ≠ A r' (σ i))
    (top : ∀ i, A r i ≠ c) : False := by
  have hband : ∀ j < r, band σ (A j) (A (j+1)) = 2*loop σ (A 0) := by
    intro j
    induction j with
    | zero => intro _; exact first_band σ _ _ bottom (adj 0 hr)
    | succ j ih =>
      intro hj
      rw [← deform σ (A (j+1)) (A j) (A (j+2)) (adj j (by omega)) (adj (j+1) hj)]
      exact ih (by omega)
  let j := r-1
  have hj : j+1=r := by omega
  have e := hband j (by omega)
  have z := cap_band σ (A j) (A (j+1)) c (by rwa [hj]) (adj j (by omega))
  exact odd_loop σ (A 0) odd (by omega)

end Ring

namespace Core

def graph : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 20), (0, 39), (1, 13), (1, 21), (1, 23), (1, 42), (2, 11), (2, 25), (2, 27), (2, 35), (3, 17), (3, 36), (4, 36), (4, 38), (4, 41), (5, 7), (5, 36), (5, 38), (6, 36), (6, 37), (6, 44), (7, 18), (7, 31), (7, 32), (8, 9), (8, 19), (8, 36), (9, 16), (9, 26), (9, 45), (10, 20), (10, 21), (10, 23), (10, 39), (11, 22), (11, 23), (11, 41), (11, 42), (12, 13), (12, 36), (12, 37), (13, 28), (13, 40), (13, 41), (14, 18), (14, 22), (14, 30), (14, 31), (15, 24), (15, 28), (15, 34), (15, 43), (16, 17), (16, 36), (17, 39), (17, 45), (18, 33), (18, 38), (19, 26), (19, 27), (19, 35), (20, 33), (20, 38), (21, 28), (21, 34), (22, 33), (22, 35), (23, 33), (24, 26), (24, 29), (24, 45), (25, 36), (25, 42), (26, 30), (27, 36), (28, 37), (29, 30), (29, 31), (29, 43), (30, 35), (31, 44), (32, 36), (32, 44), (34, 39), (34, 45), (36, 40), (37, 43), (40, 42), (43, 44)]
def layers : List (List ℕ) := [[10, 21, 34, 15, 24, 29, 30, 14, 22, 33, 23], [1, 39, 28, 45, 43, 26, 31, 35, 18, 11, 20], [0, 13, 17, 37, 9, 44, 19, 7, 2, 38, 42], [40, 3, 12, 16, 6, 8, 32, 27, 5, 25, 4]]
def site (j : ℕ) (i : Fin 11) : ℕ := ((layers.getD j []).getD i.val 0)
def σ : Equiv.Perm (Fin 11) := Equiv.addRight (1 : Fin 11)

abbrev edge (a b : ℕ) : Prop := (a,b) ∈ graph ∨ (b,a) ∈ graph

lemma cycle_edge : ∀ i, edge (site 0 i) (site 0 (σ i)) := by decide +kernel
lemma layer_edge : ∀ (j : Fin 3) i,
    edge (site j.val i) (site (j.val+1) (σ i)) ∧
    edge (site (j.val+1) i) (site j.val (σ i)) := by decide +kernel
lemma apex_edge : ∀ i, edge (site 3 i) 36 := by decide +kernel

lemma uncolorable (A : ℕ → Fin 3) (h : ∀ e ∈ graph, A e.1 ≠ A e.2) : False := by
  have different {x y : ℕ} (he : edge x y) : A x ≠ A y := by
    rcases he with h₁|h₂
    · exact h (x,y) h₁
    · exact (h (y,x) h₂).symm
  have ho : Odd (Fintype.card (Fin 11)) := ⟨5,rfl⟩
  apply impossible σ ho (fun j i => A (site j i)) 3 (by decide) (A 36)
  · exact fun i => different (cycle_edge i)
  · intro j hj i
    obtain ⟨h₁,h₂⟩ := layer_edge ⟨j,hj⟩ i
    exact ⟨different h₁,different h₂⟩
  · exact fun i => different (apex_edge i)

end Core

end PEqualNP.Outside.L_lib_27556_aux

theorem PEqualNP.Outside.L_lib_27556 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 4), (0, 20), (0, 39), (1, 13), (1, 21), (1, 23), (1, 42), (2, 11), (2, 25), (2, 27), (2, 35), (3, 17), (3, 36), (4, 36), (4, 38), (4, 41), (5, 7), (5, 36), (5, 38), (6, 36), (6, 37), (6, 44), (7, 18), (7, 31), (7, 32), (8, 9), (8, 19), (8, 36), (9, 16), (9, 26), (9, 45), (10, 20), (10, 21), (10, 23), (10, 39), (11, 22), (11, 23), (11, 41), (11, 42), (12, 13), (12, 36), (12, 37), (13, 28), (13, 40), (13, 41), (14, 18), (14, 22), (14, 30), (14, 31), (15, 24), (15, 28), (15, 34), (15, 43), (16, 17), (16, 36), (17, 39), (17, 45), (18, 33), (18, 38), (19, 26), (19, 27), (19, 35), (20, 33), (20, 38), (21, 28), (21, 34), (22, 33), (22, 35), (23, 33), (24, 26), (24, 29), (24, 45), (25, 36), (25, 42), (26, 30), (27, 36), (28, 37), (29, 30), (29, 31), (29, 43), (30, 35), (31, 44), (32, 36), (32, 44), (34, 39), (34, 45), (36, 40), (37, 43), (40, 42), (43, 44)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  open PEqualNP.Outside.L_lib_27556_aux in
  rintro E rfl ⟨A,h⟩
  exact Core.uncolorable A h
