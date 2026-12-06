import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2511_aux

private def tied (z : Fin 3 → ℤ) : Prop :=
  min (z 0) (z 1) ≤ z 2 ∧ min (z 0) (z 2) ≤ z 1 ∧ min (z 1) (z 2) ≤ z 0

private def ray (x y : ℤ) : Prop :=
  (x = 0 ∧ 0 ≤ y) ∨ (y = 0 ∧ 0 ≤ x) ∨ (x = y ∧ x ≤ 0)

private theorem tied_ray (z : Fin 3 → ℤ) : tied z ↔ ray (z 1 - z 0) (z 2 - z 0) := by
  unfold tied ray
  omega

set_option maxHeartbeats 2500000 in
private theorem four_points (x y a b c d : ℤ) (ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0)
    (h₀ : ray x y) (h₁ : ray (x+a) (y+b)) (h₂ : ray (x+c) (y+d))
    (h₃ : ray (x+a+c) (y+b+d)) :
    (x = 0 ∧ 0 ≤ y ∧ a = 0) ∨ (y = 0 ∧ 0 ≤ x ∧ b = 0) ∨ (x = y ∧ x ≤ 0 ∧ a = b) := by
  rcases h₀ with h₀ | h₀ | h₀ <;> rcases h₁ with h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ <;> rcases h₃ with h₃ | h₃ | h₃ <;> omega

private theorem cases_three (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 :=
  (by decide +kernel : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a

private noncomputable def bad {n : ℕ} (d : Fin 3 → Fin n → ℤ) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => ∃ a b : Fin 3, d a j ≠ d b j)

private theorem mem_bad {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) :
    i ∈ bad d ↔ ∃ a b : Fin 3, d a i ≠ d b i := by simp [bad]

private theorem safe {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) (h : i ∉ bad d) :
    ∀ a b, d a i = d b i := by
  intro a b
  by_contra h'
  exact h ((mem_bad d i).mpr ⟨a, b, h'⟩)

private theorem bad_dir {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) (h : i ∈ bad d) :
    d 1 i - d 0 i ≠ 0 ∨ d 2 i - d 0 i ≠ 0 := by
  obtain ⟨a,b,hab⟩ := (mem_bad d i).mp h
  by_contra! hc
  apply hab
  rcases cases_three a with rfl | rfl | rfl <;>
    rcases cases_three b with rfl | rfl | rfl <;> omega

private def scores {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (S : Finset (Fin n)) (a : Fin 3) : ℤ := u a + ∑ j ∈ S, d a j

private def flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then S.erase i else insert i S

private theorem flip_mem {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (h : j ≠ i) :
    j ∈ flip S i ↔ j ∈ S := by
  by_cases hi : i ∈ S <;> simp [flip,hi,h]

private theorem flip_score {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (S : Finset (Fin n)) (i : Fin n) (a : Fin 3) :
    scores u d (flip S i) a =
      scores u d S a + if i ∈ S then - d a i else d a i := by
  by_cases h : i ∈ S
  · simp only [flip, h, ite_true, scores]
    have hs := Finset.sum_erase_add S (d a) h
    omega
  · simp [flip, h, scores, Finset.sum_insert, add_left_comm, add_comm]

private theorem ray_at {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (h : ∀ S, tied (scores u d S)) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ bad d) (hj : j ∈ bad d) (S : Finset (Fin n)) :
    let z := scores u d S
    (z 0 = z 1 ∧ z 0 ≤ z 2 ∧ d 0 i = d 1 i) ∨
    (z 0 = z 2 ∧ z 0 ≤ z 1 ∧ d 0 i = d 2 i) ∨
    (z 1 = z 2 ∧ z 1 ≤ z 0 ∧ d 1 i = d 2 i) := by
  let a (r : Fin 3) := if i ∈ S then -d r i else d r i
  let b (r : Fin 3) := if j ∈ S then -d r j else d r j
  let x := scores u d S 1 - scores u d S 0
  let y := scores u d S 2 - scores u d S 0
  have hai : a 1 - a 0 ≠ 0 ∨ a 2 - a 0 ≠ 0 := by
    have hh := bad_dir d i hi
    by_cases hh' : i ∈ S <;> simp only [a, hh', ite_true, ite_false] <;> omega
  have hbj : b 1 - b 0 ≠ 0 ∨ b 2 - b 0 ≠ 0 := by
    have hh := bad_dir d j hj
    by_cases hh' : j ∈ S <;> simp only [b, hh', ite_true, ite_false] <;> omega
  have flu (r : Fin 3) : scores u d (flip (flip S i) j) r = scores u d S r + a r + b r := by
    rw [flip_score, flip_score, if_congr (flip_mem S i j hij.symm) rfl rfl]
  have h₁ : ray (x+(a 1-a 0)) (y+(a 2-a 0)) := by
    have h' := (tied_ray _).mp (h (flip S i))
    simp only [flip_score] at h'
    convert h' using 1 <;> dsimp only [x,y,a] <;> ring
  have h₂ : ray (x+(b 1-b 0)) (y+(b 2-b 0)) := by
    have h' := (tied_ray _).mp (h (flip S j))
    simp only [flip_score] at h'
    convert h' using 1 <;> dsimp only [x,y,b] <;> ring
  have h₃ : ray (x+(a 1-a 0)+(b 1-b 0)) (y+(a 2-a 0)+(b 2-b 0)) := by
    have h' := (tied_ray _).mp (h (flip (flip S i) j))
    simp only [flu] at h'
    convert h' using 1 <;> dsimp only [x,y] <;> ring
  have hf := four_points x y (a 1-a 0) (a 2-a 0) (b 1-b 0) (b 2-b 0) hai hbj
    ((tied_ray _).mp (h S)) h₁ h₂ h₃
  by_cases hS : i ∈ S <;> simp only [x,y,a,hS,ite_true,ite_false] at hf <;> dsimp only <;> omega

private theorem pair_global {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (h : ∀ S, tied (scores u d S)) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ bad d) (hj : j ∈ bad d) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ S,
      scores u d S a = scores u d S b ∧ ∀ k, scores u d S a ≤ scores u d S k := by
  have hb := bad_dir d i hi
  by_cases h01 : d 0 i = d 1 i
  · refine ⟨0,1,by decide,fun S => ?_⟩
    have hS := ray_at u d h hij hi hj S
    dsimp only at hS
    have ht : scores u d S 0 = scores u d S 1 ∧ scores u d S 0 ≤ scores u d S 2 := by omega
    refine ⟨ht.1, fun k => ?_⟩
    rcases cases_three k with rfl | rfl | rfl <;> omega
  · by_cases h02 : d 0 i = d 2 i
    · refine ⟨0,2,by decide,fun S => ?_⟩
      have hS := ray_at u d h hij hi hj S
      dsimp only at hS
      have ht : scores u d S 0 = scores u d S 2 ∧ scores u d S 0 ≤ scores u d S 1 := by omega
      refine ⟨ht.1, fun k => ?_⟩
      rcases cases_three k with rfl | rfl | rfl <;> omega
    · refine ⟨1,2,by decide,fun S => ?_⟩
      have hS := ray_at u d h hij hi hj S
      dsimp only at hS
      have ht : scores u d S 1 = scores u d S 2 ∧ scores u d S 1 ≤ scores u d S 0 := by omega
      refine ⟨ht.1, fun k => ?_⟩
      rcases cases_three k with rfl | rfl | rfl <;> omega

private theorem min_score {n : ℕ} (c : Fin n → ℤ) (S : Finset (Fin n)) :
    (∑ j : Fin n, min 0 (c j)) ≤ ∑ j ∈ S, c j := by
  have he : (∑ j ∈ S, c j) = ∑ j : Fin n, if j ∈ S then c j else 0 := by simp
  rw [he]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

private theorem min_attained {n : ℕ} (c : Fin n → ℤ) :
    (∑ j ∈ Finset.univ.filter (fun j => c j < 0), c j) =
      ∑ j : Fin n, min 0 (c j) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : c j < 0
  · simp [hj, min_eq_right hj.le]
  · simp [hj, min_eq_left (le_of_not_gt hj)]

theorem main (n : ℕ) (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ) :
    (∀ S : Finset (Fin n), tied (scores u d S)) ↔
    (∃ a b : Fin 3, a ≠ b ∧ u a = u b ∧ d a = d b ∧
      ∀ k : Fin 3, 0 ≤ u k - u a + ∑ j : Fin n, min 0 (d k j - d a j)) ∨
    ((bad d).card ≤ 1 ∧ tied u ∧ tied (scores u d Finset.univ)) := by
  constructor
  · intro h
    by_cases hbad : (bad d).card ≤ 1
    · have he : scores u d ∅ = u := by funext r; simp [scores]
      exact Or.inr ⟨hbad, he ▸ h ∅, h Finset.univ⟩
    obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hbad)
    obtain ⟨a,b,hab,hpair⟩ := pair_global u d h hij hi hj
    have hU : u a = u b := by simpa [scores] using (hpair ∅).1
    refine Or.inl ⟨a,b,hab,hU,?_,fun k => ?_⟩
    · funext j
      have h' := (hpair {j}).1
      simp [scores, hU] at h'
      exact h'
    · let S := Finset.univ.filter fun j => d k j - d a j < 0
      have h' := (hpair S).2 k
      rw [← min_attained (fun j => d k j - d a j), Finset.sum_sub_distrib]
      simp only [scores, S] at h'
      omega
  · rintro (⟨a,b,hab,hu,hd,hmin⟩ | ⟨hone,h0,hfull⟩) S
    · have he : scores u d S a = scores u d S b := by simp [scores,hu,hd]
      have hle (k : Fin 3) : scores u d S a ≤ scores u d S k := by
        have hp := min_score (fun j => d k j - d a j) S
        rw [Finset.sum_sub_distrib] at hp
        have ht := hmin k
        dsimp only [scores]
        omega
      have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      rcases cases_three a with rfl | rfl | rfl <;>
        rcases cases_three b with rfl | rfl | rfl <;> unfold tied <;> first | exact (hab rfl).elim | omega
    · by_cases hsub : bad d ⊆ S
      · let L := Finset.univ \ S
        have hsafe (i : Fin n) (hi : i ∈ L) : i ∉ bad d :=
          fun hn => (Finset.mem_sdiff.mp hi).2 (hsub hn)
        have he (a : Fin 3) : scores u d Finset.univ a =
            scores u d S a + ∑ i ∈ L, d 0 i := by
          have hh : (∑ i ∈ L, d a i) = ∑ i ∈ L, d 0 i :=
            Finset.sum_congr rfl fun i hi => safe d i (hsafe i hi) a 0
          have hsum := Finset.sum_sdiff (f := d a) S.subset_univ
          change (∑ i ∈ L, d a i) + (∑ i ∈ S, d a i) = ∑ i : Fin n, d a i at hsum
          dsimp only [scores]
          omega
        unfold tied at *
        rw [he 0, he 1, he 2] at hfull
        omega
      · have hsafe (i : Fin n) (hi : i ∈ S) : i ∉ bad d := by
          intro hib
          apply hsub
          intro j hjb
          have hji := Finset.card_le_one_iff.mp hone hjb hib
          simpa [hji] using hi
        have he (a : Fin 3) : scores u d S a = u a + ∑ i ∈ S, d 0 i := by
          exact congrArg (u a + ·) (Finset.sum_congr rfl fun i hi => safe d i (hsafe i hi) a 0)
        unfold tied at *
        rw [he 0, he 1, he 2]
        omega

end PEqualNP.Outside.L_lib_2511_aux

theorem PEqualNP.Outside.L_lib_2511 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let tied := fun z : Fin 3 → Int =>
    min (z 0) (z 1) ≤ z 2 ∧ min (z 0) (z 2) ≤ z 1 ∧ min (z 1) (z 2) ≤ z 0
  let test := fun (u : Fin 3 → Int) (d : Fin 3 → Fin n → Int) =>
    (∃ a b : Fin 3, a ≠ b ∧ u a = u b ∧ d a = d b ∧
      ∀ k : Fin 3, 0 ≤ u k - u a + ∑ j : Fin n, min 0 (d k j - d a j)) ∨
    ((Finset.univ.filter (fun j : Fin n => ∃ a b : Fin 3, d a j ≠ d b j)).card ≤ 1 ∧
      tied u ∧ tied (fun r => u r + ∑ j : Fin n, d r j))
  ∀ (u : Fin 3 → Int) (d : Fin 3 → Fin n → Int),
    (∀ S : Finset (Fin n), tied (fun r => u r + ∑ j ∈ S, d r j)) ↔ test u d := by
  intro n tied test u d
  exact PEqualNP.Outside.L_lib_2511_aux.main n u d
