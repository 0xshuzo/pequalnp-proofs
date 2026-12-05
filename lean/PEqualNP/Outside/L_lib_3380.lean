import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3380_aux

private def base : Equiv.Perm (Fin 10) :=
  ⟨![0,1,5,2,6,3,7,4,8,9], ![0,1,3,5,7,2,4,6,8,9],
    by intro i; fin_cases i <;> decide, by intro i; fin_cases i <;> decide⟩

private def other : Equiv.Perm (Fin 10) :=
  ⟨![0,3,1,4,2,5,6,7,8,9], ![0,2,4,1,3,5,6,7,8,9],
    by intro i; fin_cases i <;> decide, by intro i; fin_cases i <;> decide⟩

private def A : Bool → Equiv.Perm (Fin 10)
  | false => base
  | true => Equiv.refl _

private def B : Bool → Equiv.Perm (Fin 10)
  | false => base
  | true => other

private def color : Bool → Bool → Fin 10 → Fin 3
  | false, false => ![0,1,0,0,0,2,1,1,2,1]
  | false, true => ![0,1,1,2,0,2,0,1,2,1]
  | true, false => ![0,1,0,2,1,2,1,0,2,1]
  | true, true => fun _ => 0

private theorem good (x y : Bool) (h : ¬ (x = true ∧ y = true)) :
    color x y 0 = 0 ∧ color x y 9 = 1 ∧
      ∀ i j : Fin 10, j.val = i.val + 1 →
        color x y (A x i) ≠ color x y (A x j) ∧
        color x y (B y i) ≠ color x y (B y j) := by
  cases x <;> cases y
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (h ⟨rfl, rfl⟩).elim

private theorem ends (x : Bool) :
    A x 0 = 0 ∧ A x 9 = 9 ∧ B x 0 = 0 ∧ B x 9 = 9 := by
  cases x <;> decide

private theorem noFour : ∀ a b c d : Fin 3,
    a ≠ b → b ≠ c → c ≠ d → c ≠ a → a ≠ d → d ≠ b → False := by
  decide +kernel

private def pack {t : ℕ} : Fin t × Fin 10 ≃ Fin (10*t) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm t 10))

private theorem pack_val {t : ℕ} (i : Fin t) (j : Fin 10) :
    (pack (i,j)).val = j.val + 10*i.val := rfl

private def blocks {t : ℕ} (f : Fin t → Equiv.Perm (Fin 10)) :
    Equiv.Perm (Fin (10*t)) :=
  (pack.symm.trans ⟨fun p => (p.1, f p.1 p.2), fun p => (p.1, (f p.1).symm p.2),
    by rintro ⟨i,j⟩; simp, by rintro ⟨i,j⟩; simp⟩).trans pack

private theorem blocks_at {t : ℕ} (f : Fin t → Equiv.Perm (Fin 10))
    (i : Fin t) (j : Fin 10) :
    blocks f (pack (i,j)) = pack (i,f i j) := by
  simp [blocks]

private theorem glue {t : ℕ} (f : Fin t → Equiv.Perm (Fin 10))
    (c : Fin t → Fin 10 → Fin 3) (z : Bool)
    (f0 : ∀ i, f i 0 = 0) (f9 : ∀ i, f i 9 = 9)
    (c0 : ∀ i, c i 0 = 0) (c9 : ∀ i, c i 9 = 1)
    (h : ∀ b i j, j.val = i.val + 1 → c b (f b i) ≠ c b (f b j)) :
    ∀ i j : Fin (10*t),
      (j.val = i.val+1 ∨ (z = true ∧ i.val+1 = 10*t ∧ j.val = 0)) →
      c (pack.symm (blocks f i)).1 (pack.symm (blocks f i)).2 ≠
        c (pack.symm (blocks f j)).1 (pack.symm (blocks f j)).2 := by
  intro i j hij
  obtain ⟨⟨b,r⟩, rfl⟩ := pack.surjective i
  obtain ⟨⟨b',r'⟩, rfl⟩ := pack.surjective j
  simp only [blocks_at, Equiv.symm_apply_apply] 
  simp only [pack_val] at hij
  rcases hij with hstep | ⟨_, hlast, hfirst⟩
  · by_cases hbb : b = b'
    · subst b'
      exact h b r r' (by omega)
    · have hne : b.val ≠ b'.val := fun e => hbb (Fin.ext e)
      have hr : r = 9 := Fin.ext (by omega)
      have hr' : r' = 0 := Fin.ext (by omega)
      rw [hr, hr', f9, f0, c9, c0]
      decide
  · have hr : r = 9 := Fin.ext (by omega)
    have hr' : r' = 0 := Fin.ext (by omega)
    rw [hr, hr', f9, f0, c9, c0]
    decide

end PEqualNP.Outside.L_lib_3380_aux

theorem PEqualNP.Outside.L_lib_3380 :
    ∀ t : Nat, 0 < t →
  let W := Fin t → Bool
  let N := 10*t
  let order := Equiv.Perm (Fin N)
  let proper := fun (c : Fin N → Fin 3) (p : order) (cyclic : Bool) =>
    ∀ i j : Fin N, (j.val = i.val+1 ∨ (cyclic = true ∧ i.val+1 = N ∧ j.val = 0)) →
      c (p i) ≠ c (p j)
  ∃ A B : W → order, ∀ x y, ∀ cyclic : Bool,
    (∀ i, ¬(x i = true ∧ y i = true)) ↔
      ∃ c, proper c (A x) cyclic ∧ proper c (B y) cyclic := by
  open PEqualNP.Outside.L_lib_3380_aux in
  intro t _
  refine ⟨fun x => blocks (fun i => A (x i)), fun y => blocks (fun i => B (y i)), ?_⟩
  intro x y z
  constructor
  · intro h
    let c := fun (i : Fin t) => color (x i) (y i)
    refine ⟨fun j => c (pack.symm j).1 (pack.symm j).2, ?_, ?_⟩
    · exact glue _ c z (fun i => (ends (x i)).1) (fun i => (ends (x i)).2.1)
        (fun i => (good _ _ (h i)).1) (fun i => (good _ _ (h i)).2.1)
        (fun b i j hij => ((good _ _ (h b)).2.2 i j hij).1)
    · exact glue _ c z (fun i => (ends (y i)).2.2.1) (fun i => (ends (y i)).2.2.2)
        (fun i => (good _ _ (h i)).1) (fun i => (good _ _ (h i)).2.1)
        (fun b i j hij => ((good _ _ (h b)).2.2 i j hij).2)
  · rintro ⟨c, ha, hb⟩ i ⟨hx, hy⟩
    let d : Fin 10 → Fin 3 := fun j => c (pack (i,j))
    have pa (a b : Fin 10) (h : b.val = a.val+1) : d (A true a) ≠ d (A true b) := by
      have hh := ha (pack (i,a)) (pack (i,b)) (Or.inl (by simp only [pack_val]; omega))
      simpa only [blocks_at, hx] using hh
    have pb (a b : Fin 10) (h : b.val = a.val+1) : d (B true a) ≠ d (B true b) := by
      have hh := hb (pack (i,a)) (pack (i,b)) (Or.inl (by simp only [pack_val]; omega))
      simpa only [blocks_at, hy] using hh
    exact noFour (d 1) (d 2) (d 3) (d 4)
      (pa 1 2 rfl) (pa 2 3 rfl) (pa 3 4 rfl) (pb 1 2 rfl) (pb 2 3 rfl) (pb 3 4 rfl)
