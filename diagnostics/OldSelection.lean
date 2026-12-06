import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_707_aux.OldSelection

open scoped BigOperators

theorem largestFiber {α K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (U : Finset α) (f : α → K) :
    ∃ c : K, U.card ≤ Fintype.card K * (U.filter (fun x => f x = c)).card := by
  classical
  obtain ⟨c, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun k => (U.filter (fun x => f x = k)).card) Finset.univ_nonempty
  refine ⟨c, ?_⟩
  calc
    U.card = ∑ k : K, (U.filter (fun x => f x = k)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _k : K, (U.filter (fun x => f x = c)).card := Finset.sum_le_sum hi
    _ = _ := by simp

theorem binomial_bound (u : ℕ) (hu : 0 < u) :
    (2*u+2).choose u ≤ 4 * (2*u).choose (u-1) := by
  let M := (u-1).factorial * (u+1).factorial
  have a := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2*u+2 by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show u-1 ≤ 2*u by omega)
  rw [show 2*u+2-u=u+2 by omega] at a
  rw [show 2*u-(u-1)=u+1 by omega] at b
  have uf : u.factorial = u*(u-1).factorial := by
    simpa only [show u-1+1=u by omega] using Nat.factorial_succ (u-1)
  have e : (2*u+2).choose u * (u*(u+2)) * M =
      (2*u).choose (u-1) * ((2*u+2)*(2*u+1)) * M := by
    calc
      _ = (2*u+2).choose u * u.factorial * (u+2).factorial := by
        rw [uf, Nat.factorial_succ (u+1)]
        dsimp [M]
        ring
      _ = (2*u+2).factorial := a
      _ = (2*u+2)*((2*u+1)*(2*u).factorial) := by
        rw [Nat.factorial_succ (2*u+1), Nat.factorial_succ (2*u)]
      _ = _ := by
        rw [← b]
        dsimp [M]
        ring
  have e' := Nat.eq_of_mul_eq_mul_right (show 0 < M by dsimp [M]; positivity) e
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < u*(u+2) by positivity)
  calc
    _ = (2*u).choose (u-1) * ((2*u+2)*(2*u+1)) := e'
    _ ≤ (2*u).choose (u-1) * (4*(u*(u+2))) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

theorem select_old (u : ℕ) (hu : 0 < u) {K : Type*} [Fintype K] [Nonempty K]
    (color : Finset (Fin (2*u)) → K) (hK : Fintype.card K ≤ 2*u^2) :
    ∃ (c : K) (C : Finset (Finset (Fin (2*u)))),
      (∀ A ∈ C, (A.card = u-1 ∨ A.card = u+1) ∧ color A = c) ∧
      (2*u+2).choose u < 2*u*(2*(u+1)*C.card) := by
  classical
  let ground : Finset (Fin (2*u)) := Finset.univ
  let L := ground.powersetCard (u-1)
  let H := ground.powersetCard (u+1)
  have cap {a : Finset (Fin (2*u))} (ha : a ∈ L ∪ H) :
      a.card = u-1 ∨ a.card = u+1 := by
    rcases Finset.mem_union.mp ha with hlo | hhi
    · exact Or.inl (Finset.mem_powersetCard.mp hlo).2
    · exact Or.inr (Finset.mem_powersetCard.mp hhi).2
  have dis : Disjoint L H := Finset.disjoint_left.mpr (by
    intro a ha hb
    have h₁ := (Finset.mem_powersetCard.mp ha).2
    have h₂ := (Finset.mem_powersetCard.mp hb).2
    omega)
  let B := (2*u).choose (u-1)
  have symm : (2*u).choose (u+1) = B := by
    have hh := Nat.choose_symm (show u-1 ≤ 2*u by omega)
    rwa [show 2*u-(u-1)=u+1 by omega] at hh
  have hU : (L ∪ H).card = 2*B := by
    rw [Finset.card_union_of_disjoint dis]
    simp only [L,H,ground,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,symm]
    change B + B = 2*B
    omega
  obtain ⟨c,hc⟩ := largestFiber (L ∪ H) color
  let C := (L ∪ H).filter (fun a => color a = c)
  have h₁ : 2*B ≤ 2*(u^2*C.card) := by
    calc
      2*B = (L ∪ H).card := hU.symm
      _ ≤ Fintype.card K * C.card := hc
      _ ≤ (2*u^2)*C.card := Nat.mul_le_mul_right C.card hK
      _ = _ := by ring
  have hB : B ≤ u^2*C.card := by omega
  have posB : 0 < B := Nat.choose_pos (by omega)
  have hC : 0 < C.card := by
    by_contra! hz
    have zero : C.card = 0 := by omega
    rw [zero, Nat.mul_zero] at hB
    omega
  refine ⟨c,C,?_,?_⟩
  · intro A ha
    have h := Finset.mem_filter.mp ha
    exact ⟨cap h.1,h.2⟩
  · calc
      (2*u+2).choose u ≤ 4*B := binomial_bound u hu
      _ ≤ 4*(u^2*C.card) := Nat.mul_le_mul_left 4 hB
      _ < 2*u*(2*(u+1)*C.card) := by nlinarith [Nat.mul_pos hu hC]

end PEqualNP.Outside.L_clb_707_aux.OldSelection
