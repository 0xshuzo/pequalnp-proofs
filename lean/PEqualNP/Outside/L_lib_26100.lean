import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26100 :
    ∀ (n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → ℤ) (x y : Fin (n + 1)),
  let term : (Fin (n + 1) → Fin (n + 1) → ℤ) → Equiv.Perm (Fin (n + 1)) → ℤ := fun N s =>
    ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin (n + 1), N i (s i)
  let cut : Finset (Fin (n + 1)) → Fin (n + 1) → Fin (n + 1) → ℤ := fun S i j =>
    if j = x then (if i ∈ S then M i x else 0) else (if j = y then (if i ∈ S then 0 else M i x) else M i j)
  let pair : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ := fun a b i j =>
    if j = x then (if i = a then M i x else 0) else (if j = y then (if i = b then M i x else 0) else M i j)
  let pos : Fin (n + 1) → Fin (n + 1) → Prop := fun a b => ∃ s : Equiv.Perm (Fin (n + 1)), 0 < term (pair a b) s
  let neg : Fin (n + 1) → Fin (n + 1) → Prop := fun a b => ∃ s : Equiv.Perm (Fin (n + 1)), term (pair a b) s < 0
  x ≠ y →
  ((∃ S : Finset (Fin (n + 1)), (∃ s : Equiv.Perm (Fin (n + 1)), 0 < term (cut S) s) ∧
      (∀ s : Equiv.Perm (Fin (n + 1)), 0 ≤ term (cut S) s)) ↔
   (∃ a b : Fin (n + 1), pos a b ∧ ¬ Relation.ReflTransGen neg a b)) := by
  intro n M x y term cut pair pos neg hxy
  classical
  have zero_term (N : Fin (n+1) → Fin (n+1) → ℤ) (s : Equiv.Perm (Fin (n+1)))
      (i : Fin (n+1)) (h : N i (s i) = 0) : term N s = 0 := by
    change _ * (∏ i, N i (s i)) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h,mul_zero]
  have pair_support (a b : Fin (n+1)) (s : Equiv.Perm (Fin (n+1)))
      (h : term (pair a b) s ≠ 0) : s.symm x = a ∧ s.symm y = b := by
    constructor
    · by_contra ne
      apply h
      exact zero_term _ _ (s.symm x) (by simp [pair,ne])
    · by_contra ne
      apply h
      exact zero_term _ _ (s.symm y) (by simp [pair,ne,hxy.symm])
  have cut_support (S : Finset (Fin (n+1))) (s : Equiv.Perm (Fin (n+1)))
      (h : term (cut S) s ≠ 0) : s.symm x ∈ S ∧ s.symm y ∉ S := by
    constructor
    · by_contra ne
      apply h
      exact zero_term _ _ (s.symm x) (by simp [cut,ne])
    · intro hy
      apply h
      exact zero_term _ _ (s.symm y) (by simp [cut,hy,hxy.symm])
  have cut_eq (S : Finset (Fin (n+1))) (s : Equiv.Perm (Fin (n+1)))
      (hx : s.symm x ∈ S) (hy : s.symm y ∉ S) :
      term (cut S) s = term (pair (s.symm x) (s.symm y)) s := by
    change _ * (∏ i, cut S i (s i)) = _ * (∏ i, pair (s.symm x) (s.symm y) i (s i))
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases a : s i = x
    · have hai : i = s.symm x := s.injective (by simpa using a)
      rw [hai]
      simp [cut,pair,hx]
    · by_cases b : s i = y
      · have hbi : i = s.symm y := s.injective (by simpa using b)
        rw [hbi]
        simp [cut,pair,hy,hxy.symm]
      · simp [cut,pair,a,b]
  constructor
  · rintro ⟨S,⟨s,hs⟩,nonneg⟩
    obtain ⟨hx,hy⟩ := cut_support S s (ne_of_gt hs)
    refine ⟨s.symm x,s.symm y,⟨s,by rwa [← cut_eq S s hx hy]⟩,?_⟩
    have closed (a b : Fin (n+1)) (ha : a ∈ S) (he : neg a b) : b ∈ S := by
      by_contra hb
      obtain ⟨t,ht⟩ := he
      obtain ⟨e₁,e₂⟩ := pair_support a b t (ne_of_lt ht)
      have e := cut_eq S t (by rwa [e₁]) (by rwa [e₂])
      rw [e₁,e₂] at e
      linarith [nonneg t]
    have paths (b : Fin (n+1)) (h : Relation.ReflTransGen neg (s.symm x) b) : b ∈ S := by
      induction h with
      | refl => exact hx
      | tail _ hstep ih => exact closed _ _ ih hstep
    exact fun h => hy (paths _ h)
  · rintro ⟨a,b,⟨s,hs⟩,hn⟩
    let S := Finset.univ.filter fun t => Relation.ReflTransGen neg a t
    have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
    have hb : b ∉ S := fun h => hn (Finset.mem_filter.mp h).2
    refine ⟨S,⟨s,?_⟩,?_⟩
    · obtain ⟨e₁,e₂⟩ := pair_support a b s (ne_of_gt hs)
      rw [cut_eq S s (by rwa [e₁]) (by rwa [e₂]),e₁,e₂]
      exact hs
    · intro t
      by_contra! h
      obtain ⟨htx,hty⟩ := cut_support S t (ne_of_lt h)
      rw [cut_eq S t htx hty] at h
      exact hty (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp htx).2 ⟨t,h⟩⟩)
