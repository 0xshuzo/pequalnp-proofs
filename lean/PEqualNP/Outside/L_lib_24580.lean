import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24580 : (∀ (m : ℕ) (c : Fin 3 × Fin 3 × Fin m → Fin 3),
  (∀ x y : Fin 3 × Fin 3 × Fin m, x.1 ≠ y.1 → x.2.1 ≠ y.2.1 → c x ≠ c y) →
  ∃ σ : Equiv.Perm (Fin 3), c = (fun x => σ x.1) ∨ c = (fun x => σ x.2.1)) := by
  intro m c proper
  cases m with
  | zero =>
    refine ⟨Equiv.refl _, Or.inl ?_⟩
    funext x
    exact Fin.elim0 x.2.2
  | succ m =>
    let t₀ : Fin (m+1) := 0
    let f : Fin 3 → Fin 3 := fun i => c (i,i,t₀)
    have inj : Function.Injective f := by
      intro i j h
      by_contra ne
      exact proper (i,i,t₀) (j,j,t₀) ne ne h
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    let d (i j : Fin 3) (t : Fin (m+1)) := σ.symm (c (i,j,t))
    have diag (i : Fin 3) : d i i t₀ = i := σ.symm_apply_apply i
    have adj (i j p q : Fin 3) (t s : Fin (m+1)) (hi : i ≠ p) (hj : j ≠ q) :
        d i j t ≠ d p q s := σ.symm.injective.ne (proper (i,j,t) (p,q,s) hi hj)
    have missing (i j k : Fin 3) (hi : i ≠ k) (hj : j ≠ k) : d i j t₀ ≠ k := by
      simpa only [diag] using adj i j k k t₀ t₀ hi hj
    have classify : ∀ a b e : Fin 3, a ≠ b → b ≠ e → a ≠ e → a ≠ 2 → b ≠ 0 → e ≠ 1 →
        (a = 0 ∧ b = 1 ∧ e = 2) ∨ (a = 1 ∧ b = 2 ∧ e = 0) := by decide
    have orientation := classify (d 0 1 t₀) (d 1 2 t₀) (d 2 0 t₀)
      (adj 0 1 1 2 t₀ t₀ (by decide) (by decide))
      (adj 1 2 2 0 t₀ t₀ (by decide) (by decide))
      (adj 0 1 2 0 t₀ t₀ (by decide) (by decide))
      (missing 0 1 2 (by decide) (by decide)) (missing 1 2 0 (by decide) (by decide))
      (missing 2 0 1 (by decide) (by decide))
    refine ⟨σ,?_⟩
    rcases orientation with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
    · left
      have cyc (p : Fin 3) : d p (p+1) t₀ = p := by
        fin_cases p <;> first | exact h₀ | exact h₁ | exact h₂
      funext ⟨i,j,t⟩
      apply σ.symm.injective
      rw [σ.symm_apply_apply]
      change d i j t = i
      by_contra h
      let k := d i j t
      have hik : i ≠ k := Ne.symm h
      by_cases hkj : j = k
      · have hn : ∀ p : Fin 3, p ≠ p+1 := by decide
        exact adj i j k (k+1) t t₀ hik (hkj ▸ hn k) (cyc k).symm
      · exact adj i j k k t t₀ hik hkj (diag k).symm
    · right
      have cyc (p : Fin 3) : d p (p+1) t₀ = p+1 := by
        fin_cases p <;> first | exact h₀ | exact h₁ | exact h₂
      funext ⟨i,j,t⟩
      apply σ.symm.injective
      rw [σ.symm_apply_apply]
      change d i j t = j
      by_contra h
      let k := d i j t
      have hjk : j ≠ k := Ne.symm h
      by_cases hik : i = k
      · have prev : ∀ a : Fin 3, ∃ p : Fin 3, a ≠ p ∧ p+1 = a := by decide
        obtain ⟨p,hp,he⟩ := prev k
        have hc : d p k t₀ = k := by simpa only [he] using cyc p
        exact adj i j p k t t₀ (hik ▸ hp) hjk hc.symm
      · exact adj i j k k t t₀ hik hjk (diag k).symm
