import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25281 : ∀ n k : ℕ,
  (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) =>
      (∀ u v : Fin (n + 1), u.val < n → v.val = (u.val + 1) % n → c u ≠ c v) ∧
      ∀ u : Fin (n + 1), u.val < n → c u ≠ c (Fin.last n)).card =
  (k + 1) * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card := by
  classical
  intro n k
  let W := Finset.univ.filter fun c : Fin (n+1) → Fin (k+1) =>
    (∀ u v : Fin (n+1), u.val < n → v.val = (u.val+1)%n → c u ≠ c v) ∧
    ∀ u : Fin (n+1), u.val < n → c u ≠ c (Fin.last n)
  let R := Finset.univ.filter fun c : Fin n → Fin k =>
    ∀ u v : Fin n, v.val = (u.val+1)%n → c u ≠ c v
  let encode (c : ↥W) : Fin (k+1) × ↥R := by
    let h := c.val (Fin.last n)
    have hw := (Finset.mem_filter.mp c.property).2
    let a (i : Fin n) : {v : Fin (k+1) // v ≠ h} := ⟨c.val i.castSucc,hw.2 _ i.isLt⟩
    let rim (i : Fin n) := (finSuccAboveEquiv h).symm (a i)
    refine ⟨h,rim,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro i j hj e
    have eq := (finSuccAboveEquiv h).symm.injective e
    exact hw.1 i.castSucc j.castSucc i.isLt hj (congrArg Subtype.val eq)
  let decode (p : Fin (k+1) × ↥R) : ↥W := by
    let a (i : Fin n) := ((finSuccAboveEquiv p.1) (p.2.val i)).val
    let c : Fin (n+1) → Fin (k+1) := Fin.lastCases p.1 a
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · intro u v hu hv eq
      have hvn : v.val < n := hv ▸ Nat.mod_lt _ (by omega)
      let i : Fin n := ⟨u.val,hu⟩
      let j : Fin n := ⟨v.val,hvn⟩
      have eu : u = i.castSucc := Fin.ext rfl
      have ev : v = j.castSucc := Fin.ext rfl
      rw [eu,ev] at eq
      simp only [c,Fin.lastCases_castSucc] at eq
      exact (Finset.mem_filter.mp p.2.property).2 i j hv ((finSuccAboveEquiv p.1).injective (Subtype.ext eq))
    · intro u hu eq
      let i : Fin n := ⟨u.val,hu⟩
      have eu : u = i.castSucc := Fin.ext rfl
      rw [eu] at eq
      simpa [c,a] using ((finSuccAboveEquiv p.1) (p.2.val i)).property (by simpa [c,a] using eq)
  have recover (p q : Fin (k+1)) (eq : p=q) (j : Fin k)
      (ne : ((finSuccAboveEquiv q) j).val ≠ p) :
      (finSuccAboveEquiv p).symm ⟨((finSuccAboveEquiv q) j).val,ne⟩ = j := by
    subst p
    exact (finSuccAboveEquiv q).symm_apply_apply j
  let equiv : ↥W ≃ Fin (k+1) × ↥R :=
    { toFun := encode
      invFun := decode
      left_inv := by
        intro c
        apply Subtype.ext
        funext u
        refine Fin.lastCases ?_ (fun i => ?_) u
        · simp [encode,decode]
        · simp [encode,decode]
      right_inv := by
        rintro ⟨h,c⟩
        apply Prod.ext
        · simp [encode,decode]
        · apply Subtype.ext
          funext i
          simp [encode,decode]
          apply recover
          simp }
  change W.card = (k+1)*R.card
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr equiv
