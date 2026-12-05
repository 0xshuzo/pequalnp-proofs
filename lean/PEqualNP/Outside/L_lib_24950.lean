import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24950_aux

private def shift3 (k : Fin 3) (b : Bool) : Fin 3 :=
  if b then ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  else ⟨(k.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

private lemma shift3_ne_self (k : Fin 3) (b : Bool) : shift3 k b ≠ k := by
  fin_cases k <;> cases b <;> decide

private lemma shift3_inj (k : Fin 3) {b1 b2 : Bool} (h : shift3 k b1 = shift3 k b2) : b1 = b2 := by
  fin_cases k <;> cases b1 <;> cases b2 <;> simp_all [shift3]

private lemma shift3_eq_dec (k x : Fin 3) (h : x ≠ k) :
    shift3 k (decide (x.val = (k.val + 1) % 3)) = x := by
  fin_cases k <;> fin_cases x <;> simp_all [shift3]

private lemma dec_shift3 (k : Fin 3) (b : Bool) :
    decide ((shift3 k b).val = (k.val + 1) % 3) = b := by
  fin_cases k <;> cases b <;> decide

end PEqualNP.Outside.L_lib_24950_aux

theorem PEqualNP.Outside.L_lib_24950 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ v, v ≠ a → adj a v = true) →
  2 * (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card =
  3 * (Finset.univ.filter fun b : Fin n → Bool => ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v).card := by
  intro n adj a hsym hirr hapex
  let S3 := Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v
  let S2 := Finset.univ.filter fun b : Fin n → Bool => ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v
  have hbij : (S3 ×ˢ (Finset.univ : Finset Bool)).card = ((Finset.univ : Finset (Fin 3)) ×ˢ S2).card := by
    refine Finset.card_bij
      (fun (p : (Fin n → Fin 3) × Bool) _ =>
        (p.1 a, fun u => if u = a then p.2 else decide ((p.1 u).val = ((p.1 a).val + 1) % 3)))
      ?_ ?_ ?_
    · rintro ⟨c, bit⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true, S3, S2] at hp ⊢
      intro u v hua hva huv
      simp only [hua, hva, ↓reduceIte]
      intro heq
      have hcu : c u ≠ c a := (hp a u (hapex u hua)).symm
      have hcv : c v ≠ c a := (hp a v (hapex v hva)).symm
      have h1 := PEqualNP.Outside.L_lib_24950_aux.shift3_eq_dec (c a) (c u) hcu
      have h2 := PEqualNP.Outside.L_lib_24950_aux.shift3_eq_dec (c a) (c v) hcv
      rw [heq, h2] at h1
      exact hp u v huv h1.symm
    · rintro ⟨c1, b1⟩ hp1 ⟨c2, b2⟩ hp2 heq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true, S3] at hp1 hp2
      have hca : c1 a = c2 a := congrArg Prod.fst heq
      have hfun := congrArg Prod.snd heq
      have hb : b1 = b2 := by
        have := congrFun hfun a
        simpa using this
      apply Prod.ext
      · funext u
        by_cases hua : u = a
        · subst hua; exact hca
        · have hu := congrFun hfun u
          simp only [hua, ↓reduceIte, hca] at hu
          have h1 := PEqualNP.Outside.L_lib_24950_aux.shift3_eq_dec (c1 a) (c1 u) (hp1 a u (hapex u hua)).symm
          have h2 := PEqualNP.Outside.L_lib_24950_aux.shift3_eq_dec (c2 a) (c2 u) (hp2 a u (hapex u hua)).symm
          rw [hca, hu, h2] at h1
          exact h1.symm
      · exact hb
    · rintro ⟨k, b⟩ hq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, S2] at hq
      let c : Fin n → Fin 3 := fun u => if u = a then k else PEqualNP.Outside.L_lib_24950_aux.shift3 k (b u)
      refine ⟨(c, b a), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true, S3]
        intro u v huv
        by_cases hua : u = a
        · subst hua
          have hva : v ≠ u := by intro h; subst h; simp [hirr] at huv
          simp only [c, ↓reduceIte, hva]
          exact (PEqualNP.Outside.L_lib_24950_aux.shift3_ne_self k (b v)).symm
        · by_cases hva : v = a
          · subst hva
            simp only [c, ↓reduceIte, hua]
            exact PEqualNP.Outside.L_lib_24950_aux.shift3_ne_self k (b u)
          · simp only [c, hua, hva, ↓reduceIte]
            intro heq
            exact hq u v hua hva huv (PEqualNP.Outside.L_lib_24950_aux.shift3_inj k heq)
      · apply Prod.ext
        · simp [c]
        · funext u
          by_cases hua : u = a
          · subst hua; simp [c]
          · simp [c, hua, PEqualNP.Outside.L_lib_24950_aux.dec_shift3]
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fin] at hbij
  simpa only [S3, S2, Nat.mul_comm] using hbij
