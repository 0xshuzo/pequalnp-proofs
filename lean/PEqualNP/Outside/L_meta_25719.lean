import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25719

open Finset

theorem arith (n m k r H : ℕ) (hn : n = m + k + r) (hk : 1 ≤ k) (hH : H = (n+1)^2/4) :
    (m+k)*(k+r) ≤ k*H := by
  have h4 : (n+1)^2 ≤ 4*H + 1 := by
    have hmod : (n+1)^2 % 4 ≤ 1 := by
      rw [Nat.pow_mod]
      have : (n+1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize (n+1) % 4 = x at this ⊢
      interval_cases x <;> norm_num
    have := Nat.div_add_mod ((n+1)^2) 4
    rw [hH]; omega
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [hH, one_mul, Nat.le_div_iff_mul_le (by norm_num)]
    subst hn
    nlinarith [sq_nonneg ((m:ℤ) - r)]
  · subst hn
    have hk' : k ≤ m + k + r := by omega

    have e1 : 4*((m+k)*(k+r)) ≤ (m+2*k+r)^2 := by nlinarith [sq_nonneg ((m:ℤ) - r)]
    have e2 : (m+2*k+r)^2 + k ≤ k*(m+k+r+1)^2 := by

      set N := m+k+r with hN
      have : m + 2*k + r = N + k := by omega
      rw [this]
      have hkN : k ≤ N := by omega
      nlinarith [Nat.mul_le_mul hkN hkN, Nat.mul_le_mul (le_refl (k-2)) hkN, Nat.mul_le_mul hk2 (Nat.mul_le_mul hkN hkN)]
    nlinarith

theorem card_type (n b : ℕ) (hn : 0 < n) (t : Fin n) :
    (univ.filter (fun l : Fin (n*b) => l.val % n = t.val)).card = b := by
  have hb : ∀ k : Fin b, k.val*n + t.val < n*b := by
    intro k
    have hk1 : k.val + 1 ≤ b := k.isLt
    have ht1 : t.val < n := t.isLt
    have h2 : (k.val+1)*n ≤ b*n := Nat.mul_le_mul_right _ hk1
    nlinarith
  have hj : ∀ l : Fin (n*b), l.val / n < b := by
    intro l; rw [Nat.div_lt_iff_lt_mul hn]; exact Nat.lt_of_lt_of_le l.isLt (le_of_eq (Nat.mul_comm n b))
  refine Eq.trans ?_ (Finset.card_fin b)
  symm
  refine Finset.card_nbij' (s := (univ : Finset (Fin b)))
    (fun (k : Fin b) => (⟨k.val*n + t.val, hb k⟩ : Fin (n*b)))
    (fun l => (⟨l.val / n, hj l⟩ : Fin b)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  · intro l _; exact mem_coe.2 (mem_univ _)
  · intro k _
    ext; simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  · intro l hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl
    ext; simp only; rw [← hl, Nat.div_add_mod']

theorem hall (n b L H : ℕ) (hn : 0 < n) (hH : H = (n+1)^2/4) (hL1 : 1 ≤ L)
    (hLb : (L-1)*H + 1 ≤ b)
    (w : Fin n → Fin n → ℕ) (hrow : ∀ t, ∑ u, w t u = b) (hcol : ∀ u, ∑ t, w t u = b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t, L ≤ w t (σ t) := by
  classical
  let N : Fin n → Finset (Fin n) := fun t => univ.filter (fun u => L ≤ w t u)
  have hHall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion N).card := by
    intro S
    by_contra hlt
    push Not at hlt
    set M := S.biUnion N with hM
    set x := S.card
    set m := M.card
    have hx : x ≤ n := by simpa using (card_le_univ S)
    have hsplit : x*b = ∑ t ∈ S, ∑ u ∈ M, w t u + ∑ t ∈ S, ∑ u ∈ Mᶜ, w t u := by
      rw [← sum_add_distrib]
      have : ∀ t ∈ S, ∑ u ∈ M, w t u + ∑ u ∈ Mᶜ, w t u = b := by
        intro t _; rw [sum_add_sum_compl]; exact hrow t
      rw [sum_congr rfl this, sum_const, smul_eq_mul]
    have hA : ∑ t ∈ S, ∑ u ∈ M, w t u ≤ m*b := by
      calc ∑ t ∈ S, ∑ u ∈ M, w t u ≤ ∑ t, ∑ u ∈ M, w t u :=
            sum_le_sum_of_subset (subset_univ _)
        _ = ∑ u ∈ M, ∑ t, w t u := sum_comm
        _ = m*b := by rw [sum_congr rfl (fun u _ => hcol u), sum_const, smul_eq_mul]
    have hB : ∑ t ∈ S, ∑ u ∈ Mᶜ, w t u ≤ x*((n-m)*(L-1)) := by
      have : ∀ t ∈ S, ∑ u ∈ Mᶜ, w t u ≤ (n-m)*(L-1) := by
        intro t ht
        have hc : (Mᶜ).card = n - m := by rw [card_compl, Fintype.card_fin]
        rw [← hc, ← smul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro u hu
        rw [mem_compl] at hu
        have : u ∉ N t := fun h => hu (mem_biUnion.2 ⟨t, ht, h⟩)
        simp only [N, mem_filter, mem_univ, true_and, not_le] at this
        omega
      calc ∑ t ∈ S, ∑ u ∈ Mᶜ, w t u ≤ ∑ t ∈ S, (n-m)*(L-1) := sum_le_sum this
        _ = _ := by rw [sum_const, smul_eq_mul]
    have har := arith n m (x-m) (n-x) H (by omega) (by omega) hH
    have e1 : m + (x-m) = x := by omega
    have e2 : (x-m) + (n-x) = n - m := by omega
    rw [e1, e2] at har
    have h3 : x*((n-m)*(L-1)) ≤ (x-m)*H*(L-1) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ har
    have h4 : (x-m)*H*(L-1) + (x-m) ≤ (x-m)*b := by
      have := Nat.mul_le_mul_left (x-m) hLb
      nlinarith
    have h5 : x*b = m*b + (x-m)*b := by
      rw [← Nat.add_mul, e1]
    omega
  obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hHall
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, fun t => ?_⟩
  have := hfN t
  simp only [N, mem_filter, mem_univ, true_and] at this
  simpa using this

theorem key (n L : ℕ) [NeZero L] (t u : Fin n) (htu : t ≠ u) (f : Fin L → Fin L → ℕ) :
    (∑ α : Fin n → Fin L, f (α t) (α u)) * L^2 =
      Fintype.card (Fin n → Fin L) * ∑ a, ∑ c, f a c := by
  classical
  have h1 : ∀ a c : Fin L, ∑ α : Fin n → Fin L, f (α t) (α u) =
      ∑ α : Fin n → Fin L, f (α t + a) (α u + c) := by
    intro a c
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single t a + Pi.single u c : Fin n → Fin L)) (fun α : Fin n → Fin L => f (α t) (α u))]
    apply sum_congr rfl; intro α _
    simp [Pi.single_apply, htu, htu.symm]
  have h2 : ∀ α : Fin n → Fin L, ∑ a, ∑ c, f (α t + a) (α u + c) = ∑ a, ∑ c, f a c := by
    intro α
    rw [← Equiv.sum_comp (Equiv.addLeft (α t)) (fun a => ∑ c, f a c)]
    apply sum_congr rfl; intro a _
    exact Equiv.sum_comp (Equiv.addLeft (α u)) (fun c => f (α t + a) c)
  calc (∑ α : Fin n → Fin L, f (α t) (α u)) * L^2
        = ∑ a : Fin L, ∑ c : Fin L, ∑ α : Fin n → Fin L, f (α t) (α u) := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    _ = ∑ a : Fin L, ∑ c : Fin L, ∑ α : Fin n → Fin L, f (α t + a) (α u + c) := by
          apply sum_congr rfl; intro a _; apply sum_congr rfl; intro c _; exact h1 a c
    _ = ∑ a : Fin L, ∑ α : Fin n → Fin L, ∑ c : Fin L, f (α t + a) (α u + c) := by
          apply sum_congr rfl; intro a _; exact sum_comm
    _ = ∑ α : Fin n → Fin L, ∑ a, ∑ c, f (α t + a) (α u + c) := sum_comm
    _ = ∑ α : Fin n → Fin L, ∑ a, ∑ c, f a c := sum_congr rfl (fun α _ => h2 α)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

theorem avg (n L : ℕ) [NeZero L] (g : Fin n → Fin n → Fin L → Fin L → ℕ)
    (hg : ∀ t a c, g t t a c = 0) (E : ℕ)
    (hsum : ∑ t, ∑ u, ∑ a, ∑ c, g t u a c ≤ E) :
    ∃ α : Fin n → Fin L, (∑ t, ∑ u, g t u (α t) (α u)) * L^2 ≤ E := by
  classical
  have htot : ∑ α : Fin n → Fin L, (∑ t, ∑ u, g t u (α t) (α u)) * L^2
      = Fintype.card (Fin n → Fin L) * ∑ t, ∑ u, ∑ a, ∑ c, g t u a c := by
    rw [← sum_mul, sum_comm, sum_mul, mul_sum]
    apply sum_congr rfl; intro t _
    rw [sum_comm, sum_mul, mul_sum]
    apply sum_congr rfl; intro u _
    by_cases htu : t = u
    · subst htu; simp [hg]
    · exact key n L t u htu (g t u)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ α : Fin n → Fin L, E < ∑ α : Fin n → Fin L, (∑ t, ∑ u, g t u (α t) (α u)) * L^2 :=
    sum_lt_sum_of_nonempty ⟨fun _ => 0, mem_univ _⟩ (fun α _ => hcon α)
  rw [htot, sum_const, card_univ, smul_eq_mul] at hlt
  have := Nat.mul_le_mul_left (Fintype.card (Fin n → Fin L)) hsum
  omega

end PEqualNP.Outside.L_meta_25719

open Finset in
theorem PEqualNP.Outside.L_meta_25719 : ∀ (n b q : ℕ) (hn : 0 < n), 0 < b →
  let fits := fun (s : ℕ) (G : Fin s → Fin s → Bool) (budget : ℕ) =>
    ∃ (π : Equiv.Perm (Fin s)) (rf cf : Fin s → Bool) (R C : Fin q → Finset (Fin s))
      (out : Finset (Fin s) → (Fin q → Bool) → Bool),
      ((Finset.univ : Finset (Fin s × Fin s)).filter (fun z =>
        out {z.1,z.2} (fun j => decide (z.1 ∈ R j ∨ π z.2 ∈ C j)) ≠
          Bool.xor (G z.1 (π z.2)) (Bool.xor (rf z.1) (cf (π z.2))))).card ≤ budget
  let typ := fun label : Fin (n*b) => (⟨label.val % n, Nat.mod_lt _ hn⟩ : Fin n)
  let H := (n+1)^2/4
  let L := (b+H-1)/H
  ∀ (G : Fin n → Fin n → Bool) (E : ℕ),
    fits (n*b) (fun i j => G (typ i) (typ j)) E → fits n G (E/L^2) := by
  intro n b q hn hb fits typ H L G E hbig
  classical
  obtain ⟨π, rf, cf, R, C, out, hE⟩ := hbig
  have hH1 : 1 ≤ H := by
    show 1 ≤ (n+1)^2/4
    rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have hL1 : 1 ≤ L := by
    show 1 ≤ (b+H-1)/H
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hLb : (L-1)*H + 1 ≤ b := by
    have h1 : L*H ≤ b+H-1 := Nat.div_mul_le_self _ _
    have h2 : (L-1)*H + H = L*H := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  haveI : NeZero L := ⟨by omega⟩
  have htyp : ∀ (l : Fin (n*b)) (t : Fin n), typ l = t ↔ l.val % n = t.val := by
    intro l t; simp only [typ, Fin.ext_iff]
  let w : Fin n → Fin n → ℕ := fun t u =>
    (univ.filter (fun l : Fin (n*b) => typ l = t ∧ typ (π l) = u)).card
  have hcnt : ∀ t : Fin n, (univ.filter (fun l : Fin (n*b) => typ l = t)).card = b := by
    intro t
    refine Eq.trans ?_ (PEqualNP.Outside.L_meta_25719.card_type n b hn t)
    congr 1
  have hrow : ∀ t, ∑ u, w t u = b := by
    intro t
    refine Eq.trans ?_ (hcnt t)
    rw [card_eq_sum_card_fiberwise (s := univ.filter (fun l : Fin (n*b) => typ l = t))
      (f := fun l => typ (π l)) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    apply sum_congr rfl; intro u _
    simp only [w, filter_filter]
  have hcol : ∀ u, ∑ t, w t u = b := by
    intro u
    have h1 : ∑ t, w t u = (univ.filter (fun l : Fin (n*b) => typ (π l) = u)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun l => typ l) (t := univ)
        (fun _ _ => mem_coe.2 (mem_univ _))]
      apply sum_congr rfl; intro t _
      simp only [w, filter_filter]
      congr 1; ext l; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [h1]; refine Eq.trans ?_ (hcnt u); rw [card_filter, card_filter]
    exact Equiv.sum_comp π (fun l => if typ l = u then 1 else 0)
  obtain ⟨σ, hσ⟩ := PEqualNP.Outside.L_meta_25719.hall n b L H hn rfl hL1 hLb w hrow hcol
  have hP : ∀ t, ∃ e : Fin L → Fin (n*b), Function.Injective e ∧
      ∀ a, typ (e a) = t ∧ typ (π (e a)) = σ t := by
    intro t
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (hσ t)
    refine ⟨fun a => Q.orderEmbOfFin hQc a, (Q.orderEmbOfFin hQc).injective, fun a => ?_⟩
    have := hQ (Q.orderEmbOfFin_mem hQc a)
    simpa only [mem_filter, mem_univ, true_and] using this
  choose e he_inj he using hP
  set Err := ((Finset.univ : Finset (Fin (n*b) × Fin (n*b))).filter (fun z =>
        out {z.1,z.2} (fun j => decide (z.1 ∈ R j ∨ π z.2 ∈ C j)) ≠
          Bool.xor (G (typ z.1) (typ (π z.2))) (Bool.xor (rf z.1) (cf (π z.2))))) with hErr
  let g : Fin n → Fin n → Fin L → Fin L → ℕ := fun t u a c =>
    if t ≠ u ∧ (e t a, e u c) ∈ Err then 1 else 0
  have hsum : ∑ t, ∑ u, ∑ a, ∑ c, g t u a c ≤ E := by
    have h1 : ∑ t, ∑ u, ∑ a, ∑ c, g t u a c =
        (univ.filter (fun p : (Fin n × Fin n) × (Fin L × Fin L) =>
          p.1.1 ≠ p.1.2 ∧ (e p.1.1 p.2.1, e p.1.2 p.2.2) ∈ Err)).card := by
      rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply sum_congr rfl; intro t _; apply sum_congr rfl; intro u _
      rw [Fintype.sum_prod_type]
    rw [h1]
    refine le_trans ?_ hE
    apply card_le_card_of_injOn (fun p => (e p.1.1 p.2.1, e p.1.2 p.2.2))
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
      exact mem_coe.2 hp.2
    · intro p _ p' _ hpp
      simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      have ht : p.1.1 = p'.1.1 := by rw [← (he p.1.1 p.2.1).1, ← (he p'.1.1 p'.2.1).1, h1]
      have hu : p.1.2 = p'.1.2 := by rw [← (he p.1.2 p.2.2).1, ← (he p'.1.2 p'.2.2).1, h2]
      obtain ⟨⟨t, u⟩, ⟨a, c⟩⟩ := p
      obtain ⟨⟨t', u'⟩, ⟨a', c'⟩⟩ := p'
      simp only at ht hu h1 h2
      subst ht; subst hu
      rw [he_inj t h1, he_inj u h2]
  obtain ⟨α, hα⟩ := PEqualNP.Outside.L_meta_25719.avg n L g (fun t a c => by simp [g]) E hsum
  let ℓ : Fin n → Fin (n*b) := fun t => e t (α t)
  have hℓ : ∀ t, typ (ℓ t) = t := fun t => (he t (α t)).1
  have hπℓ : ∀ t, typ (π (ℓ t)) = σ t := fun t => (he t (α t)).2
  let D : Fin n → Bool := fun t => Bool.xor (G t (σ t)) (Bool.xor (rf (ℓ t)) (cf (π (ℓ t))))
  refine ⟨σ, fun t => rf (ℓ t), fun u => cf (π (ℓ (σ.symm u))),
    fun j => univ.filter (fun t => ℓ t ∈ R j),
    fun j => univ.filter (fun u => π (ℓ (σ.symm u)) ∈ C j),
    fun S f => if S.card = 1 then decide (∃ t ∈ S, D t = true) else out (S.image ℓ) f, ?_⟩
  rw [Nat.le_div_iff_mul_le (by positivity)]
  refine le_trans (Nat.mul_le_mul_right _ ?_) hα
  have hcost : ∑ t, ∑ u, g t u (α t) (α u) =
      (univ.filter (fun z : Fin n × Fin n => z.1 ≠ z.2 ∧ (ℓ z.1, ℓ z.2) ∈ Err)).card := by
    rw [card_filter, Fintype.sum_prod_type]
  rw [hcost]
  apply card_le_card
  intro z hz
  obtain ⟨i, j⟩ := z
  simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hz ⊢
  by_cases hij : i = j
  · subst hij
    exfalso; apply hz
    rw [Finset.insert_eq_of_mem (mem_singleton_self i), card_singleton, if_pos rfl]
    simp only [mem_singleton, exists_eq_left, Bool.decide_eq_true]
    rfl
  · refine ⟨hij, ?_⟩
    rw [hErr, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hc : ({i, j} : Finset (Fin n)).card ≠ 1 := by
      rw [card_pair hij]; norm_num
    rw [if_neg hc, image_insert, image_singleton] at hz
    rw [hℓ i, hπℓ j]
    exact hz
