import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1784

private def ker (x : Fin 3) : ℤ := if x = 0 then 1 else if x = 1 then -1 else 0

private lemma transform {α : Type} [Fintype α] {n : Nat}
    (g : Fin n → α → Fin 3) (v : Fin n → ℤ)
    (hv : ∀ i x, ∑ a, ker (x + g i a) = v i * ker x) (x : Fin 3) :
    ∑ s : Fin n → α, ker (x + ∑ i, g i (s i)) = (∏ i, v i) * ker x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp,
      Fintype.sum_prod_type, Fin.prod_univ_succ]
    change (∑ a, ∑ s : Fin n → α, ker (x + ∑ i, g i (Fin.cons a s i))) = _
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    simp_rw [ih (fun i => g i.succ) (fun i => v i.succ) (fun i => hv i.succ)]
    rw [← Finset.mul_sum, hv]
    ring

private def dot {k : Nat} (h y : Fin k → Fin 3) := ∑ i, h i * y i

private lemma orth {k : Nat} (y : Fin k → Fin 3) :
    ∑ h, ker (dot h y) = if y = 0 then (3 : ℤ)^k else 0 := by
  classical
  have localId : ∀ a x : Fin 3, ∑ u : Fin 3, ker (x + u*a) =
      (if a = 0 then 3 else 0) * ker x := by decide +kernel
  have H := transform (fun i u => u * y i)
    (fun i => if y i = 0 then 3 else 0) (fun i => localId (y i)) 0
  by_cases hy : y = 0
  · subst y; simp [dot, ker]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
    have hz : (∏ i, (if y i = 0 then (3 : ℤ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simpa [dot, hy, hz] using H

private def rep {k m : Nat} (A : Fin k → Fin m → Fin 3) (s : Fin m → Bool)
    (i : Fin k) := ∑ j, if s j then A i j else -A i j

private def coeff {k m : Nat} (A : Fin k → Fin m → Fin 3) (h : Fin k → Fin 3)
    (j : Fin m) := ∑ i, h i * A i j

private lemma signed {k m : Nat} (A : Fin k → Fin m → Fin 3) (h : Fin k → Fin 3)
    (x : Fin 3) :
    ∑ s, ker (x + dot h (rep A s)) =
      (2 : ℤ) ^ (Finset.univ.filter (fun j => coeff A h j = 0)).card *
      (-1 : ℤ) ^ (Finset.univ.filter (fun j => coeff A h j ≠ 0)).card * ker x := by
  have localId : ∀ a x : Fin 3, ∑ u : Bool, ker (x + (if u then a else -a)) =
      (if a = 0 then 2 else -1) * ker x := by decide +kernel
  have hd (s : Fin m → Bool) : dot h (rep A s) =
      ∑ j, if s j then coeff A h j else -coeff A h j := by
    unfold dot rep coeff
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases s j <;> simp [Finset.sum_neg_distrib]
  simp_rw [hd]
  rw [transform (fun j (u : Bool) => if u then coeff A h j else -coeff A h j)
    (fun j => if coeff A h j = 0 then 2 else -1) (fun j => localId (coeff A h j))]
  rw [Finset.prod_ite]
  simp

private def fiber {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (z : β) :=
  (Finset.univ.filter (fun a => f a = z)).card

private lemma groupSum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (w : β → ℤ) :
    ∑ a, w (f a) = ∑ z, (fiber f z : ℤ) * w z := by
  classical
  symm
  calc
    _ = ∑ z, ∑ a ∈ Finset.univ.filter (fun a => f a = z), w (f a) := by
      apply Finset.sum_congr rfl
      intro z _
      trans ∑ _a ∈ Finset.univ.filter (fun a => f a = z), w z
      · simp [fiber]
      · apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma fiberDvd {k m t : Nat} (A : Fin k → Fin m → Fin 3)
    (H : ∀ h, t ≤ (Finset.univ.filter (fun j => coeff A h j = 0)).card)
    (z : Fin k → Fin 3) : 2^t ∣ fiber (rep A) z := by
  classical
  have key (s : Fin m → Bool) :
      (∑ h, ker (-dot h z + dot h (rep A s))) =
      if rep A s = z then (3 : ℤ)^k else 0 := by
    have hd (h) : -dot h z + dot h (rep A s) = dot h (rep A s - z) := by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      abel
    simp_rw [hd]
    simpa only [sub_eq_zero] using orth (rep A s - z)
  have D : (2 : ℤ)^t ∣ ∑ h : Fin k → Fin 3, ∑ s : Fin m → Bool,
      ker (-dot h z + dot h (rep A s)) := by
    apply Finset.dvd_sum
    intro h _
    rw [signed]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (H h)) _) _
  rw [Finset.sum_comm] at D
  simp_rw [key] at D
  have eqn : (∑ s, if rep A s = z then (3 : ℤ)^k else 0) =
      (3 : ℤ)^k * (fiber (rep A) z : ℤ) := by
    rw [← Finset.sum_filter]
    simp [fiber, mul_comm]
  rw [eqn] at D
  have dn : 2^t ∣ 3^k * fiber (rep A) z := by exact_mod_cast D
  exact (((by decide : Nat.Coprime 2 3).pow_left t).pow_right k).dvd_of_dvd_mul_left dn

private def mask {k m : Nat} (S : Finset (Fin k)) (A : Fin k → Fin m → Fin 3)
    (i : Fin k) (j : Fin m) : Fin 3 := if i ∈ S then A i j else 0

private lemma maskRep {k m : Nat} (S : Finset (Fin k)) (A : Fin k → Fin m → Fin 3)
    (s : Fin m → Bool) (i : Fin k) :
    rep (mask S A) s i = if i ∈ S then rep A s i else 0 := by
  by_cases hi : i ∈ S <;> simp [rep, mask, hi]

private lemma maskCoeff {k m : Nat} (S : Finset (Fin k)) (A : Fin k → Fin m → Fin 3)
    (h : Fin k → Fin 3) : coeff (mask S A) h = coeff A (fun i => if i ∈ S then h i else 0) := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mask, hi]

private lemma bound {k m b t : Nat} (A : Fin k → Fin m → Fin 3)
    (H : ∀ h : Fin k → Fin 3, (Finset.univ.filter (fun i => h i ≠ 0)).card ≤ b →
      t ≤ (Finset.univ.filter (fun j => coeff A h j = 0)).card)
    (L : Fin k → Fin 3 → Bool)
    (hc : (Finset.univ.filter (fun i => ∃ z, L i z = false)).card ≤ b) :
    2^t ∣ (Finset.univ.filter (fun s => ∀ i, L i (rep A s i) = true)).card := by
  classical
  let S := Finset.univ.filter (fun i => ∃ z, L i z = false)
  have HH (h) : t ≤ (Finset.univ.filter (fun j => coeff (mask S A) h j = 0)).card := by
    rw [maskCoeff]
    apply H
    apply le_trans (Finset.card_le_card (t := S) _) hc
    intro i hi
    by_contra hn
    simpa [hn] using (Finset.mem_filter.mp hi).2
  let ok := fun z : Fin k → Fin 3 => ∀ i, L i (z i) = true
  have he (s : Fin m → Bool) : ok (rep (mask S A) s) ↔ ok (rep A s) := by
    apply forall_congr'
    intro i
    rw [maskRep]
    by_cases hi : i ∈ S
    · simp [hi]
    · have hn (c) : L i c = true := Bool.eq_true_of_not_eq_false fun hf =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hf⟩)
      simp [hn]
  have D : (2 : ℤ)^t ∣ ∑ z, (fiber (rep (mask S A)) z : ℤ) * (if ok z then 1 else 0) := by
    apply Finset.dvd_sum
    intro z _
    apply dvd_mul_of_dvd_left
    exact_mod_cast fiberDvd (mask S A) HH z
  rw [← groupSum] at D
  simp_rw [he] at D
  rw [Finset.sum_boole] at D
  exact_mod_cast D

private lemma witness {k m t : Nat} (A : Fin k → Fin m → Fin 3) (h : Fin k → Fin 3)
    (bad : (Finset.univ.filter (fun j => coeff A h j = 0)).card < t) :
    ∃ z : Fin k → Fin 3, ¬2^t ∣ (Finset.univ.filter (fun s =>
      ∀ i, h i = 0 ∨ rep A s i = z i)).card := by
  classical
  by_contra! Hall
  let S := Finset.univ.filter (fun i => h i ≠ 0)
  let B := mask S A
  have Hfiber (z) : 2^t ∣ fiber (rep B) z := by
    by_cases hz : ∀ i, h i = 0 → z i = 0
    · convert Hall z using 1
      unfold fiber
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      apply forall_congr'
      intro i
      by_cases hi : h i = 0 <;> simp [B, maskRep, S, hi, hz]
    · push Not at hz
      obtain ⟨i, hi, hz⟩ := hz
      have hf (s) : rep B s ≠ z := fun e => hz (by
        simpa [B, maskRep, S, hi] using (congrFun e i).symm)
      simp [fiber, hf]
  have D : (2 : ℤ)^t ∣ ∑ z, (fiber (rep B) z : ℤ) * ker (dot h z) := by
    apply Finset.dvd_sum
    intro z _
    apply dvd_mul_of_dvd_left
    exact_mod_cast Hfiber z
  rw [← groupSum] at D
  have eqc : coeff B h = coeff A h := by
    rw [show B = mask S A from rfl, maskCoeff]
    congr 1
    funext i
    by_cases hi : h i = 0 <;> simp [S, hi]
  have E := signed B h 0
  simp only [zero_add, eqc, show ker 0 = 1 from rfl, mul_one] at E
  rw [E] at D
  have N := Int.natAbs_dvd_natAbs.mpr D
  simp [Int.natAbs_mul, Int.natAbs_pow] at N
  exact (Nat.not_le_of_gt bad) ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp N)

private lemma assemble {k m : Nat} (A : Fin k → Fin m → Fin 3) (b t : Nat) :
    ((∀ L : Fin k → Fin 3 → Bool,
      (Finset.univ.filter (fun i => ∃ z, L i z = false)).card ≤ b →
      2^t ∣ (Finset.univ.filter (fun s => ∀ i, L i (rep A s i) = true)).card) ↔
      ∀ h : Fin k → Fin 3, (Finset.univ.filter (fun i => h i ≠ 0)).card ≤ b →
      t ≤ (Finset.univ.filter (fun j => coeff A h j = 0)).card) ∧
      ∀ h : Fin k → Fin 3, (Finset.univ.filter (fun i => h i ≠ 0)).card ≤ b →
      (Finset.univ.filter (fun j => coeff A h j = 0)).card < t →
      ∃ z : Fin k → Fin 3, ¬2^t ∣ (Finset.univ.filter (fun s =>
      ∀ i, h i = 0 ∨ rep A s i = z i)).card := by
  constructor
  · constructor
    · intro H h hh
      by_contra! bad
      obtain ⟨z, hz⟩ := witness A h bad
      let L := fun i c => decide (h i = 0 ∨ c = z i)
      have hc : (Finset.univ.filter (fun i => ∃ c, L i c = false)).card ≤ b := by
        apply le_trans (Finset.card_le_card _) hh
        intro i hi
        obtain ⟨c, hf⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by simp [L, e] at hf⟩
      exact hz (by simpa [L] using H L hc)
    · exact bound A
  · exact fun h _ => witness A h

end PEqualNP.Outside.L_lib_1784

open PEqualNP.Outside.L_lib_1784

theorem PEqualNP.Outside.L_lib_1784 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m : Nat) (A : Fin k → Fin m → Fin 3) (b t : Nat),
  let report := fun (s : Fin m → Bool) (i : Fin k) =>
    ∑ j : Fin m, if s j then A i j else - A i j
  let count := fun (L : Fin k → Fin 3 → Bool) =>
    (Finset.univ.filter (fun s : Fin m → Bool => ∀ i, L i (report s i) = true)).card
  let cost := fun (L : Fin k → Fin 3 → Bool) =>
    (Finset.univ.filter (fun i => ∃ z, L i z = false)).card
  let zeros := fun (h : Fin k → Fin 3) => (Finset.univ.filter (fun j =>
    (∑ i : Fin k, h i * A i j) = 0)).card
  let supp := fun (h : Fin k → Fin 3) => (Finset.univ.filter (fun i => h i ≠ 0)).card
  let barrier := ∀ h, supp h ≤ b → t ≤ zeros h
  ((∀ L, cost L ≤ b → 2^t ∣ count L) ↔ barrier) ∧
    ∀ h, supp h ≤ b → zeros h < t →
      ∃ z : Fin k → Fin 3, ¬ (2^t ∣ count (fun i c => decide (h i = 0 ∨ c = z i)))) := by
  classical
  dsimp only
  intro k m A b t
  simp only [decide_eq_true_eq]
  convert! assemble A b t using 0
  unfold rep coeff
  congr!
