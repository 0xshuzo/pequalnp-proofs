import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2181_aux

def ink (t : Int) : Fin 3 := Fin.ofNat 3 (t % 3).toNat

theorem ink_add_nat (z : Int) (n : Nat) : ink (z + (n : Int)) = ink z + Fin.ofNat 3 n := by
  unfold ink
  apply Fin.ext
  have h1 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
  have h2 : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
  have h3 : 0 ≤ (z + (n : Int)) % 3 := Int.emod_nonneg (z + (n : Int)) (by omega)
  have h4 : (z + (n : Int)) % 3 < 3 := Int.emod_lt_of_pos (z + (n : Int)) (by omega)
  have h5 : (z + (n : Int)) % 3 = (z % 3 + ((n : Int) % 3)) % 3 := Int.add_emod z (n : Int) 3
  simp only [Fin.val_add, Fin.val_ofNat]
  omega

theorem ink_ne_of_abs_eq_one (z1 z2 : Int) (h : |z1 - z2| = 1) : ink z1 ≠ ink z2 := by
  simp only [abs_eq_max_neg] at h
  intro heq
  have hv := congrArg Fin.val heq
  unfold ink at hv
  simp only [Fin.val_ofNat] at hv
  have h1 : 0 ≤ z1 % 3 := Int.emod_nonneg z1 (by omega)
  have h2 : z1 % 3 < 3 := Int.emod_lt_of_pos z1 (by omega)
  have h3 : 0 ≤ z2 % 3 := Int.emod_nonneg z2 (by omega)
  have h4 : z2 % 3 < 3 := Int.emod_lt_of_pos z2 (by omega)
  have hcases : z1 = z2 + 1 ∨ z2 = z1 + 1 := by omega
  rcases hcases with rfl | rfl <;> omega

theorem ink_step_choice (z : Int) (c : Fin 3) (hne : ink z ≠ c) :
    ink (z + 1) = c ∨ ink (z - 1) = c := by
  by_cases h1 : ink (z + 1) = c
  · exact Or.inl h1
  · right
    apply Fin.ext
    have h1' : (ink (z + 1)).val ≠ c.val := fun h => h1 (Fin.ext h)
    have hz' : (ink z).val ≠ c.val := fun h => hne (Fin.ext h)
    unfold ink at h1' hz' ⊢
    simp only [Fin.val_ofNat] at h1' hz' ⊢
    have ha : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
    have hb : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
    have hc : c.val < 3 := c.isLt
    omega

def startVal (c : Fin 3) (p0 : Int) : Int :=
  match c.val, (p0 % 2).toNat with
  | 0, 0 => 0
  | 0, _ => 3
  | 1, 0 => -2
  | 1, _ => 1
  | _, 0 => 2
  | _, _ => -1

theorem startVal_spec (c : Fin 3) (p0 : Int) :
    ink (startVal c p0) = c ∧ startVal c p0 % 2 = p0 % 2 ∧
      -2 ≤ startVal c p0 ∧ startVal c p0 ≤ 3 := by
  have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  have hp : p0 % 2 = 0 ∨ p0 % 2 = 1 := by omega
  rcases hc with h0 | h1 | h2 <;> rcases hp with hp0 | hp1
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h0, hp0]
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h0, hp1]
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h1, hp0]
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h1, hp1]
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h2, hp0]
  · refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩ <;> simp [startVal, ink, h2, hp1]

def lift1D (c : Nat → Fin 3) (z0 : Int) : Nat → Int
  | 0 => z0
  | n + 1 =>
    let prev := lift1D c z0 n
    if ink (prev + 1) = c (n + 1) then prev + 1 else prev - 1

theorem lift1D_ink (c : Nat → Fin 3) (z0 : Int) (N : Nat)
    (h0 : ink z0 = c 0) (hstep : ∀ t < N, c t ≠ c (t + 1)) :
    ∀ t ≤ N, ink (lift1D c z0 t) = c t := by
  intro t ht
  induction t with
  | zero => exact h0
  | succ k ih =>
    have ihk : ink (lift1D c z0 k) = c k := ih (by omega)
    have hne : ink (lift1D c z0 k) ≠ c (k + 1) := by rw [ihk]; exact hstep k (by omega)
    simp only [lift1D]
    split_ifs with h1
    · exact h1
    · rcases ink_step_choice (lift1D c z0 k) (c (k + 1)) hne with hp | hm
      · exact absurd hp h1
      · exact hm

theorem lift1D_step (c : Nat → Fin 3) (z0 : Int) (t : Nat) :
    |lift1D c z0 (t + 1) - lift1D c z0 t| = 1 := by
  change |(if ink (lift1D c z0 t + 1) = c (t + 1) then lift1D c z0 t + 1 else lift1D c z0 t - 1) - lift1D c z0 t| = 1
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

theorem lift1D_parity (c : Nat → Fin 3) (z0 : Int) (t : Nat) :
    lift1D c z0 t % 2 = (z0 + (t : Int)) % 2 := by
  induction t with
  | zero => simp [lift1D]
  | succ k ih =>
    have hs := lift1D_step c z0 k
    simp only [abs_eq_max_neg] at hs
    push_cast
    omega

theorem lift1D_lip (c : Nat → Fin 3) (z0 : Int) (t1 t2 : Nat) :
    |lift1D c z0 t1 - lift1D c z0 t2| ≤ |(t1 : Int) - (t2 : Int)| := by
  have hle : ∀ a b : Nat, a ≤ b → |lift1D c z0 b - lift1D c z0 a| ≤ ((b - a : Nat) : Int) := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
    | succ k ih =>
      by_cases hak : a ≤ k
      · have ihk := ih hak
        have hs := lift1D_step c z0 k
        simp only [abs_eq_max_neg] at ihk hs ⊢
        omega
      · have ha : a = k + 1 := by omega
        subst ha; simp
  by_cases h : t1 ≤ t2
  · have h1 := hle t1 t2 h
    simp only [abs_eq_max_neg] at h1 ⊢
    omega
  · have h1 := hle t2 t1 (by omega)
    simp only [abs_eq_max_neg] at h1 ⊢
    omega

theorem lift1D_bound (c : Nat → Fin 3) (z0 : Int) (t : Nat) :
    z0 - (t : Int) ≤ lift1D c z0 t ∧ lift1D c z0 t ≤ z0 + (t : Int) := by
  have h := lift1D_lip c z0 t 0
  simp only [lift1D, Nat.cast_zero, sub_zero, abs_eq_max_neg] at h
  omega

def foldH (a e : Nat) (Z : Nat → Int) (t : Int) : Int :=
  Z (min t ((2 * a + e : Nat) - t)).toNat + (if (a : Int) < t then (e : Int) else 0)

theorem foldH_zero (a e : Nat) (Z : Nat → Int) : foldH a e Z 0 = Z 0 := by
  unfold foldH
  have h1 : min (0 : Int) (((2 * a + e : Nat) : Int) - 0) = 0 := by omega
  have h2 : ¬ ((a : Int) < 0) := by omega
  rw [h1]
  simp only [Int.toNat_zero, h2, ↓reduceIte, add_zero]

theorem foldH_d (a e : Nat) (Z : Nat → Int) (he : e ≤ 1) (hd : 0 < 2 * a + e) :
    foldH a e Z (2 * a + e : Nat) = Z 0 + (e : Int) := by
  unfold foldH
  have h1 : min ((2 * a + e : Nat) : Int) (((2 * a + e : Nat) : Int) - (2 * a + e : Nat)) = 0 := by omega
  rw [h1]
  split_ifs with hlt
  · simp
  · have he0 : e = 0 := by omega
    simp [he0]

theorem foldH_step (a e : Nat) (Z : Nat → Int) (he : e ≤ 1) (hd : 0 < 2 * a + e)
    (hZ : ∀ t : Nat, |Z (t + 1) - Z t| = 1) (t : Int) (ht0 : 0 ≤ t) (ht1 : t + 1 ≤ (2 * a + e : Nat)) :
    |foldH a e Z (t + 1) - foldH a e Z t| = 1 := by
  unfold foldH
  by_cases hlt : t + 1 ≤ (a : Int)
  · have h1 : min (t + 1) (((2 * a + e : Nat) : Int) - (t + 1)) = t + 1 := by omega
    have h2 : min t (((2 * a + e : Nat) : Int) - t) = t := by omega
    have h3 : ¬ ((a : Int) < t + 1) := by omega
    have h4 : ¬ ((a : Int) < t) := by omega
    rw [h1, h2]
    simp only [h3, h4, ↓reduceIte, add_zero]
    have hto : (t + 1).toNat = t.toNat + 1 := by omega
    rw [hto]
    exact hZ t.toNat
  · by_cases hgt : (a : Int) < t
    · have h1 : min (t + 1) (((2 * a + e : Nat) : Int) - (t + 1)) = ((2 * a + e : Nat) : Int) - (t + 1) := by omega
      have h2 : min t (((2 * a + e : Nat) : Int) - t) = ((2 * a + e : Nat) : Int) - t := by omega
      have h3 : (a : Int) < t + 1 := by omega
      rw [h1, h2]
      simp only [h3, hgt, ↓reduceIte]
      have hto : (((2 * a + e : Nat) : Int) - t).toNat = (((2 * a + e : Nat) : Int) - (t + 1)).toNat + 1 := by omega
      rw [hto]
      have hs := hZ ((((2 * a + e : Nat) : Int) - (t + 1)).toNat)
      simp only [abs_eq_max_neg] at hs ⊢
      omega
    · have hta : t = (a : Int) := by omega
      subst hta
      have h2 : min (a : Int) (((2 * a + e : Nat) : Int) - (a : Int)) = (a : Int) := by omega
      have h3 : (a : Int) < (a : Int) + 1 := by omega
      have h4 : ¬ ((a : Int) < (a : Int)) := by omega
      rw [h2]
      simp only [h3, h4, ↓reduceIte, add_zero]
      by_cases he0 : e = 0
      · subst he0
        have ha1 : 1 ≤ a := by omega
        have h1 : min ((a : Int) + 1) (((2 * a + 0 : Nat) : Int) - ((a : Int) + 1)) = (a : Int) - 1 := by omega
        rw [h1]
        have hto1 : ((a : Int) - 1).toNat = a - 1 := by omega
        have hto2 : (a : Int).toNat = a := by omega
        rw [hto1, hto2]
        have haeq : a = (a - 1) + 1 := by omega
        have hs := hZ (a - 1)
        rw [← haeq] at hs
        simp only [Nat.cast_zero, add_zero, abs_eq_max_neg] at hs ⊢
        omega
      · have he1 : e = 1 := by omega
        subst he1
        have h1 : min ((a : Int) + 1) (((2 * a + 1 : Nat) : Int) - ((a : Int) + 1)) = (a : Int) := by omega
        rw [h1]
        simp only [Nat.cast_one, abs_eq_max_neg]
        omega

theorem foldH_lip (a e : Nat) (Z : Nat → Int) (he : e ≤ 1) (hd : 0 < 2 * a + e)
    (hZ : ∀ t : Nat, |Z (t + 1) - Z t| = 1) (t1 t2 : Int)
    (h1 : 0 ≤ t1 ∧ t1 ≤ (2 * a + e : Nat)) (h2 : 0 ≤ t2 ∧ t2 ≤ (2 * a + e : Nat)) :
    |foldH a e Z t1 - foldH a e Z t2| ≤ |t1 - t2| := by
  have hle : ∀ (s : Int) (n : Nat), 0 ≤ s → s + (n : Int) ≤ (2 * a + e : Nat) →
      |foldH a e Z (s + (n : Int)) - foldH a e Z s| ≤ (n : Int) := by
    intro s n hs hsn
    induction n with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hst := foldH_step a e Z he hd hZ (s + (k : Int)) (by omega) (by omega)
      push_cast at hst ⊢
      have hadd : s + ((k : Int) + 1) = (s + (k : Int)) + 1 := by omega
      rw [hadd]
      simp only [abs_eq_max_neg] at ihk hst ⊢
      omega
  by_cases h12 : t1 ≤ t2
  · have h := hle t1 (t2 - t1).toNat h1.1 (by omega)
    have heq : t1 + ((t2 - t1).toNat : Int) = t2 := by omega
    rw [heq] at h
    simp only [abs_eq_max_neg] at h ⊢
    omega
  · have h := hle t2 (t1 - t2).toNat h2.1 (by omega)
    have heq : t2 + ((t1 - t2).toNat : Int) = t1 := by omega
    rw [heq] at h
    simp only [abs_eq_max_neg] at h ⊢
    omega

theorem foldH_parity (a e : Nat) (Z : Nat → Int) (he : e ≤ 1) (hd : 0 < 2 * a + e)
    (hZ : ∀ t : Nat, |Z (t + 1) - Z t| = 1) (t : Int) (ht : 0 ≤ t ∧ t ≤ (2 * a + e : Nat)) :
    foldH a e Z t % 2 = (Z 0 + t) % 2 := by
  have hnat : ∀ n : Nat, (n : Int) ≤ (2 * a + e : Nat) →
      foldH a e Z (n : Int) % 2 = (Z 0 + (n : Int)) % 2 := by
    intro n hn
    induction n with
    | zero =>
      rw [Nat.cast_zero, foldH_zero]
      simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hst := foldH_step a e Z he hd hZ (k : Int) (by omega) (by omega)
      simp only [abs_eq_max_neg] at hst
      push_cast at hst ⊢
      omega
  have h := hnat t.toNat (by omega)
  have heq : (t.toNat : Int) = t := by omega
  rw [heq] at h
  exact h

theorem foldH_bound (a e : Nat) (Z : Nat → Int) (he : e ≤ 1)
    (hZb : ∀ t ≤ a, Z 0 - (t : Int) ≤ Z t ∧ Z t ≤ Z 0 + (t : Int))
    (t : Int) (_ht : 0 ≤ t ∧ t ≤ (2 * a + e : Nat)) :
    Z 0 - (a : Int) ≤ foldH a e Z t ∧ foldH a e Z t ≤ Z 0 + (a : Int) + (e : Int) := by
  unfold foldH
  have hle : (min t (((2 * a + e : Nat) : Int) - t)).toNat ≤ a := by omega
  have hb := hZb _ hle
  split_ifs <;> omega

def bdy (d : Nat) : Finset (Int × Int) :=
  (((Finset.range (d + 1)).image fun u : Nat => ((u : Int), (0 : Int))) ∪
   ((Finset.range (d + 1)).image fun u : Nat => ((u : Int), (d : Int)))) ∪
  (((Finset.range (d + 1)).image fun v : Nat => ((0 : Int), (v : Int))) ∪
   ((Finset.range (d + 1)).image fun v : Nat => ((d : Int), (v : Int))))

theorem bdy_nonempty (d : Nat) : (bdy d).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  unfold bdy
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl (Or.inl ⟨0, by omega, rfl⟩)

theorem mem_bdy_iff (d : Nat) (p : Int × Int) :
    p ∈ bdy d ↔ 0 ≤ p.1 ∧ p.1 ≤ (d : Int) ∧ 0 ≤ p.2 ∧ p.2 ≤ (d : Int) ∧
      (p.1 = 0 ∨ p.1 = (d : Int) ∨ p.2 = 0 ∨ p.2 = (d : Int)) := by
  unfold bdy
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ((⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) | (⟨v, hv, heq⟩ | ⟨v, hv, heq⟩))
    · cases heq; exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩
    · cases heq; exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩
    · cases heq; exact ⟨by omega, by omega, by omega, by omega, Or.inl rfl⟩
    · cases heq; exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl)⟩
  · rintro ⟨hx0, hxd, hy0, hyd, hside⟩
    rcases hside with h1 | h2 | h3 | h4
    · refine Or.inr (Or.inl ⟨p.2.toNat, by omega, Prod.ext ?_ ?_⟩)
      · exact h1.symm
      · simp only []; omega
    · refine Or.inr (Or.inr ⟨p.2.toNat, by omega, Prod.ext ?_ ?_⟩)
      · exact h2.symm
      · simp only []; omega
    · refine Or.inl (Or.inl ⟨p.1.toNat, by omega, Prod.ext ?_ ?_⟩)
      · simp only []; omega
      · exact h3.symm
    · refine Or.inl (Or.inr ⟨p.1.toNat, by omega, Prod.ext ?_ ?_⟩)
      · simp only []; omega
      · exact h4.symm

def bdyH (d e : Nat) (B L : Int → Int) (u v : Int) : Int :=
  if v = 0 then B u
  else if v = (d : Int) then B u + (e : Int)
  else if u = 0 then L v
  else L v + (e : Int)

theorem bdyH_sides (d e : Nat) (B L : Int → Int) (hd : 0 < d)
    (h00 : B 0 = L 0) (hd0 : B (d : Int) = L 0 + (e : Int)) (h0d : L (d : Int) = L 0 + (e : Int)) :
    (∀ u, bdyH d e B L u 0 = B u) ∧
    (∀ u, bdyH d e B L u (d : Int) = B u + (e : Int)) ∧
    (∀ v, bdyH d e B L 0 v = L v) ∧
    (∀ v, bdyH d e B L (d : Int) v = L v + (e : Int)) := by
  have hdne : (d : Int) ≠ 0 := by omega
  refine ⟨fun u => by simp [bdyH], fun u => by simp only [bdyH, hdne, ↓reduceIte], fun v => ?_, fun v => ?_⟩
  · unfold bdyH
    by_cases h1 : v = 0
    · subst h1; simp only [↓reduceIte]; exact h00
    · by_cases h2 : v = (d : Int)
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
  · unfold bdyH
    by_cases h1 : v = 0
    · subst h1; simp only [↓reduceIte]; exact hd0
    · by_cases h2 : v = (d : Int)
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, hdne, ↓reduceIte]

theorem bdyH_lip (d e : Nat) (B L : Int → Int) (hd : 0 < d) (hed : e ≤ d)
    (h00 : B 0 = L 0) (hd0 : B (d : Int) = L 0 + (e : Int)) (h0d : L (d : Int) = L 0 + (e : Int))
    (hB : ∀ u1 u2, 0 ≤ u1 ∧ u1 ≤ (d : Int) → 0 ≤ u2 ∧ u2 ≤ (d : Int) → |B u1 - B u2| ≤ |u1 - u2|)
    (hL : ∀ v1 v2, 0 ≤ v1 ∧ v1 ≤ (d : Int) → 0 ≤ v2 ∧ v2 ≤ (d : Int) → |L v1 - L v2| ≤ |v1 - v2|)
    (p q : Int × Int) (hp : p ∈ bdy d) (hq : q ∈ bdy d) :
    |bdyH d e B L p.1 p.2 - bdyH d e B L q.1 q.2| ≤ |p.1 - q.1| + |p.2 - q.2| := by
  obtain ⟨hbot, htop, hleft, hright⟩ := bdyH_sides d e B L hd h00 hd0 h0d
  obtain ⟨hp1, hp2, hp3, hp4, hps⟩ := (mem_bdy_iff d p).mp hp
  obtain ⟨hq1, hq2, hq3, hq4, hqs⟩ := (mem_bdy_iff d q).mp hq
  rcases hps with hpL | hpR | hpB | hpT <;> rcases hqs with hqL | hqR | hqB | hqT
  · rw [hpL, hqL, hleft, hleft]; have h := hL p.2 q.2 ⟨hp3, hp4⟩ ⟨hq3, hq4⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpL, hqR, hleft, hright]; have h := hL p.2 q.2 ⟨hp3, hp4⟩ ⟨hq3, hq4⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpL, hqB, hleft, hbot]
    have h1 := hL p.2 0 ⟨hp3, hp4⟩ ⟨by omega, by omega⟩
    have h2 := hB 0 q.1 ⟨by omega, by omega⟩ ⟨hq1, hq2⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpL, hqT, hleft, htop]
    have h1 := hL p.2 (d : Int) ⟨hp3, hp4⟩ ⟨by omega, by omega⟩
    have h2 := hB 0 q.1 ⟨by omega, by omega⟩ ⟨hq1, hq2⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpR, hqL, hright, hleft]; have h := hL p.2 q.2 ⟨hp3, hp4⟩ ⟨hq3, hq4⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpR, hqR, hright, hright]; have h := hL p.2 q.2 ⟨hp3, hp4⟩ ⟨hq3, hq4⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpR, hqB, hright, hbot]
    have h1 := hL p.2 0 ⟨hp3, hp4⟩ ⟨by omega, by omega⟩
    have h2 := hB (d : Int) q.1 ⟨by omega, by omega⟩ ⟨hq1, hq2⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpR, hqT, hright, htop]
    have h1 := hL p.2 (d : Int) ⟨hp3, hp4⟩ ⟨by omega, by omega⟩
    have h2 := hB (d : Int) q.1 ⟨by omega, by omega⟩ ⟨hq1, hq2⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpB, hqL, hbot, hleft]
    have h1 := hB p.1 0 ⟨hp1, hp2⟩ ⟨by omega, by omega⟩
    have h2 := hL 0 q.2 ⟨by omega, by omega⟩ ⟨hq3, hq4⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpB, hqR, hbot, hright]
    have h1 := hB p.1 (d : Int) ⟨hp1, hp2⟩ ⟨by omega, by omega⟩
    have h2 := hL 0 q.2 ⟨by omega, by omega⟩ ⟨hq3, hq4⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpB, hqB, hbot, hbot]; have h := hB p.1 q.1 ⟨hp1, hp2⟩ ⟨hq1, hq2⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpB, hqT, hbot, htop]; have h := hB p.1 q.1 ⟨hp1, hp2⟩ ⟨hq1, hq2⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpT, hqL, htop, hleft]
    have h1 := hB p.1 0 ⟨hp1, hp2⟩ ⟨by omega, by omega⟩
    have h2 := hL (d : Int) q.2 ⟨by omega, by omega⟩ ⟨hq3, hq4⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpT, hqR, htop, hright]
    have h1 := hB p.1 (d : Int) ⟨hp1, hp2⟩ ⟨by omega, by omega⟩
    have h2 := hL (d : Int) q.2 ⟨by omega, by omega⟩ ⟨hq3, hq4⟩
    simp only [abs_eq_max_neg] at h1 h2 ⊢; omega
  · rw [hpT, hqB, htop, hbot]; have h := hB p.1 q.1 ⟨hp1, hp2⟩ ⟨hq1, hq2⟩; simp only [abs_eq_max_neg] at h ⊢; omega
  · rw [hpT, hqT, htop, htop]; have h := hB p.1 q.1 ⟨hp1, hp2⟩ ⟨hq1, hq2⟩; simp only [abs_eq_max_neg] at h ⊢; omega

def mcU (d : Nat) (g : Int × Int → Int) (u v : Int) : Int :=
  (bdy d).inf' (bdy_nonempty d) fun p => g p + (|u - p.1| + |v - p.2|)

def mcL (d : Nat) (g : Int × Int → Int) (u v : Int) : Int :=
  (bdy d).sup' (bdy_nonempty d) fun p => g p - (|u - p.1| + |v - p.2|)

theorem mcU_step_le (d : Nat) (g : Int × Int → Int) (u1 v1 u2 v2 : Int)
    (hstep : |u1 - u2| + |v1 - v2| = 1) :
    |mcU d g u1 v1 - mcU d g u2 v2| ≤ 1 := by
  simp only [abs_eq_max_neg] at hstep ⊢
  have h1 : mcU d g u1 v1 ≤ mcU d g u2 v2 + 1 := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (bdy_nonempty d) (fun p => g p + (|u2 - p.1| + |v2 - p.2|))
    have hle : mcU d g u1 v1 ≤ g p + (|u1 - p.1| + |v1 - p.2|) := Finset.inf'_le _ hp
    change mcU d g u2 v2 = g p + (|u2 - p.1| + |v2 - p.2|) at hpeq
    simp only [abs_eq_max_neg] at hle hpeq
    omega
  have h2 : mcU d g u2 v2 ≤ mcU d g u1 v1 + 1 := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (bdy_nonempty d) (fun p => g p + (|u1 - p.1| + |v1 - p.2|))
    have hle : mcU d g u2 v2 ≤ g p + (|u2 - p.1| + |v2 - p.2|) := Finset.inf'_le _ hp
    change mcU d g u1 v1 = g p + (|u1 - p.1| + |v1 - p.2|) at hpeq
    simp only [abs_eq_max_neg] at hle hpeq
    omega
  omega

theorem mcL_step_le (d : Nat) (g : Int × Int → Int) (u1 v1 u2 v2 : Int)
    (hstep : |u1 - u2| + |v1 - v2| = 1) :
    |mcL d g u1 v1 - mcL d g u2 v2| ≤ 1 := by
  simp only [abs_eq_max_neg] at hstep ⊢
  have h1 : mcL d g u1 v1 ≤ mcL d g u2 v2 + 1 := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (bdy_nonempty d) (fun p => g p - (|u1 - p.1| + |v1 - p.2|))
    have hle : g p - (|u2 - p.1| + |v2 - p.2|) ≤ mcL d g u2 v2 :=
      Finset.le_sup' (fun p => g p - (|u2 - p.1| + |v2 - p.2|)) hp
    change mcL d g u1 v1 = g p - (|u1 - p.1| + |v1 - p.2|) at hpeq
    simp only [abs_eq_max_neg] at hle hpeq
    omega
  have h2 : mcL d g u2 v2 ≤ mcL d g u1 v1 + 1 := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (bdy_nonempty d) (fun p => g p - (|u2 - p.1| + |v2 - p.2|))
    have hle : g p - (|u1 - p.1| + |v1 - p.2|) ≤ mcL d g u1 v1 :=
      Finset.le_sup' (fun p => g p - (|u1 - p.1| + |v1 - p.2|)) hp
    change mcL d g u2 v2 = g p - (|u2 - p.1| + |v2 - p.2|) at hpeq
    simp only [abs_eq_max_neg] at hle hpeq
    omega
  omega

theorem mcU_parity (d : Nat) (g : Int × Int → Int) (z0 : Int)
    (hg : ∀ p ∈ bdy d, g p % 2 = (z0 + p.1 + p.2) % 2) (u v : Int) :
    mcU d g u v % 2 = (z0 + u + v) % 2 := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (bdy_nonempty d) (fun p => g p + (|u - p.1| + |v - p.2|))
  have hgp := hg p hp
  change mcU d g u v = g p + (|u - p.1| + |v - p.2|) at hpeq
  simp only [abs_eq_max_neg] at hpeq
  omega

theorem mcL_parity (d : Nat) (g : Int × Int → Int) (z0 : Int)
    (hg : ∀ p ∈ bdy d, g p % 2 = (z0 + p.1 + p.2) % 2) (u v : Int) :
    mcL d g u v % 2 = (z0 + u + v) % 2 := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (bdy_nonempty d) (fun p => g p - (|u - p.1| + |v - p.2|))
  have hgp := hg p hp
  change mcL d g u v = g p - (|u - p.1| + |v - p.2|) at hpeq
  simp only [abs_eq_max_neg] at hpeq
  omega

theorem mcU_on_bdy (d : Nat) (g : Int × Int → Int)
    (hlip : ∀ p ∈ bdy d, ∀ q ∈ bdy d, |g p - g q| ≤ |p.1 - q.1| + |p.2 - q.2|)
    (q : Int × Int) (hq : q ∈ bdy d) :
    mcU d g q.1 q.2 = g q := by
  apply le_antisymm
  · have h := Finset.inf'_le (fun p => g p + (|q.1 - p.1| + |q.2 - p.2|)) hq
    simp only [sub_self, abs_zero, add_zero] at h
    exact h
  · refine Finset.le_inf' (bdy_nonempty d) _ fun p hp => ?_
    have h := hlip p hp q hq
    simp only [abs_eq_max_neg] at h ⊢
    omega

theorem mcL_on_bdy (d : Nat) (g : Int × Int → Int)
    (hlip : ∀ p ∈ bdy d, ∀ q ∈ bdy d, |g p - g q| ≤ |p.1 - q.1| + |p.2 - q.2|)
    (q : Int × Int) (hq : q ∈ bdy d) :
    mcL d g q.1 q.2 = g q := by
  apply le_antisymm
  · refine Finset.sup'_le (bdy_nonempty d) _ fun p hp => ?_
    have h := hlip p hp q hq
    simp only [abs_eq_max_neg] at h ⊢
    omega
  · have h := Finset.le_sup' (fun p => g p - (|q.1 - p.1| + |q.2 - p.2|)) hq
    simp only [sub_self, abs_zero, add_zero, sub_zero] at h
    exact h

theorem clamp_step_eq_one (a1 b1 c1 a2 b2 c2 : Int)
    (ha : |a1 - a2| ≤ 1) (hb : |b1 - b2| ≤ 1) (hc : |c1 - c2| ≤ 1)
    (hp1 : a1 % 2 = c1 % 2 ∧ b1 % 2 = c1 % 2)
    (hp2 : a2 % 2 = c2 % 2 ∧ b2 % 2 = c2 % 2)
    (hpar : c1 % 2 ≠ c2 % 2) :
    |min a1 (max b1 c1) - min a2 (max b2 c2)| = 1 := by
  simp only [abs_eq_max_neg] at ha hb hc
  have ha12 : a1 - a2 ≤ 1 ∧ a2 - a1 ≤ 1 := by omega
  have hb12 : b1 - b2 ≤ 1 ∧ b2 - b1 ≤ 1 := by omega
  have hc12 : c1 - c2 ≤ 1 ∧ c2 - c1 ≤ 1 := by omega
  set x1 := max b1 c1
  set x2 := max b2 c2
  have hx12 : x1 - x2 ≤ 1 ∧ x2 - x1 ≤ 1 := by
    dsimp only [x1, x2]; omega
  have hxp1 : x1 % 2 = c1 % 2 := by
    dsimp only [x1]; by_cases h : b1 ≤ c1
    · rw [max_eq_right h]
    · rw [max_eq_left (by omega), hp1.2]
  have hxp2 : x2 % 2 = c2 % 2 := by
    dsimp only [x2]; by_cases h : b2 ≤ c2
    · rw [max_eq_right h]
    · rw [max_eq_left (by omega), hp2.2]
  set y1 := min a1 x1
  set y2 := min a2 x2
  have hy12 : y1 - y2 ≤ 1 ∧ y2 - y1 ≤ 1 := by
    dsimp only [y1, y2]; omega
  have hyp1 : y1 % 2 = c1 % 2 := by
    dsimp only [y1]; by_cases h : a1 ≤ x1
    · rw [min_eq_left h, hp1.1]
    · rw [min_eq_right (by omega), hxp1]
  have hyp2 : y2 % 2 = c2 % 2 := by
    dsimp only [y2]; by_cases h : a2 ≤ x2
    · rw [min_eq_left h, hp2.1]
    · rw [min_eq_right (by omega), hxp2]
  change |y1 - y2| = 1
  simp only [abs_eq_max_neg]
  omega

theorem emod_sub_le_iff (b l : Nat) (hb : 0 < b) (hl : 2 ≤ l) (t : Int) :
    ((b : Int) - t) % ((b + l : Nat) : Int) ≤ (b : Int) ↔
      t % ((b + l : Nat) : Int) ≤ (b : Int) := by
  set p : Int := ((b + l : Nat) : Int)
  have hp : 0 < p := by omega
  have hbp : (b : Int) < p := by omega
  set r : Int := t % p
  have hr0 : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hrp : r < p := Int.emod_lt_of_pos t hp
  have hdiv : p * (t / p) + r = t := Int.mul_ediv_add_emod t p
  have hsub : (b : Int) - t = p * (-(t / p)) + ((b : Int) - r) := by
    have : p * (-(t / p)) = -(p * (t / p)) := Int.mul_neg p (t / p)
    omega
  by_cases hrb : r ≤ (b : Int)
  · have hmod : ((b : Int) - t) % p = (b : Int) - r := by
      rw [hsub, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    constructor <;> intro _ <;> omega
  · have hsub2 : (b : Int) - t = p * (-(t / p) - 1) + (p + (b : Int) - r) := by
      have : p * (-(t / p) - 1) = p * (-(t / p)) - p := by rw [Int.mul_sub, Int.mul_one]
      omega
    have hmod : ((b : Int) - t) % p = p + (b : Int) - r := by
      rw [hsub2, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    constructor <;> intro _ <;> omega

theorem emod_atAxis_le_iff (b l : Nat) (hb : 0 < b) (hl : 2 ≤ l) (m : Int) (rev : Bool) (t : Int) :
    (m * ((b + l : Nat) : Int) + (if rev then (b : Int) - t else t)) % ((b + l : Nat) : Int) ≤ (b : Int) ↔
      t % ((b + l : Nat) : Int) ≤ (b : Int) := by
  rw [Int.mul_add_emod_self_right]
  cases rev
  · simp
  · simp only [ite_true]
    exact emod_sub_le_iff b l hb hl t

theorem emod_fold_le_iff (b l h : Nat) (hb : 0 < b) (hl : 2 ≤ l) (t : Int) :
    (min t (((2 * (h * (b + l) + b / 2) + b % 2 : Nat) : Int) - t)) % ((b + l : Nat) : Int) ≤ (b : Int) ↔
      t % ((b + l : Nat) : Int) ≤ (b : Int) := by
  set p := b + l
  set a := h * p + b / 2
  set e := b % 2
  set d := 2 * a + e
  have hd_eq : (d : Int) = (2 * (h : Int)) * (p : Int) + (b : Int) := by
    have h1 : d = 2 * (h * p) + b := by
      dsimp only [d, a, e]
      omega
    have h2 : d = 2 * h * p + b := by rw [h1]; ring
    push_cast [h2]
    ring
  by_cases hmin : t ≤ (d : Int) - t
  · rw [min_eq_left hmin]
  · rw [min_eq_right (by omega)]
    have hrew : (d : Int) - t = (2 * (h : Int)) * (p : Int) + ((b : Int) - t) := by omega
    rw [hrew, Int.mul_add_emod_self_right]
    exact emod_sub_le_iff b l hb hl t

theorem proved :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ b l k : Nat, 0 < b → 2 ≤ l →
      let p := b+l
      let mesh := fun (x y : Int) => x % (p : Int) ≤ b ∨ y % (p : Int) ≤ b
      let C := Int → Int → Fin 3
      let proper := fun (T : Int → Int → Prop) (f : C) => ∀ x y, T x y →
        (T (x+1) y → f x y ≠ f (x+1) y) ∧ (T x (y+1) → f x y ≠ f x (y+1))
      let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
      ∀ (h : Fin k → Nat) (ox oy : Fin k → Int) (rx ry : Fin k → Bool),
      let a := fun i => h i*p + b/2
      let e := b % 2
      let d := fun i => 2*a i+e
      let radius := fun i => a i+6
      let atAxis := fun (m : Int) (rev : Bool) (t : Int) =>
        m*(p : Int) + (if rev then (b : Int)-t else t)
      let loc := fun (i : Fin k) (u v : Int) => (atAxis (ox i) (rx i) u, atAxis (oy i) (ry i) v)
      let coord := fun (m : Int) (rev : Bool) (x : Int) =>
        if rev then (b : Int) + m*(p : Int)-x else x-m*(p : Int)
      let square := fun (i : Fin k) (lo hi x y : Int) =>
        lo ≤ coord (ox i) (rx i) x ∧ coord (ox i) (rx i) x ≤ hi ∧
        lo ≤ coord (oy i) (ry i) y ∧ coord (oy i) (ry i) y ≤ hi
      let collar := fun i => square i (-(radius i : Int)) ((d i : Int) + radius i)
      (∀ i j, i ≠ j → ∀ x y, collar i x y → ¬collar j x y) →
      ∀ bank : Fin k → C,
        (∀ i, proper (fun u v => 0 ≤ u ∧ u ≤ a i ∧ 0 ≤ v ∧ v ≤ a i ∧ mesh u v) (bank i)) →
        ∃ (f : C) (H : Int → Int → Int), proper mesh f ∧
          (∀ x y, |H (x+1) y-H x y| = 1 ∧ |H x (y+1)-H x y| = 1) ∧
          (∀ x y, mesh x y → (∀ i, ¬square i 1 ((d i : Int)-1) x y) → f x y = ink (H x y)) ∧
          (∀ x y, mesh x y → (∀ i, ¬collar i x y) → f x y = ink ((x+y) % 2)) ∧
          ∀ i (u v : Int), 0 ≤ u → u ≤ d i → 0 ≤ v → v ≤ d i → mesh u v →
            let fold := fun (t : Int) => min t ((d i : Int)-t)
            let rot := fun (t : Int) => if (a i : Int) < t then e else 0
            f (loc i u v).1 (loc i u v).2 =
              bank i (fold u) (fold v) + Fin.ofNat 3 (rot u + rot v) := by
  intro b l k hb hl p mesh C proper ink' h ox oy rx ry a e d radius atAxis loc coord square collar hdisj bank hbank
  have he_le1 : e ≤ 1 := by dsimp only [e]; omega
  have hd_def : ∀ i : Fin k, d i = 2 * a i + e := fun _ => rfl
  have hrad_def : ∀ i : Fin k, radius i = a i + 6 := fun _ => rfl
  have hd_pos : ∀ i : Fin k, 0 < d i := by
    intro i
    dsimp only [d, a, e]
    omega
  have hcoord_at : ∀ m rev t, coord m rev (atAxis m rev t) = t := by
    intro m rev t
    dsimp only [coord, atAxis]
    cases rev <;> simp <;> omega
  have hat_coord : ∀ m rev x, atAxis m rev (coord m rev x) = x := by
    intro m rev x
    dsimp only [coord, atAxis]
    cases rev <;> simp <;> omega
  have hcoord_dist : ∀ m rev x1 x2, |coord m rev x1 - coord m rev x2| = |x1 - x2| := by
    intro m rev x1 x2
    dsimp only [coord]
    cases rev <;> simp only [ite_true, ite_false, Bool.false_eq_true, abs_eq_max_neg] <;> omega
  have hmesh_loc : ∀ i u v, mesh (loc i u v).1 (loc i u v).2 ↔ mesh u v := by
    intro i u v
    dsimp only [mesh, loc, atAxis, p]
    convert or_congr (emod_atAxis_le_iff b l hb hl (ox i) (rx i) u) (emod_atAxis_le_iff b l hb hl (oy i) (ry i) v)
  have hmesh_coord : ∀ i x y, mesh (coord (ox i) (rx i) x) (coord (oy i) (ry i) y) ↔ mesh x y := by
    intro i x y
    have hm := hmesh_loc i (coord (ox i) (rx i) x) (coord (oy i) (ry i) y)
    dsimp only [loc] at hm
    rw [hat_coord, hat_coord] at hm
    exact hm.symm
  have hmesh_zero_v : ∀ u : Int, mesh u 0 := by
    intro u
    right
    simp only [Int.zero_emod]
    omega
  have hmesh_zero_u : ∀ v : Int, mesh 0 v := by
    intro v
    left
    simp only [Int.zero_emod]
    omega
  let fold_i : Fin k → Int → Int := fun i t => min t ((d i : Int) - t)
  let rot_i : Fin k → Int → Nat := fun i t => if (a i : Int) < t then e else 0
  let winG : Fin k → Int → Int → Fin 3 := fun i u v =>
    bank i (fold_i i u) (fold_i i v) + Fin.ofNat 3 (rot_i i u + rot_i i v)
  have hmesh_fold : ∀ i u v, mesh (fold_i i u) (fold_i i v) ↔ mesh u v := by
    intro i u v
    dsimp only [mesh, fold_i, d, a, e, p]
    exact or_congr (emod_fold_le_iff b l (h i) hb hl u) (emod_fold_le_iff b l (h i) hb hl v)
  have hwinG_proper : ∀ i u v, 0 ≤ u → u ≤ (d i : Int) → 0 ≤ v → v ≤ (d i : Int) → mesh u v →
      (u + 1 ≤ (d i : Int) → mesh (u + 1) v → winG i u v ≠ winG i (u + 1) v) ∧
      (v + 1 ≤ (d i : Int) → mesh u (v + 1) → winG i u v ≠ winG i u (v + 1)) := by
    intro i u v hu0 hud hv0 hvd hmuv
    have hdi := hd_def i
    have hfv_rng : 0 ≤ fold_i i v ∧ fold_i i v ≤ (a i : Int) := by
      dsimp only [fold_i]; omega
    have hfu_rng : 0 ≤ fold_i i u ∧ fold_i i u ≤ (a i : Int) := by
      dsimp only [fold_i]; omega
    have hm_f : mesh (fold_i i u) (fold_i i v) := (hmesh_fold i u v).mpr hmuv
    constructor
    · intro hu1 hmu1
      have hm_f1 : mesh (fold_i i (u + 1)) (fold_i i v) := (hmesh_fold i (u + 1) v).mpr hmu1
      dsimp only [winG]
      by_cases hlt : u + 1 ≤ (a i : Int)
      · have hf0 : fold_i i u = u := by dsimp only [fold_i]; omega
        have hf1 : fold_i i (u + 1) = u + 1 := by dsimp only [fold_i]; omega
        have hr0 : rot_i i u = 0 := by
          dsimp only [rot_i]
          have hnot : ¬((a i : Int) < u) := by omega
          simp only [hnot, ↓reduceIte]
        have hr1 : rot_i i (u + 1) = 0 := by
          dsimp only [rot_i]
          have hnot : ¬((a i : Int) < u + 1) := by omega
          simp only [hnot, ↓reduceIte]
        rw [hf0, hf1, hr0, hr1]
        have hne := (hbank i u (fold_i i v) ⟨hu0, by omega, hfv_rng.1, hfv_rng.2, hf0 ▸ hm_f⟩).1
          ⟨by omega, hlt, hfv_rng.1, hfv_rng.2, hf1 ▸ hm_f1⟩
        intro heq; exact hne (add_right_cancel heq)
      · by_cases hgt : (a i : Int) < u
        · have hf0 : fold_i i u = (d i : Int) - u := by dsimp only [fold_i]; omega
          have hf1 : fold_i i (u + 1) = (d i : Int) - u - 1 := by dsimp only [fold_i]; omega
          have hr0 : rot_i i u = e := by dsimp only [rot_i]; simp only [hgt, ↓reduceIte]
          have hr1 : rot_i i (u + 1) = e := by
            dsimp only [rot_i]
            have hpos : (a i : Int) < u + 1 := by omega
            simp only [hpos, ↓reduceIte]
          rw [hf0, hf1, hr0, hr1]
          have hstep : (d i : Int) - u - 1 + 1 = (d i : Int) - u := by omega
          have hne := (hbank i ((d i : Int) - u - 1) (fold_i i v)
            ⟨by omega, by omega, hfv_rng.1, hfv_rng.2, hf1 ▸ hm_f1⟩).1
            ⟨by omega, by omega, hfv_rng.1, hfv_rng.2, by rw [hstep]; exact hf0 ▸ hm_f⟩
          rw [hstep] at hne
          intro heq; exact hne (add_right_cancel heq).symm
        · have hua : u = (a i : Int) := by omega
          subst hua
          have hf0 : fold_i i (a i : Int) = (a i : Int) := by dsimp only [fold_i]; omega
          have hr0 : rot_i i (a i : Int) = 0 := by
            dsimp only [rot_i]
            have hnot : ¬((a i : Int) < (a i : Int)) := by omega
            simp only [hnot, ↓reduceIte]
          have hr1 : rot_i i ((a i : Int) + 1) = e := by
            dsimp only [rot_i]
            have hpos : (a i : Int) < (a i : Int) + 1 := by omega
            simp only [hpos, ↓reduceIte]
          rw [hf0, hr0, hr1]
          by_cases he0 : e = 0
          · have ha1 : 1 ≤ a i := by have := hd_pos i; omega
            have hf1 : fold_i i ((a i : Int) + 1) = (a i : Int) - 1 := by dsimp only [fold_i]; omega
            rw [hf1, he0]
            have hstep : (a i : Int) - 1 + 1 = (a i : Int) := by omega
            have hne := (hbank i ((a i : Int) - 1) (fold_i i v)
              ⟨by omega, by omega, hfv_rng.1, hfv_rng.2, hf1 ▸ hm_f1⟩).1
              ⟨by omega, by omega, hfv_rng.1, hfv_rng.2, by rw [hstep]; exact hf0 ▸ hm_f⟩
            rw [hstep] at hne
            intro heq; exact hne (add_right_cancel heq).symm
          · have he1 : e = 1 := by omega
            have hf1 : fold_i i ((a i : Int) + 1) = (a i : Int) := by dsimp only [fold_i]; omega
            rw [hf1, he1]
            intro heq
            have hcancel := add_left_cancel heq
            have hv := congrArg Fin.val hcancel
            simp only [Fin.val_ofNat] at hv
            omega
    · intro hv1 hmv1
      have hm_f1 : mesh (fold_i i u) (fold_i i (v + 1)) := (hmesh_fold i u (v + 1)).mpr hmv1
      dsimp only [winG]
      by_cases hlt : v + 1 ≤ (a i : Int)
      · have hf0 : fold_i i v = v := by dsimp only [fold_i]; omega
        have hf1 : fold_i i (v + 1) = v + 1 := by dsimp only [fold_i]; omega
        have hr0 : rot_i i v = 0 := by
          dsimp only [rot_i]
          have hnot : ¬((a i : Int) < v) := by omega
          simp only [hnot, ↓reduceIte]
        have hr1 : rot_i i (v + 1) = 0 := by
          dsimp only [rot_i]
          have hnot : ¬((a i : Int) < v + 1) := by omega
          simp only [hnot, ↓reduceIte]
        rw [hf0, hf1, hr0, hr1]
        have hne := (hbank i (fold_i i u) v ⟨hfu_rng.1, hfu_rng.2, hv0, by omega, hf0 ▸ hm_f⟩).2
          ⟨hfu_rng.1, hfu_rng.2, by omega, hlt, hf1 ▸ hm_f1⟩
        intro heq; exact hne (add_right_cancel heq)
      · by_cases hgt : (a i : Int) < v
        · have hf0 : fold_i i v = (d i : Int) - v := by dsimp only [fold_i]; omega
          have hf1 : fold_i i (v + 1) = (d i : Int) - v - 1 := by dsimp only [fold_i]; omega
          have hr0 : rot_i i v = e := by dsimp only [rot_i]; simp only [hgt, ↓reduceIte]
          have hr1 : rot_i i (v + 1) = e := by
            dsimp only [rot_i]
            have hpos : (a i : Int) < v + 1 := by omega
            simp only [hpos, ↓reduceIte]
          rw [hf0, hf1, hr0, hr1]
          have hstep : (d i : Int) - v - 1 + 1 = (d i : Int) - v := by omega
          have hne := (hbank i (fold_i i u) ((d i : Int) - v - 1)
            ⟨hfu_rng.1, hfu_rng.2, by omega, by omega, hf1 ▸ hm_f1⟩).2
            ⟨hfu_rng.1, hfu_rng.2, by omega, by omega, by rw [hstep]; exact hf0 ▸ hm_f⟩
          rw [hstep] at hne
          intro heq; exact hne (add_right_cancel heq).symm
        · have hva : v = (a i : Int) := by omega
          subst hva
          have hf0 : fold_i i (a i : Int) = (a i : Int) := by dsimp only [fold_i]; omega
          have hr0 : rot_i i (a i : Int) = 0 := by
            dsimp only [rot_i]
            have hnot : ¬((a i : Int) < (a i : Int)) := by omega
            simp only [hnot, ↓reduceIte]
          have hr1 : rot_i i ((a i : Int) + 1) = e := by
            dsimp only [rot_i]
            have hpos : (a i : Int) < (a i : Int) + 1 := by omega
            simp only [hpos, ↓reduceIte]
          rw [hf0, hr0, hr1]
          by_cases he0 : e = 0
          · have ha1 : 1 ≤ a i := by have := hd_pos i; omega
            have hf1 : fold_i i ((a i : Int) + 1) = (a i : Int) - 1 := by dsimp only [fold_i]; omega
            rw [hf1, he0]
            have hstep : (a i : Int) - 1 + 1 = (a i : Int) := by omega
            have hne := (hbank i (fold_i i u) ((a i : Int) - 1)
              ⟨hfu_rng.1, hfu_rng.2, by omega, by omega, hf1 ▸ hm_f1⟩).2
              ⟨hfu_rng.1, hfu_rng.2, by omega, by omega, by rw [hstep]; exact hf0 ▸ hm_f⟩
            rw [hstep] at hne
            intro heq; exact hne (add_right_cancel heq).symm
          · have he1 : e = 1 := by omega
            have hf1 : fold_i i ((a i : Int) + 1) = (a i : Int) := by dsimp only [fold_i]; omega
            rw [hf1, he1]
            intro heq
            have hcancel := add_left_cancel heq
            have hv := congrArg Fin.val hcancel
            simp only [Fin.val_ofNat] at hv
            omega
  let p0_i : Fin k → Int := fun i => (loc i 0 0).1 + (loc i 0 0).2
  let z0_i : Fin k → Int := fun i => startVal (bank i 0 0) (p0_i i)
  let ZB : Fin k → Nat → Int := fun i => lift1D (fun t => bank i (t : Int) 0) (z0_i i)
  let ZL : Fin k → Nat → Int := fun i => lift1D (fun t => bank i 0 (t : Int)) (z0_i i)
  let B_i : Fin k → Int → Int := fun i => foldH (a i) e (ZB i)
  let L_i : Fin k → Int → Int := fun i => foldH (a i) e (ZL i)
  let g_i : Fin k → Int × Int → Int := fun i q => bdyH (d i) e (B_i i) (L_i i) q.1 q.2
  have hZB_ink : ∀ i t, t ≤ a i → ink (ZB i t) = bank i (t : Int) 0 := by
    intro i t ht
    refine lift1D_ink (fun s => bank i (s : Int) 0) (z0_i i) (a i)
      (startVal_spec (bank i 0 0) (p0_i i)).1 ?_ t ht
    intro s hs
    have hstep := (hbank i (s : Int) 0 ⟨by omega, by omega, by omega, by omega, hmesh_zero_v (s : Int)⟩).1
      ⟨by omega, by omega, by omega, by omega, hmesh_zero_v ((s : Int) + 1)⟩
    push_cast
    exact hstep
  have hZL_ink : ∀ i t, t ≤ a i → ink (ZL i t) = bank i 0 (t : Int) := by
    intro i t ht
    refine lift1D_ink (fun s => bank i 0 (s : Int)) (z0_i i) (a i)
      (startVal_spec (bank i 0 0) (p0_i i)).1 ?_ t ht
    intro s hs
    have hstep := (hbank i 0 (s : Int) ⟨by omega, by omega, by omega, by omega, hmesh_zero_u (s : Int)⟩).2
      ⟨by omega, by omega, by omega, by omega, hmesh_zero_u ((s : Int) + 1)⟩
    push_cast
    exact hstep
  have hB0 : ∀ i, B_i i 0 = z0_i i := fun i => foldH_zero (a i) e (ZB i)
  have hL0 : ∀ i, L_i i 0 = z0_i i := fun i => foldH_zero (a i) e (ZL i)
  have hBd : ∀ i, B_i i (d i : Int) = z0_i i + (e : Int) := fun i => foldH_d (a i) e (ZB i) he_le1 (hd_pos i)
  have hLd : ∀ i, L_i i (d i : Int) = z0_i i + (e : Int) := fun i => foldH_d (a i) e (ZL i) he_le1 (hd_pos i)
  have hB_lip : ∀ i u1 u2, 0 ≤ u1 ∧ u1 ≤ (d i : Int) → 0 ≤ u2 ∧ u2 ≤ (d i : Int) →
      |B_i i u1 - B_i i u2| ≤ |u1 - u2| := fun i u1 u2 h1 h2 =>
    foldH_lip (a i) e (ZB i) he_le1 (hd_pos i) (lift1D_step _ _) u1 u2 h1 h2
  have hL_lip : ∀ i v1 v2, 0 ≤ v1 ∧ v1 ≤ (d i : Int) → 0 ≤ v2 ∧ v2 ≤ (d i : Int) →
      |L_i i v1 - L_i i v2| ≤ |v1 - v2| := fun i v1 v2 h1 h2 =>
    foldH_lip (a i) e (ZL i) he_le1 (hd_pos i) (lift1D_step _ _) v1 v2 h1 h2
  have hg_lip : ∀ i, ∀ p1 ∈ bdy (d i), ∀ p2 ∈ bdy (d i),
      |g_i i p1 - g_i i p2| ≤ |p1.1 - p2.1| + |p1.2 - p2.2| := by
    intro i p1 hp1 p2 hp2
    have hdi := hd_def i
    exact bdyH_lip (d i) e (B_i i) (L_i i) (hd_pos i) (by omega)
      (by rw [hB0, hL0]) (by rw [hBd, hL0]) (by rw [hLd, hL0]) (hB_lip i) (hL_lip i) p1 p2 hp1 hp2
  have hg_parity : ∀ i, ∀ q ∈ bdy (d i), g_i i q % 2 = (z0_i i + q.1 + q.2) % 2 := by
    intro i q hq
    have hdi := hd_def i
    obtain ⟨hbot, htop, hleft, hright⟩ := bdyH_sides (d i) e (B_i i) (L_i i) (hd_pos i)
      (by rw [hB0, hL0]) (by rw [hBd, hL0]) (by rw [hLd, hL0])
    obtain ⟨hq1, hq2, hq3, hq4, hqs⟩ := (mem_bdy_iff (d i) q).mp hq
    have hBp : B_i i q.1 % 2 = (z0_i i + q.1) % 2 :=
      foldH_parity (a i) e (ZB i) he_le1 (hd_pos i) (lift1D_step _ _) q.1 ⟨hq1, hq2⟩
    have hLp : L_i i q.2 % 2 = (z0_i i + q.2) % 2 :=
      foldH_parity (a i) e (ZL i) he_le1 (hd_pos i) (lift1D_step _ _) q.2 ⟨hq3, hq4⟩
    have hd_par : (d i : Int) % 2 = (e : Int) % 2 := by omega
    dsimp only [g_i]
    rcases hqs with hL | hR | hB | hT
    · rw [hL, hleft]; omega
    · rw [hR, hright]; omega
    · rw [hB, hbot]; omega
    · rw [hT, htop]; omega
  have hg_bound : ∀ i, ∀ q ∈ bdy (d i),
      -(a i : Int) - 2 ≤ g_i i q ∧ g_i i q ≤ (a i : Int) + 5 := by
    intro i q hq
    obtain ⟨hbot, htop, hleft, hright⟩ := bdyH_sides (d i) e (B_i i) (L_i i) (hd_pos i)
      (by rw [hB0, hL0]) (by rw [hBd, hL0]) (by rw [hLd, hL0])
    obtain ⟨hq1, hq2, hq3, hq4, hqs⟩ := (mem_bdy_iff (d i) q).mp hq
    have hBb : z0_i i - (a i : Int) ≤ B_i i q.1 ∧ B_i i q.1 ≤ z0_i i + (a i : Int) + (e : Int) :=
      foldH_bound (a i) e (ZB i) he_le1 (fun t _ => lift1D_bound _ _ t) q.1 ⟨hq1, hq2⟩
    have hLb : z0_i i - (a i : Int) ≤ L_i i q.2 ∧ L_i i q.2 ≤ z0_i i + (a i : Int) + (e : Int) :=
      foldH_bound (a i) e (ZL i) he_le1 (fun t _ => lift1D_bound _ _ t) q.2 ⟨hq3, hq4⟩
    have hz0 := startVal_spec (bank i 0 0) (p0_i i)
    change ink (z0_i i) = bank i 0 0 ∧ z0_i i % 2 = p0_i i % 2 ∧ -2 ≤ z0_i i ∧ z0_i i ≤ 3 at hz0
    dsimp only [g_i]
    rcases hqs with hL | hR | hB | hT
    · rw [hL, hleft]; omega
    · rw [hR, hright]; omega
    · rw [hB, hbot]; omega
    · rw [hT, htop]; omega
  have hg_ink : ∀ i, ∀ q ∈ bdy (d i), ink (g_i i q) = winG i q.1 q.2 := by
    intro i q hq
    have hdi := hd_def i
    obtain ⟨hbot, htop, hleft, hright⟩ := bdyH_sides (d i) e (B_i i) (L_i i) (hd_pos i)
      (by rw [hB0, hL0]) (by rw [hBd, hL0]) (by rw [hLd, hL0])
    obtain ⟨hq1, hq2, hq3, hq4, hqs⟩ := (mem_bdy_iff (d i) q).mp hq
    have hBink : ∀ u, 0 ≤ u ∧ u ≤ (d i : Int) →
        ink (B_i i u) = bank i (fold_i i u) 0 + Fin.ofNat 3 (rot_i i u) := by
      intro u hu
      dsimp only [B_i, foldH, fold_i, rot_i]
      have hfu_nn : 0 ≤ min u ((d i : Int) - u) := by omega
      have hfu_le : (min u ((d i : Int) - u)).toNat ≤ a i := by omega
      have hcast : ((min u ((d i : Int) - u)).toNat : Int) = min u ((d i : Int) - u) := by omega
      split_ifs with hlt
      · rw [ink_add_nat, hZB_ink i _ hfu_le, hcast]
      · rw [add_zero, hZB_ink i _ hfu_le, hcast]; simp
    have hLink : ∀ v, 0 ≤ v ∧ v ≤ (d i : Int) →
        ink (L_i i v) = bank i 0 (fold_i i v) + Fin.ofNat 3 (rot_i i v) := by
      intro v hv
      dsimp only [L_i, foldH, fold_i, rot_i]
      have hfv_nn : 0 ≤ min v ((d i : Int) - v) := by omega
      have hfv_le : (min v ((d i : Int) - v)).toNat ≤ a i := by omega
      have hcast : ((min v ((d i : Int) - v)).toNat : Int) = min v ((d i : Int) - v) := by omega
      split_ifs with hlt
      · rw [ink_add_nat, hZL_ink i _ hfv_le, hcast]
      · rw [add_zero, hZL_ink i _ hfv_le, hcast]; simp
    have hf0 : fold_i i 0 = 0 := by dsimp only [fold_i]; omega
    have hfd : fold_i i (d i : Int) = 0 := by dsimp only [fold_i]; omega
    have hr0 : rot_i i 0 = 0 := by
      dsimp only [rot_i]
      have hnot : ¬((a i : Int) < 0) := by omega
      simp only [hnot, ↓reduceIte]
    have hrd : rot_i i (d i : Int) = e := by
      dsimp only [rot_i]
      split_ifs with hlt
      · rfl
      · have := hd_pos i; omega
    dsimp only [g_i, winG]
    rcases hqs with hL | hR | hB | hT
    · rw [hL, hleft, hLink q.2 ⟨hq3, hq4⟩, hf0, hr0, Nat.zero_add]
    · rw [hR, hright, ink_add_nat, hLink q.2 ⟨hq3, hq4⟩, hfd, hrd, add_assoc]
      congr 1
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat]; omega
    · rw [hB, hbot, hBink q.1 ⟨hq1, hq2⟩, hf0, hr0, Nat.add_zero]
    · rw [hT, htop, ink_add_nat, hBink q.1 ⟨hq1, hq2⟩, hfd, hrd, add_assoc]
      congr 1
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat]; omega
  let H_i : Fin k → Int → Int → Int := fun i x y =>
    let u := coord (ox i) (rx i) x
    let v := coord (oy i) (ry i) y
    min (mcU (d i) (g_i i) u v) (max (mcL (d i) (g_i i) u v) ((x + y) % 2))
  have hpar_coord : ∀ i x y, (z0_i i + coord (ox i) (rx i) x + coord (oy i) (ry i) y) % 2 = (x + y) % 2 := by
    intro i x y
    have hz0 : z0_i i % 2 = p0_i i % 2 := (startVal_spec (bank i 0 0) (p0_i i)).2.1
    dsimp only [p0_i, loc, atAxis, coord] at hz0 ⊢
    cases hrx : rx i <;> cases hry : ry i <;> rw [hrx, hry] at hz0 <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, sub_zero] at hz0 ⊢ <;> omega
  have hHi_step : ∀ i x y, |H_i i (x + 1) y - H_i i x y| = 1 ∧ |H_i i x (y + 1) - H_i i x y| = 1 := by
    intro i x y
    constructor
    · refine clamp_step_eq_one _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · refine mcU_step_le (d i) (g_i i) _ _ _ _ ?_
        rw [hcoord_dist, hcoord_dist]; simp only [abs_eq_max_neg]; omega
      · refine mcL_step_le (d i) (g_i i) _ _ _ _ ?_
        rw [hcoord_dist, hcoord_dist]; simp only [abs_eq_max_neg]; omega
      · simp only [abs_eq_max_neg]; omega
      · constructor
        · rw [mcU_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
        · rw [mcL_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
      · constructor
        · rw [mcU_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
        · rw [mcL_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
      · omega
    · refine clamp_step_eq_one _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · refine mcU_step_le (d i) (g_i i) _ _ _ _ ?_
        rw [hcoord_dist, hcoord_dist]; simp only [abs_eq_max_neg]; omega
      · refine mcL_step_le (d i) (g_i i) _ _ _ _ ?_
        rw [hcoord_dist, hcoord_dist]; simp only [abs_eq_max_neg]; omega
      · simp only [abs_eq_max_neg]; omega
      · constructor
        · rw [mcU_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
        · rw [mcL_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
      · constructor
        · rw [mcU_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
        · rw [mcL_parity (d i) (g_i i) (z0_i i) (hg_parity i), hpar_coord]; omega
      · omega
  have hHi_on_bdy : ∀ i x y, (coord (ox i) (rx i) x, coord (oy i) (ry i) y) ∈ bdy (d i) →
      H_i i x y = g_i i (coord (ox i) (rx i) x, coord (oy i) (ry i) y) := by
    intro i x y hmem
    dsimp only [H_i]
    rw [mcU_on_bdy (d i) (g_i i) (hg_lip i) _ hmem, mcL_on_bdy (d i) (g_i i) (hg_lip i) _ hmem]
    omega
  let strictCollar : Fin k → Int → Int → Prop := fun i =>
    square i (-(radius i : Int) + 1) ((d i : Int) + (radius i : Int) - 1)
  have hHi_outside : ∀ i x y, ¬strictCollar i x y → H_i i x y = (x + y) % 2 := by
    intro i x y hnot
    dsimp only [H_i]
    have hrad := hrad_def i
    have hfar : coord (ox i) (rx i) x ≤ -(radius i : Int) ∨ (d i : Int) + (radius i : Int) ≤ coord (ox i) (rx i) x ∨
        coord (oy i) (ry i) y ≤ -(radius i : Int) ∨ (d i : Int) + (radius i : Int) ≤ coord (oy i) (ry i) y := by
      dsimp only [strictCollar, square] at hnot
      omega
    have hU : (x + y) % 2 ≤ mcU (d i) (g_i i) (coord (ox i) (rx i) x) (coord (oy i) (ry i) y) := by
      refine Finset.le_inf' (bdy_nonempty (d i)) _ fun q hq => ?_
      obtain ⟨hq1, hq2, hq3, hq4, _⟩ := (mem_bdy_iff (d i) q).mp hq
      have hgb := hg_bound i q hq
      simp only [abs_eq_max_neg]
      rcases hfar with h1 | h2 | h3 | h4 <;> omega
    have hL : mcL (d i) (g_i i) (coord (ox i) (rx i) x) (coord (oy i) (ry i) y) ≤ (x + y) % 2 := by
      refine Finset.sup'_le (bdy_nonempty (d i)) _ fun q hq => ?_
      obtain ⟨hq1, hq2, hq3, hq4, _⟩ := (mem_bdy_iff (d i) q).mp hq
      have hgb := hg_bound i q hq
      simp only [abs_eq_max_neg]
      rcases hfar with h1 | h2 | h3 | h4 <;> omega
    omega
  let H : Int → Int → Int := fun x y =>
    (x + y) % 2 + ∑ i : Fin k, (H_i i x y - (x + y) % 2)
  have hH_collar : ∀ i x y, collar i x y → H x y = H_i i x y := by
    intro i x y hci
    dsimp only [H]
    rw [Finset.sum_eq_single i]
    · omega
    · intro j _ hji
      have hnc : ¬collar j x y := hdisj i j hji.symm x y hci
      have hns : ¬strictCollar j x y := fun hs => hnc ⟨by omega, by omega, by omega, by omega⟩
      rw [hHi_outside j x y hns, sub_self]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  have hH_outside : ∀ x y, (∀ i, ¬strictCollar i x y) → H x y = (x + y) % 2 := by
    intro x y hno
    dsimp only [H]
    have hz : ∑ i : Fin k, (H_i i x y - (x + y) % 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hHi_outside i x y (hno i), sub_self]
    omega
  have hstrict_adj : ∀ i x1 y1 x2 y2, |x1 - x2| + |y1 - y2| = 1 →
      strictCollar i x1 y1 → collar i x1 y1 ∧ collar i x2 y2 := by
    intro i x1 y1 x2 y2 hadj hs
    have hx := hcoord_dist (ox i) (rx i) x1 x2
    have hy := hcoord_dist (oy i) (ry i) y1 y2
    simp only [abs_eq_max_neg] at hadj hx hy
    dsimp only [strictCollar, collar, square] at hs ⊢
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  have hH_step : ∀ x y, |H (x + 1) y - H x y| = 1 ∧ |H x (y + 1) - H x y| = 1 := by
    intro x y
    constructor
    · by_cases h1 : ∃ i, strictCollar i x y
      · obtain ⟨i, hi⟩ := h1
        obtain ⟨hc1, hc2⟩ := hstrict_adj i x y (x + 1) y (by simp only [abs_eq_max_neg]; omega) hi
        rw [hH_collar i (x + 1) y hc2, hH_collar i x y hc1]
        exact (hHi_step i x y).1
      · by_cases h2 : ∃ i, strictCollar i (x + 1) y
        · obtain ⟨i, hi⟩ := h2
          obtain ⟨hc2, hc1⟩ := hstrict_adj i (x + 1) y x y (by simp only [abs_eq_max_neg]; omega) hi
          rw [hH_collar i (x + 1) y hc2, hH_collar i x y hc1]
          exact (hHi_step i x y).1
        · push Not at h1 h2
          rw [hH_outside (x + 1) y h2, hH_outside x y h1]
          simp only [abs_eq_max_neg]; omega
    · by_cases h1 : ∃ i, strictCollar i x y
      · obtain ⟨i, hi⟩ := h1
        obtain ⟨hc1, hc2⟩ := hstrict_adj i x y x (y + 1) (by simp only [abs_eq_max_neg]; omega) hi
        rw [hH_collar i x (y + 1) hc2, hH_collar i x y hc1]
        exact (hHi_step i x y).2
      · by_cases h2 : ∃ i, strictCollar i x (y + 1)
        · obtain ⟨i, hi⟩ := h2
          obtain ⟨hc2, hc1⟩ := hstrict_adj i x (y + 1) x y (by simp only [abs_eq_max_neg]; omega) hi
          rw [hH_collar i x (y + 1) hc2, hH_collar i x y hc1]
          exact (hHi_step i x y).2
        · push Not at h1 h2
          rw [hH_outside x (y + 1) h2, hH_outside x y h1]
          simp only [abs_eq_max_neg]; omega
  let f : C := fun x y =>
    if hex : ∃ i : Fin k, square i 0 (d i : Int) x y then
      let i := Classical.choose hex
      winG i (coord (ox i) (rx i) x) (coord (oy i) (ry i) y)
    else
      ink (H x y)
  have hsq_sub_collar : ∀ i x y, square i 0 (d i : Int) x y → collar i x y := by
    intro i x y hs
    dsimp only [collar, square] at hs ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hf_win : ∀ i x y, square i 0 (d i : Int) x y →
      f x y = winG i (coord (ox i) (rx i) x) (coord (oy i) (ry i) y) := by
    intro i x y hsq
    dsimp only [f]
    have hex : ∃ j : Fin k, square j 0 (d j : Int) x y := ⟨i, hsq⟩
    simp only [hex, ↓reduceDIte]
    have hj := Classical.choose_spec hex
    have hij : Classical.choose hex = i := by
      by_contra hne
      exact hdisj _ _ hne x y (hsq_sub_collar _ x y hj) (hsq_sub_collar i x y hsq)
    rw [hij]
  have hf_ext : ∀ x y, (∀ i, ¬square i 1 ((d i : Int) - 1) x y) → f x y = ink (H x y) := by
    intro x y hnot
    by_cases hex : ∃ i : Fin k, square i 0 (d i : Int) x y
    · obtain ⟨i, hsq⟩ := hex
      rw [hf_win i x y hsq]
      have hni := hnot i
      have hmem : (coord (ox i) (rx i) x, coord (oy i) (ry i) y) ∈ bdy (d i) := by
        rw [mem_bdy_iff]
        dsimp only [square] at hsq hni
        exact ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2, by omega⟩
      rw [hH_collar i x y (hsq_sub_collar i x y hsq), hHi_on_bdy i x y hmem, hg_ink i _ hmem]
    · dsimp only [f]
      simp only [hex, ↓reduceDIte]
  have hf_proper_adj : ∀ x1 y1 x2 y2, |x1 - x2| + |y1 - y2| = 1 →
      mesh x1 y1 → mesh x2 y2 → f x1 y1 ≠ f x2 y2 := by
    intro x1 y1 x2 y2 hadj hm1 hm2
    have hpair_win : ∀ i, square i 0 (d i : Int) x1 y1 → square i 0 (d i : Int) x2 y2 → f x1 y1 ≠ f x2 y2 := by
      intro i hs1 hs2
      rw [hf_win i x1 y1 hs1, hf_win i x2 y2 hs2]
      set u1 := coord (ox i) (rx i) x1
      set v1 := coord (oy i) (ry i) y1
      set u2 := coord (ox i) (rx i) x2
      set v2 := coord (oy i) (ry i) y2
      have hdu : |u1 - u2| = |x1 - x2| := hcoord_dist (ox i) (rx i) x1 x2
      have hdv : |v1 - v2| = |y1 - y2| := hcoord_dist (oy i) (ry i) y1 y2
      have hm1' : mesh u1 v1 := (hmesh_coord i x1 y1).mpr hm1
      have hm2' : mesh u2 v2 := (hmesh_coord i x2 y2).mpr hm2
      dsimp only [square] at hs1 hs2
      have hcases : (u2 = u1 + 1 ∧ v2 = v1) ∨ (u1 = u2 + 1 ∧ v2 = v1) ∨
          (u2 = u1 ∧ v2 = v1 + 1) ∨ (u2 = u1 ∧ v1 = v2 + 1) := by
        simp only [abs_eq_max_neg] at hadj hdu hdv; omega
      rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact (hwinG_proper i u1 v1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2 hm1').1 (by omega) (by rw [← hu, ← hv]; exact hm2')
      · rw [hu, hv]; exact Ne.symm ((hwinG_proper i u2 v1 hs2.1 hs2.2.1 hs1.2.2.1 hs1.2.2.2 (by rw [← hv]; exact hm2')).1 (by omega) (by rw [← hu]; exact hm1'))
      · rw [hu, hv]; exact (hwinG_proper i u1 v1 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2 hm1').2 (by omega) (by rw [← hu, ← hv]; exact hm2')
      · rw [hu, hv]; exact Ne.symm ((hwinG_proper i u1 v2 hs1.1 hs1.2.1 hs2.2.2.1 hs2.2.2.2 (by rw [← hu]; exact hm2')).2 (by omega) (by rw [← hv]; exact hm1'))
    by_cases h1 : ∃ i, square i 1 ((d i : Int) - 1) x1 y1
    · obtain ⟨i, hi⟩ := h1
      have hdu := hcoord_dist (ox i) (rx i) x1 x2
      have hdv := hcoord_dist (oy i) (ry i) y1 y2
      simp only [abs_eq_max_neg] at hadj hdu hdv
      dsimp only [square] at hi
      exact hpair_win i ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    · by_cases h2 : ∃ i, square i 1 ((d i : Int) - 1) x2 y2
      · obtain ⟨i, hi⟩ := h2
        have hdu := hcoord_dist (ox i) (rx i) x1 x2
        have hdv := hcoord_dist (oy i) (ry i) y1 y2
        simp only [abs_eq_max_neg] at hadj hdu hdv
        dsimp only [square] at hi
        exact hpair_win i ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      · push Not at h1 h2
        rw [hf_ext x1 y1 h1, hf_ext x2 y2 h2]
        have hH1 : |H x1 y1 - H x2 y2| = 1 := by
          have hcases : (x2 = x1 + 1 ∧ y2 = y1) ∨ (x1 = x2 + 1 ∧ y2 = y1) ∨
              (x2 = x1 ∧ y2 = y1 + 1) ∨ (x2 = x1 ∧ y1 = y2 + 1) := by
            simp only [abs_eq_max_neg] at hadj; omega
          rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]; have h := (hH_step x1 y1).1; simp only [abs_eq_max_neg] at h ⊢; omega
          · rw [hx, hy]; have h := (hH_step x2 y1).1; simp only [abs_eq_max_neg] at h ⊢; omega
          · rw [hx, hy]; have h := (hH_step x1 y1).2; simp only [abs_eq_max_neg] at h ⊢; omega
          · rw [hx, hy]; have h := (hH_step x1 y2).2; simp only [abs_eq_max_neg] at h ⊢; omega
        exact ink_ne_of_abs_eq_one (H x1 y1) (H x2 y2) hH1
  refine ⟨f, H, ?_, hH_step, ?_, ?_, ?_⟩
  · intro x y hm
    exact ⟨fun hm1 => hf_proper_adj x y (x + 1) y (by simp only [abs_eq_max_neg]; omega) hm hm1,
           fun hm2 => hf_proper_adj x y x (y + 1) (by simp only [abs_eq_max_neg]; omega) hm hm2⟩
  · intro x y _ hnot
    exact hf_ext x y hnot
  · intro x y _ hnc
    have hns : ∀ i, ¬strictCollar i x y := fun i hs =>
      hnc i ⟨by omega, by omega, by omega, by omega⟩
    have hni : ∀ i, ¬square i 1 ((d i : Int) - 1) x y := fun i hs =>
      hnc i ⟨by omega, by omega, by omega, by omega⟩
    rw [hf_ext x y hni, hH_outside x y hns]
    rfl
  · intro i u v hu0 hud hv0 hvd _
    have hsq : square i 0 (d i : Int) (loc i u v).1 (loc i u v).2 := by
      dsimp only [square, loc]
      rw [hcoord_at, hcoord_at]
      exact ⟨hu0, hud, hv0, hvd⟩
    rw [hf_win i _ _ hsq]
    dsimp only [winG, loc, fold_i, rot_i]
    rw [hcoord_at, hcoord_at]
    convert rfl

end PEqualNP.Outside.L_lib_2181_aux

theorem PEqualNP.Outside.L_lib_2181 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ b l k : Nat, 0 < b → 2 ≤ l →
    let p := b+l
    let mesh := fun (x y : Int) => x % (p : Int) ≤ b ∨ y % (p : Int) ≤ b
    let C := Int → Int → Fin 3
    let proper := fun (T : Int → Int → Prop) (f : C) => ∀ x y, T x y →
      (T (x+1) y → f x y ≠ f (x+1) y) ∧ (T x (y+1) → f x y ≠ f x (y+1))
    let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
    ∀ (h : Fin k → Nat) (ox oy : Fin k → Int) (rx ry : Fin k → Bool),
    let a := fun i => h i*p + b/2
    let e := b % 2
    let d := fun i => 2*a i+e
    let radius := fun i => a i+6
    let atAxis := fun (m : Int) (rev : Bool) (t : Int) =>
      m*(p : Int) + (if rev then (b : Int)-t else t)
    let loc := fun (i : Fin k) (u v : Int) => (atAxis (ox i) (rx i) u, atAxis (oy i) (ry i) v)
    let coord := fun (m : Int) (rev : Bool) (x : Int) =>
      if rev then (b : Int) + m*(p : Int)-x else x-m*(p : Int)
    let square := fun (i : Fin k) (lo hi x y : Int) =>
      lo ≤ coord (ox i) (rx i) x ∧ coord (ox i) (rx i) x ≤ hi ∧
      lo ≤ coord (oy i) (ry i) y ∧ coord (oy i) (ry i) y ≤ hi
    let collar := fun i => square i (-(radius i : Int)) ((d i : Int) + radius i)
    (∀ i j, i ≠ j → ∀ x y, collar i x y → ¬collar j x y) →
    ∀ bank : Fin k → C,
      (∀ i, proper (fun u v => 0 ≤ u ∧ u ≤ a i ∧ 0 ≤ v ∧ v ≤ a i ∧ mesh u v) (bank i)) →
      ∃ (f : C) (H : Int → Int → Int), proper mesh f ∧
        (∀ x y, |H (x+1) y-H x y| = 1 ∧ |H x (y+1)-H x y| = 1) ∧
        (∀ x y, mesh x y → (∀ i, ¬square i 1 ((d i : Int)-1) x y) → f x y = ink (H x y)) ∧
        (∀ x y, mesh x y → (∀ i, ¬collar i x y) → f x y = ink ((x+y) % 2)) ∧
        ∀ i (u v : Int), 0 ≤ u → u ≤ d i → 0 ≤ v → v ≤ d i → mesh u v →
          let fold := fun (t : Int) => min t ((d i : Int)-t)
          let rot := fun (t : Int) => if (a i : Int) < t then e else 0
          f (loc i u v).1 (loc i u v).2 =
            bank i (fold u) (fold v) + Fin.ofNat 3 (rot u + rot v) :=
  PEqualNP.Outside.L_lib_2181_aux.proved
