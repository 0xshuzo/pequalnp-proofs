import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_879

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! Arithmetic of pair positions -/

def E (m : ℕ) : ℕ := m * (m - 1) / 2

theorem E_succ (m : ℕ) : E (m + 1) = E m + m := Nat.triangle_succ m

theorem E_zero : E 0 = 0 := rfl

theorem E_mono {a b : ℕ} (h : a ≤ b) : E a ≤ E b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [E_succ]; omega

theorem two_E (u : ℕ) : 2 * E (u + 1) = (u + 1) * u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [E_succ]; nlinarith [ih]

theorem E_add (n q : ℕ) : E (n + q) = E n + (E q + q * n) := by
  induction q with
  | zero => simp [E_zero]
  | succ q ih => rw [← Nat.add_assoc, E_succ, E_succ, ih]; ring

theorem edge_lt (i j w : ℕ) (hij : i < j) : E j + i < E w ↔ j < w := by
  constructor
  · intro h
    by_contra hc
    have := E_mono (show w ≤ j by omega)
    omega
  · intro h
    have := E_mono (show j + 1 ≤ w by omega)
    rw [E_succ] at this
    omega

theorem pair_inj (i j i' j' : ℕ) (hi : i < j) (hi' : i' < j') (h : E j + i = E j' + i') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := E_mono (show j + 1 ≤ j' by omega)
    rw [E_succ] at this
    omega
  · subst hj
    omega
  · have := E_mono (show j' + 1 ≤ j by omega)
    rw [E_succ] at this
    omega

/-! The Turan number -/

def Tur (s t : ℕ) : ℕ := (t ^ 2 - (t % s) ^ 2) * (s - 1) / (2 * s) + (t % s).choose 2

theorem Tur_eq (u d ρ : ℕ) (hρ : ρ < u + 1) :
    Tur (u + 1) ((u + 1) * d + ρ) = d * d * E (u + 1) + ρ * d * u + E ρ := by
  have hmod : ((u + 1) * d + ρ) % (u + 1) = ρ := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
  unfold Tur
  rw [hmod, Nat.choose_two_right, Nat.add_sub_cancel]
  have h1 : ((u + 1) * d + ρ) ^ 2 - ρ ^ 2 = (u + 1) * (d * ((u + 1) * d + 2 * ρ)) := by
    apply Nat.sub_eq_of_eq_add
    ring
  have h2 : (u + 1) * (d * ((u + 1) * d + 2 * ρ)) * u
      = (u + 1) * (2 * (d * d * E (u + 1) + ρ * d * u)) := by
    have h := two_E u
    calc (u + 1) * (d * ((u + 1) * d + 2 * ρ)) * u
        = (u + 1) * (d * d * ((u + 1) * u) + 2 * (ρ * d * u)) := by ring
      _ = (u + 1) * (2 * (d * d * E (u + 1) + ρ * d * u)) := by rw [← h]; ring
  rw [h1, h2, Nat.mul_comm 2 (u + 1), Nat.mul_div_mul_left _ _ (Nat.succ_pos u),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

theorem Tur_step (u t : ℕ) : Tur (u + 1) (t + 1) ≤ Tur (u + 1) t + (t - t / (u + 1)) := by
  obtain ⟨d, ρ, hρ, rfl⟩ : ∃ d ρ, ρ < u + 1 ∧ t = (u + 1) * d + ρ :=
    ⟨t / (u + 1), t % (u + 1), Nat.mod_lt _ (Nat.succ_pos u), (Nat.div_add_mod t (u + 1)).symm⟩
  have hdiv : ((u + 1) * d + ρ) / (u + 1) = d := by
    rw [Nat.mul_add_div (Nat.succ_pos u), Nat.div_eq_of_lt hρ, Nat.add_zero]
  rw [hdiv, Tur_eq u d ρ hρ]
  have hexp : (u + 1) * d = u * d + d := by ring
  have hsub : (u + 1) * d + ρ - d = u * d + ρ := by
    rw [hexp]
    omega
  rw [hsub]
  rcases Nat.lt_or_ge (ρ + 1) (u + 1) with h | h
  · rw [show (u + 1) * d + ρ + 1 = (u + 1) * d + (ρ + 1) by ring, Tur_eq u d (ρ + 1) h, E_succ ρ]
    have h5 : (ρ + 1) * d * u = ρ * d * u + u * d := by ring
    rw [h5]
    omega
  · have hρu : ρ = u := by omega
    rw [hρu]
    rw [show (u + 1) * d + u + 1 = (u + 1) * (d + 1) + 0 by ring,
      Tur_eq u (d + 1) 0 (Nat.succ_pos u)]
    have h1 := two_E u
    have h2 := E_succ u
    have h3 : (d + 1) * (d + 1) * E (u + 1)
        = d * d * E (u + 1) + d * (2 * E (u + 1)) + E (u + 1) := by ring
    have h4 : d * ((u + 1) * u) = u * d * u + u * d := by ring
    rw [h3, h1, h4, E_zero]
    omega

/-! The pad: all pairs of pad vertices with different residues -/

def Pall (m s : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => Pall m s t ∪
      ((Finset.range t).filter (fun i => ¬ i ≡ t [MOD s])).image (fun i => E (m + t) + (m + i))

theorem Pall_mem (m s : ℕ) : ∀ t p, p ∈ Pall m s t →
    ∃ i j, i < j ∧ j < t ∧ i % s ≠ j % s ∧ p = E (m + j) + (m + i) := by
  intro t
  induction t with
  | zero =>
    intro p hp
    simp [Pall] at hp
  | succ t ih =>
    intro p hp
    simp only [Pall, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with hp | ⟨i, ⟨hi, hne⟩, rfl⟩
    · obtain ⟨i, j, h1, h2, h3, h4⟩ := ih p hp
      exact ⟨i, j, h1, by omega, h3, h4⟩
    · exact ⟨i, t, hi, by omega, hne, rfl⟩

theorem Pall_lt (m s t p : ℕ) (hp : p ∈ Pall m s t) : p < E (m + t) := by
  obtain ⟨i, j, h1, h2, _, rfl⟩ := Pall_mem m s t p hp
  have := E_mono (show m + j + 1 ≤ m + t by omega)
  rw [E_succ] at this
  omega

theorem Pall_card (m u : ℕ) : ∀ t, Tur (u + 1) t ≤ (Pall m (u + 1) t).card := by
  intro t
  induction t with
  | zero => simp [Tur]
  | succ t ih =>
    have hdisj : Disjoint (Pall m (u + 1) t)
        (((Finset.range t).filter (fun i => ¬ i ≡ t [MOD u + 1])).image
          (fun i => E (m + t) + (m + i))) := by
      rw [Finset.disjoint_left]
      intro p hp hp2
      have := Pall_lt m (u + 1) t p hp
      simp only [Finset.mem_image] at hp2
      obtain ⟨i, _, rfl⟩ := hp2
      omega
    have hinj : Function.Injective (fun i => E (m + t) + (m + i)) := by
      intro a b h
      simp only at h
      omega
    have hcnt : ((Finset.range t).filter (fun i => ¬ i ≡ t [MOD u + 1])).card
        = t - t / (u + 1) := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range t)
        (fun i => i ≡ t [MOD u + 1])
      have h2 : ((Finset.range t).filter (fun i => i ≡ t [MOD u + 1])).card = t / (u + 1) := by
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card t (Nat.succ_pos u) t]
        simp
      rw [Finset.card_range] at h1
      omega
    show Tur (u + 1) (t + 1) ≤ (Pall m (u + 1) t ∪ _).card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, hcnt]
    have := Tur_step u t
    omega

theorem exists_P (n q k v a : ℕ) (hv : n + q ≤ v) (ha1 : E q + q * n ≤ a)
    (ha2 : a ≤ E q + q * n + Tur (q + k - 2 + 1) (v - n - q)) :
    ∃ P : Finset ℕ, P.card + (E q + q * n) = a ∧ (∀ p ∈ P, E (n + q) ≤ p ∧ p < E v) ∧
      ∀ i j, i < j → E j + i ∈ P →
        n + q ≤ i ∧ (i - (n + q)) % (q + k - 2 + 1) ≠ (j - (n + q)) % (q + k - 2 + 1) := by
  have hc := Pall_card (n + q) (q + k - 2) (v - n - q)
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq
    (show a - (E q + q * n) ≤ (Pall (n + q) (q + k - 2 + 1) (v - n - q)).card by omega)
  refine ⟨P, by omega, ?_, ?_⟩
  · intro p hp
    have hlt := Pall_lt _ _ _ p (hP hp)
    obtain ⟨i, j, h1, h2, _, rfl⟩ := Pall_mem _ _ _ p (hP hp)
    rw [show n + q + (v - n - q) = v by omega] at hlt
    have := E_mono (show n + q ≤ n + q + j by omega)
    exact ⟨by omega, hlt⟩
  · intro i j hij hp
    obtain ⟨i', j', h1, h2, h3, h4⟩ := Pall_mem _ _ _ _ (hP hp)
    obtain ⟨rfl, rfl⟩ := pair_inj i j (n + q + i') (n + q + j') hij (by omega) h4
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact h3

/-! The padded graph and its number of edges -/

def Xn (n q : ℕ) (P : Finset ℕ) (yl : List Bool) (p : ℕ) : Bool :=
  if p < E n then yl.getD p false else if p < E (n + q) then true else decide (p ∈ P)

theorem getD_ofFn (N : ℕ) (f : ℕ → Bool) (p : ℕ) (hp : p < N) :
    (List.ofFn (fun e : Fin N => f e)).getD p false = f p := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hp), List.getElem_ofFn]

theorem count_bounds (n q v a w : ℕ) (P : Finset ℕ) (yl : List Bool) (hv : n + q ≤ v)
    (hw : E n ≤ w) (hPc : P.card + (E q + q * n) = a)
    (hP : ∀ p ∈ P, E (n + q) ≤ p ∧ p < E v) :
    a ≤ (Finset.univ.filter (fun e : Fin (E v) => Xn n q P yl e = true)).card ∧
    (Finset.univ.filter (fun e : Fin (E v) => Xn n q P yl e = true)).card ≤ a + w := by
  have hcard : (Finset.univ.filter (fun e : Fin (E v) => Xn n q P yl e = true)).card =
      ((Finset.range (E v)).filter (fun p => Xn n q P yl p = true)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun p => if Xn n q P yl p = true then 1 else 0) (E v)
  have hEq := E_add n q
  have hEv : E (n + q) ≤ E v := E_mono hv
  have hset : (Finset.range (E v)).filter (fun p => Xn n q P yl p = true) =
      ((Finset.range (E n)).filter (fun p => yl.getD p false = true)) ∪
        (Finset.Ico (E n) (E (n + q)) ∪ P) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    unfold Xn
    by_cases h1 : p < E n
    · rw [if_pos h1]
      constructor
      · rintro ⟨_, h⟩
        exact Or.inl ⟨h1, h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | h)
        · exact ⟨by omega, h⟩
        · omega
        · have := hP p h
          omega
    · rw [if_neg h1]
      by_cases h2 : p < E (n + q)
      · rw [if_pos h2]
        constructor
        · intro _
          exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · intro _
          exact ⟨by omega, rfl⟩
      · rw [if_neg h2]
        constructor
        · rintro ⟨_, h⟩
          exact Or.inr (Or.inr (of_decide_eq_true h))
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | h)
          · omega
          · omega
          · exact ⟨(hP p h).2, decide_eq_true h⟩
  have hd1 : Disjoint ((Finset.range (E n)).filter (fun p => yl.getD p false = true))
      (Finset.Ico (E n) (E (n + q)) ∪ P) := by
    rw [Finset.disjoint_left]
    intro p hp hp2
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_union, Finset.mem_Ico] at hp2
    rcases hp2 with h | h
    · omega
    · have := hP p h
      omega
  have hd2 : Disjoint (Finset.Ico (E n) (E (n + q))) P := by
    rw [Finset.disjoint_left]
    intro p hp hp2
    rw [Finset.mem_Ico] at hp
    have := hP p hp2
    omega
  have hA := Finset.card_filter_le (Finset.range (E n)) (fun p => yl.getD p false = true)
  rw [Finset.card_range] at hA
  rw [hcard, hset, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Nat.card_Ico]
  omega

/-! Cliques -/

theorem fin_nat (v c : ℕ) (R : ℕ → ℕ → Prop) :
    (∃ S : Finset (Fin v), S.card = c ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → R i j) ↔
    (∃ S : Finset ℕ, (∀ i ∈ S, i < v) ∧ S.card = c ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → R i j) := by
  constructor
  · rintro ⟨S, hc, hS⟩
    refine ⟨S.map Fin.valEmbedding, ?_, by rw [Finset.card_map]; exact hc, ?_⟩
    · intro i hi
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi
      obtain ⟨a, _, rfl⟩ := hi
      exact a.isLt
    · intro i hi j hj hij
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, rfl⟩ := hj
      exact hS a ha b hb hij
  · rintro ⟨S, hlt, hc, hS⟩
    refine ⟨S.attachFin hlt, by rw [Finset.card_attachFin]; exact hc, ?_⟩
    intro i hi j hj hij
    rw [Finset.mem_attachFin] at hi hj
    exact hS _ hi _ hj hij

theorem clique_iff (n q k v u : ℕ) (hu : q + k = u + 2) (hv : n + q ≤ v)
    (X Y : ℕ → ℕ → Prop)
    (h1 : ∀ i j, i < j → j < n → (X i j ↔ Y i j))
    (h2 : ∀ i j, i < j → n ≤ j → j < n + q → X i j)
    (h3 : ∀ i j, i < j → n + q ≤ j → X i j →
      n + q ≤ i ∧ (i - (n + q)) % (u + 1) ≠ (j - (n + q)) % (u + 1)) :
    (∃ S : Finset ℕ, (∀ i ∈ S, i < v) ∧ S.card = q + k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → X i j) ↔
    (∃ S : Finset ℕ, (∀ i ∈ S, i < n) ∧ S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → Y i j) := by
  constructor
  · rintro ⟨S, hlt, hc, hS⟩
    by_cases hpad : ∃ j ∈ S, n + q ≤ j
    · exfalso
      obtain ⟨j0, hj0, hj0p⟩ := hpad
      have hall : ∀ i ∈ S, n + q ≤ i := by
        intro i hi
        rcases Nat.lt_or_ge i j0 with h | h
        · exact (h3 i j0 h hj0p (hS i hi j0 hj0 h)).1
        · omega
      have hmaps : ∀ i ∈ S, (i - (n + q)) % (u + 1) ∈ Finset.range (u + 1) := by
        intro i _
        exact Finset.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos u))
      obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show (Finset.range (u + 1)).card < S.card by rw [Finset.card_range]; omega) hmaps
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact (h3 a b h (hall b hb) (hS a ha b hb h)).2 heq
      · exact (h3 b a h (hall a ha) (hS b hb a ha h)).2 heq.symm
    · have hall : ∀ i ∈ S, i < n + q := by
        intro i hi
        by_contra hc2
        exact hpad ⟨i, hi, by omega⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i < n)
      have hbig : (S.filter (fun i => ¬ i < n)).card ≤ q := by
        have hsub : S.filter (fun i => ¬ i < n) ⊆ Finset.Ico n (n + q) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_Ico]
          exact ⟨by omega, hall i hi.1⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Ico] at this
        omega
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
        (show k ≤ (S.filter (fun i => i < n)).card by omega)
      refine ⟨T, ?_, hTc, ?_⟩
      · intro i hi
        exact (Finset.mem_filter.1 (hT hi)).2
      · intro i hi j hj hij
        have hi' := Finset.mem_filter.1 (hT hi)
        have hj' := Finset.mem_filter.1 (hT hj)
        exact (h1 i j hij hj'.2).1 (hS i hi'.1 j hj'.1 hij)
  · rintro ⟨T, hlt, hc, hT⟩
    refine ⟨T ∪ Finset.Ico n (n + q), ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_union, Finset.mem_Ico] at hi
      rcases hi with hi | hi
      · have := hlt i hi
        omega
      · omega
    · have hd : Disjoint T (Finset.Ico n (n + q)) := by
        rw [Finset.disjoint_left]
        intro i hi hi2
        rw [Finset.mem_Ico] at hi2
        have := hlt i hi
        omega
      rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, hc]
      omega
    · intro i hi j hj hij
      rw [Finset.mem_union, Finset.mem_Ico] at hi hj
      rcases hj with hj | hj
      · have hjn := hlt j hj
        rcases hi with hi | hi
        · exact (h1 i j hij hjn).2 (hT i hi j hj hij)
        · omega
      · exact h2 i j hij hj.1 hj.2

/-! The circuit transformation -/

def kp (Nn Nv i : ℕ) : Bool := decide (i < Nn ∨ Nv ≤ i)

def rn (Nn Nv i : ℕ) : ℕ := if i < Nn then i else i - Nv + Nn

def tr (Nn Nv : ℕ) (cst : ℕ → Bool) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if (g.inputs.filter (fun i => !kp Nn Nv i)).all cst = true
      then ⟨GateOp.and, (g.inputs.filter (kp Nn Nv)).map (rn Nn Nv)⟩
      else ⟨GateOp.or, []⟩
  | GateOp.or =>
      if (g.inputs.filter (fun i => !kp Nn Nv i)).any cst = true
      then ⟨GateOp.and, []⟩
      else ⟨GateOp.or, (g.inputs.filter (kp Nn Nv)).map (rn Nn Nv)⟩
  | _ => g

theorem tr_mono (Nn Nv : ℕ) (cst : ℕ → Bool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (tr Nn Nv cst g).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (tr Nn Nv cst g).inputs.length ≤ 2 := by
  obtain ⟨op, L⟩ := g
  have hlen : ((L.filter (kp Nn Nv)).map (rn Nn Nv)).length ≤ 2 := by
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) hg.2
  cases op with
  | and =>
    simp only [tr]
    split_ifs
    · exact ⟨Or.inl rfl, hlen⟩
    · exact ⟨Or.inr rfl, Nat.zero_le _⟩
  | or =>
    simp only [tr]
    split_ifs
    · exact ⟨Or.inl rfl, Nat.zero_le _⟩
    · exact ⟨Or.inr rfl, hlen⟩
  | not => exact hg
  | mod m => exact hg
  | maj => exact hg

theorem rd (Nn Nv : ℕ) (cst : ℕ → Bool) (x y G : List Bool) (hle : Nn ≤ Nv)
    (hx : x.length = Nv) (hy : y.length = Nn)
    (h1 : ∀ i, i < Nn → x.getD i false = y.getD i false)
    (h2 : ∀ i, Nn ≤ i → i < Nv → x.getD i false = cst i) (i : ℕ) :
    (x ++ G).getD i false =
      if kp Nn Nv i = true then (y ++ G).getD (rn Nn Nv i) false else cst i := by
  unfold kp rn
  rcases Nat.lt_or_ge i Nn with h | h
  · rw [if_pos (decide_eq_true (Or.inl h)), if_pos h,
      List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    exact h1 i h
  · rcases Nat.lt_or_ge i Nv with h' | h'
    · rw [if_neg (by simp; omega), List.getD_append _ _ _ _ (by omega)]
      exact h2 i h h'
    · rw [if_pos (decide_eq_true (Or.inr h')), if_neg (by omega),
        List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      congr 1
      omega

theorem and_lem (Nn Nv : ℕ) (cst vC vD : ℕ → Bool)
    (hrd : ∀ i, vC i = if kp Nn Nv i = true then vD (rn Nn Nv i) else cst i) (L : List ℕ) :
    (L.map vC).all id = ((L.filter (fun i => !kp Nn Nv i)).all cst &&
      (((L.filter (kp Nn Nv)).map (rn Nn Nv)).map vD).all id) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hrd a
    cases h : kp Nn Nv a
    · rw [h] at ha
      simp [List.filter_cons, h, ih, ha, Bool.and_assoc]
    · rw [h] at ha
      simp [List.filter_cons, h, ih, ha, Bool.and_left_comm]

theorem or_lem (Nn Nv : ℕ) (cst vC vD : ℕ → Bool)
    (hrd : ∀ i, vC i = if kp Nn Nv i = true then vD (rn Nn Nv i) else cst i) (L : List ℕ) :
    (L.map vC).any id = ((L.filter (fun i => !kp Nn Nv i)).any cst ||
      (((L.filter (kp Nn Nv)).map (rn Nn Nv)).map vD).any id) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hrd a
    cases h : kp Nn Nv a
    · rw [h] at ha
      simp [List.filter_cons, h, ih, ha, Bool.or_assoc]
    · rw [h] at ha
      simp [List.filter_cons, h, ih, ha, Bool.or_left_comm]

theorem tr_eval (Nn Nv : ℕ) (cst vC vD : ℕ → Bool)
    (hrd : ∀ i, vC i = if kp Nn Nv i = true then vD (rn Nn Nv i) else cst i) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    (tr Nn Nv cst g).op.eval ((tr Nn Nv cst g).inputs.map vD) = g.op.eval (g.inputs.map vC) := by
  obtain ⟨op, L⟩ := g
  simp only at hg
  rcases hg with rfl | rfl
  · simp only [tr]
    by_cases hc : (L.filter (fun i => !kp Nn Nv i)).all cst = true
    · rw [if_pos hc]
      show (((L.filter (kp Nn Nv)).map (rn Nn Nv)).map vD).all id = (L.map vC).all id
      rw [and_lem Nn Nv cst vC vD hrd L, hc, Bool.true_and]
    · rw [if_neg hc]
      show ([] : List Bool).any id = (L.map vC).all id
      rw [and_lem Nn Nv cst vC vD hrd L, (Bool.not_eq_true _).mp hc]
      rfl
  · simp only [tr]
    by_cases hc : (L.filter (fun i => !kp Nn Nv i)).any cst = true
    · rw [if_pos hc]
      show ([] : List Bool).all id = (L.map vC).any id
      rw [or_lem Nn Nv cst vC vD hrd L, hc]
      rfl
    · rw [if_neg hc]
      show (((L.filter (kp Nn Nv)).map (rn Nn Nv)).map vD).any id = (L.map vC).any id
      rw [or_lem Nn Nv cst vC vD hrd L, (Bool.not_eq_true _).mp hc, Bool.false_or]

theorem sim (Nn Nv : ℕ) (cst : ℕ → Bool) (x y : List Bool) (hle : Nn ≤ Nv)
    (hx : x.length = Nv) (hy : y.length = Nn)
    (h1 : ∀ i, i < Nn → x.getD i false = y.getD i false)
    (h2 : ∀ i, Nn ≤ i → i < Nv → x.getD i false = cst i) (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ G : List Bool, ∃ G' : List Bool, G'.length = G.length + gs.length ∧
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (x ++ G)
        = x ++ G' ∧
      (gs.map (tr Nn Nv cst)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (y ++ G)
        = y ++ G' := by
  induction gs with
  | nil =>
    intro G
    exact ⟨G, rfl, rfl, rfl⟩
  | cons g gs ih =>
    intro G
    have hval := tr_eval Nn Nv cst (fun i => (x ++ G).getD i false)
      (fun i => (y ++ G).getD i false) (rd Nn Nv cst x y G hle hx hy h1 h2) g
      (hm g List.mem_cons_self)
    obtain ⟨G', hl, hC, hD⟩ := ih (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg'))
      (G ++ [g.op.eval (g.inputs.map fun i => (x ++ G).getD i false)])
    refine ⟨G', ?_, ?_, ?_⟩
    · rw [hl, List.length_append, List.length_singleton, List.length_cons]
      omega
    · simp only [List.foldl_cons]
      rw [List.append_assoc]
      exact hC
    · simp only [List.map_cons, List.foldl_cons]
      rw [hval, List.append_assoc]
      exact hD

def Dc (Nn Nv : ℕ) (cst : ℕ → Bool) (C : Circuit) : Circuit :=
  ⟨C.gates.map (tr Nn Nv cst),
    if C.output < Nn then C.output
    else if C.output < Nv then Nn + C.gates.length else C.output - Nv + Nn⟩

theorem eval_D (Nn Nv : ℕ) (cst : ℕ → Bool) (C : Circuit) (x y : List Bool) (hle : Nn ≤ Nv)
    (hx : x.length = Nv) (hy : y.length = Nn)
    (h1 : ∀ i, i < Nn → x.getD i false = y.getD i false)
    (h2 : ∀ i, Nn ≤ i → i < Nv → x.getD i false = cst i)
    (hm : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) :
    (¬ (Nn ≤ C.output ∧ C.output < Nv) → (Dc Nn Nv cst C).eval y = C.eval x) ∧
    (Nn ≤ C.output → C.output < Nv →
      (Dc Nn Nv cst C).eval y = false ∧ C.eval x = cst C.output) := by
  obtain ⟨G', hl, hC, hD⟩ := sim Nn Nv cst x y hle hx hy h1 h2 C.gates hm []
  rw [List.append_nil] at hC hD
  rw [List.length_nil, Nat.zero_add] at hl
  have hr := rd Nn Nv cst x y G' hle hx hy h1 h2 C.output
  have hCe : C.eval x = (x ++ G').getD C.output false := by
    rw [← hC]
    rfl
  have hDe : (Dc Nn Nv cst C).eval y = (y ++ G').getD (Dc Nn Nv cst C).output false := by
    rw [← hD]
    rfl
  have hout : (Dc Nn Nv cst C).output = if C.output < Nn then C.output
      else if C.output < Nv then Nn + C.gates.length else C.output - Nv + Nn := rfl
  rw [hDe, hCe, hout]
  unfold kp rn at hr
  constructor
  · intro hno
    rw [hr, if_pos (decide_eq_true (by omega))]
    rcases Nat.lt_or_ge C.output Nn with h | h
    · rw [if_pos h, if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro ha hb
    constructor
    · rw [if_neg (by omega), if_pos hb]
      exact List.getD_eq_default _ _ (by rw [List.length_append]; omega)
    · rw [hr, if_neg (by simp; omega)]

/-! Assembly -/

theorem all_false (N p : ℕ) : (List.ofFn (fun _ : Fin N => false)).getD p false = false := by
  rcases Nat.lt_or_ge p N with h | h
  · exact getD_ofFn N (fun _ => false) p h
  · exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact h)

theorem key (v n k q a w : ℕ) (C : Circuit) (P : Finset ℕ) (hk : 2 ≤ k) (hv : n + q ≤ v)
    (hw : E n ≤ w) (hPc : P.card + (E q + q * n) = a)
    (hP1 : ∀ p ∈ P, E (n + q) ≤ p ∧ p < E v)
    (hP2 : ∀ i j, i < j → E j + i ∈ P →
        n + q ≤ i ∧ (i - (n + q)) % (q + k - 2 + 1) ≠ (j - (n + q)) % (q + k - 2 + 1))
    (hyp : ∀ x : Fin (E v) → Bool,
      a ≤ (Finset.univ.filter (fun e : Fin (E v) => x e = true)).card →
      (Finset.univ.filter (fun e : Fin (E v) => x e = true)).card ≤ a + w →
      (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = (q + k) ∧
        ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD (E (j : ℕ) + (i : ℕ)) false = true)))
    (y : Fin (E n) → Bool) :
    (C.eval (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)) = true ↔
      (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD (E (j : ℕ) + (i : ℕ)) false = true)) := by
  obtain ⟨hc1, hc2⟩ := count_bounds n q v a w P (List.ofFn y) hv hw hPc hP1
  refine (hyp _ hc1 hc2).trans ((fin_nat v (q + k) (fun i j =>
    (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD (E j + i) false
      = true)).trans ((clique_iff n q k v (q + k - 2) (by omega) hv
    (fun i j => (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD (E j + i) false
      = true)
    (fun i j => (List.ofFn y).getD (E j + i) false = true) ?_ ?_ ?_).trans
    (fin_nat n k (fun i j => (List.ofFn y).getD (E j + i) false = true)).symm))
  · intro i j hij hjn
    have hlt : E j + i < E n := (edge_lt i j n hij).2 hjn
    have hlt2 : E j + i < E v := lt_of_lt_of_le hlt (E_mono (by omega))
    show (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD (E j + i) false
      = true ↔ _
    rw [getD_ofFn (E v) (Xn n q P (List.ofFn y)) _ hlt2]
    unfold Xn
    rw [if_pos hlt]
  · intro i j hij hnj hjq
    have hlt : E j + i < E (n + q) := (edge_lt i j (n + q) hij).2 hjq
    have hlt2 : E j + i < E v := lt_of_lt_of_le hlt (E_mono hv)
    have hge : ¬ E j + i < E n := fun h => by
      have := (edge_lt i j n hij).1 h
      omega
    show (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD (E j + i) false
      = true
    rw [getD_ofFn (E v) (Xn n q P (List.ofFn y)) _ hlt2]
    unfold Xn
    rw [if_neg hge, if_pos hlt]
  · intro i j hij hqj hX
    apply hP2 i j hij
    by_cases hjv : E j + i < E v
    · have hge : ¬ E j + i < E n := fun h => by
        have := (edge_lt i j n hij).1 h
        omega
      have hge2 : ¬ E j + i < E (n + q) := fun h => by
        have := (edge_lt i j (n + q) hij).1 h
        omega
      have hX' : (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD
          (E j + i) false = true := hX
      rw [getD_ofFn (E v) (Xn n q P (List.ofFn y)) _ hjv] at hX'
      unfold Xn at hX'
      rw [if_neg hge, if_neg hge2] at hX'
      exact of_decide_eq_true hX'
    · exfalso
      have hX' : (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)).getD
          (E j + i) false = true := hX
      rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)] at hX'
      exact Bool.false_ne_true hX'

theorem core (v n k q a w : ℕ) (C : Circuit) (hk : 2 ≤ k) (hv : n + q ≤ v) (hw : E n ≤ w)
    (ha1 : E q + q * n ≤ a)
    (ha2 : a ≤ E q + q * n + (((v - n - q) ^ 2 - ((v - n - q) % (q + k - 1)) ^ 2) * (q + k - 2)
      / (2 * (q + k - 1)) + ((v - n - q) % (q + k - 1)).choose 2))
    (hC : Monotone2 C)
    (hyp : ∀ x : Fin (E v) → Bool,
      a ≤ (Finset.univ.filter (fun e : Fin (E v) => x e = true)).card →
      (Finset.univ.filter (fun e : Fin (E v) => x e = true)).card ≤ a + w →
      (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = (q + k) ∧
        ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD (E (j : ℕ) + (i : ℕ)) false = true))) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧
      ∀ y : Fin (E n) → Bool, (D.eval (List.ofFn y) = true ↔
        (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn y).getD (E (j : ℕ) + (i : ℕ)) false = true)) := by
  have hT : Tur (q + k - 2 + 1) (v - n - q) =
      ((v - n - q) ^ 2 - ((v - n - q) % (q + k - 1)) ^ 2) * (q + k - 2)
        / (2 * (q + k - 1)) + ((v - n - q) % (q + k - 1)).choose 2 := by
    unfold Tur
    rw [Nat.add_sub_cancel, show q + k - 2 + 1 = q + k - 1 by omega]
  rw [← hT] at ha2
  obtain ⟨P, hPc, hP1, hP2⟩ := exists_P n q k v a hv ha1 ha2
  have hkey := key v n k q a w C P hk hv hw hPc hP1 hP2 hyp
  have hm : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    rcases (hC g hg).1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hNle : E n ≤ E v := E_mono (by omega)
  have hsim : ∀ y : Fin (E n) → Bool,
      (¬ (E n ≤ C.output ∧ C.output < E v) →
        (Dc (E n) (E v) (fun p => if p < E (n + q) then true else decide (p ∈ P)) C).eval
          (List.ofFn y) = C.eval (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e))) ∧
      (E n ≤ C.output → C.output < E v →
        (Dc (E n) (E v) (fun p => if p < E (n + q) then true else decide (p ∈ P)) C).eval
          (List.ofFn y) = false ∧
        C.eval (List.ofFn (fun e : Fin (E v) => Xn n q P (List.ofFn y) e)) =
          (fun p => if p < E (n + q) then true else decide (p ∈ P)) C.output) := by
    intro y
    apply eval_D (E n) (E v) _ C _ _ hNle (List.length_ofFn) (List.length_ofFn) _ _ hm
    · intro i hi
      rw [getD_ofFn (E v) (Xn n q P (List.ofFn y)) i (by omega)]
      unfold Xn
      rw [if_pos hi]
    · intro i hi hi2
      rw [getD_ofFn (E v) (Xn n q P (List.ofFn y)) i hi2]
      unfold Xn
      rw [if_neg (by omega)]
  refine ⟨Dc (E n) (E v) (fun p => if p < E (n + q) then true else decide (p ∈ P)) C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact tr_mono _ _ _ g0 (hC g0 hg0)
  · exact le_of_eq (List.length_map _)
  · intro y
    rw [← hkey y]
    by_cases hout : E n ≤ C.output ∧ C.output < E v
    · have h0 := ((hsim (fun _ => false)).2 hout.1 hout.2).2
      have hno : ¬ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn (fun _ : Fin (E n) => false)).getD (E (j : ℕ) + (i : ℕ)) false = true) := by
        rintro ⟨S, hSc, hS⟩
        obtain ⟨a', ha', b', hb', hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
        have hne : (a' : ℕ) ≠ (b' : ℕ) := fun h => hab (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := hS a' ha' b' hb' h
          rw [all_false] at this
          exact Bool.false_ne_true this
        · have := hS b' hb' a' ha' h
          rw [all_false] at this
          exact Bool.false_ne_true this
      have hcf : C.eval (List.ofFn (fun e : Fin (E v) =>
          Xn n q P (List.ofFn (fun _ : Fin (E n) => false)) e)) = false := by
        rw [← Bool.not_eq_true]
        exact fun h => hno ((hkey (fun _ => false)).1 h)
      obtain ⟨hD, hCy⟩ := (hsim y).2 hout.1 hout.2
      rw [hD, hCy, ← h0, hcf]
    · rw [(hsim y).1 hout]

end PEqualNP.Outside.L_clb_879

open PEqualNP.Outside.L_clb_879 in
theorem PEqualNP.Outside.L_clb_879 : ∀ (v n k q a w : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ k → n + q ≤ v → n * (n - 1) / 2 ≤ w →
  q * (q - 1) / 2 + q * n ≤ a →
  a ≤ q * (q - 1) / 2 + q * n + (((v - n - q) ^ 2 - ((v - n - q) % (q + k - 1)) ^ 2) * (q + k - 2) / (2 * (q + k - 1)) + ((v - n - q) % (q + k - 1)).choose 2) →
  PEqualNP.MetaComplexity.Monotone2 C →
  (∀ x : Fin (v * (v - 1) / 2) → Bool,
    a ≤ (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card →
    (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card ≤ a + w →
    (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = (q + k) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ C.size ∧
    ∀ y : Fin (n * (n - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v n k q a w C hk hv hw ha1 ha2 hC hyp
  exact core v n k q a w C hk hv hw ha1 ha2 hC hyp
