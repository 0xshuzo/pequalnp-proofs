import Mathlib
import PEqualNP.Defs



namespace PEqualNP.Outside.L_clb_827_aux.Floor.Approx

open PEqualNP.CircuitLowerBounds

variable {p : ℕ} [Fact p.Prime]


theorem half_subsets {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) :
    (Finset.univ.filter fun S : Finset ι => ∑ j ∈ S, v j = 0).card * 2 ≤
      2 ^ Fintype.card ι := by
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set Z := Finset.univ.filter fun S : Finset ι => ∑ j ∈ S, v j = 0 with hZ
  have h1 : Z.card ≤ Zᶜ.card := by
    apply Finset.card_le_card_of_injOn (fun S => symmDiff S {j0})
    · intro S hS
      have hS0 : ∑ j ∈ S, v j = 0 := by simpa [hZ] using hS
      have : ∑ j ∈ symmDiff S {j0}, v j ≠ 0 := by
        by_cases hj : j0 ∈ S
        · have e : symmDiff S {j0} = S.erase j0 := by
            ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h2, h1⟩
              · exact absurd (h1 ▸ hj) h2
            · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
          rw [e, Finset.sum_erase_eq_sub hj, hS0, zero_sub]
          exact neg_ne_zero.2 hj0
        · have e : symmDiff S {j0} = insert j0 S := by
            ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact Or.inr h1
              · exact Or.inl h1
            · rintro (h1 | h1)
              · exact Or.inr ⟨h1, h1 ▸ hj⟩
              · exact Or.inl ⟨h1, fun h => hj (h ▸ h1)⟩
          rw [e, Finset.sum_insert hj, hS0, add_zero]
          exact hj0
      simpa [hZ] using this
    · intro S _ T _ h
      exact symmDiff_left_injective _ h
  have h2 : Z.card + Zᶜ.card = 2 ^ Fintype.card ι := by
    rw [Finset.card_add_card_compl, Fintype.card_finset]
  omega


theorem gate_approx {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
    (y : X → ι → ZMod p) (l : ℕ) :
    ∃ S : Fin l → Finset ι,
      (Finset.univ.filter fun x : X =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l ≤ Fintype.card X := by
  classical
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  set N := Fintype.card (Fin l → Finset ι) with hN
  have hNval : N = (2 ^ Fintype.card ι) ^ l := by
    rw [hN, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
  -- per point, few choices are bad
  have hpoint : ∀ x : X,
      (Finset.univ.filter fun S : Fin l → Finset ι =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l ≤ N := by
    intro x
    by_cases hy : y x = 0
    · have : (Finset.univ.filter fun S : Fin l → Finset ι =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1) = ∅ := by
        apply Finset.filter_false_of_mem
        intro S _
        simp [hy, hp1]
      rw [this]
      simp
    · set Z := Finset.univ.filter fun S : Finset ι => ∑ j ∈ S, y x j = 0 with hZ
      have hsub : (Finset.univ.filter fun S : Fin l → Finset ι =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1) ⊆ Fintype.piFinset (fun _ : Fin l => Z) := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hy] at hS
        rw [Fintype.mem_piFinset]
        intro i
        by_contra hi
        have hi' : ∑ j ∈ S i, y x j ≠ 0 := by simpa [hZ] using hi
        apply hS
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [ZMod.pow_card_sub_one_eq_one hi', sub_self]), sub_zero]
      calc _ ≤ (Fintype.piFinset (fun _ : Fin l => Z)).card * 2 ^ l :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = (Z.card * 2) ^ l := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_pow]
        _ ≤ N := by
            rw [hNval]
            exact Nat.pow_le_pow_left (half_subsets (y x) hy) l
  by_contra hcon
  push Not at hcon
  have hsum : ∑ _S : Fin l → Finset ι, Fintype.card X <
      ∑ S : Fin l → Finset ι, (Finset.univ.filter fun x : X =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun S _ => hcon S)
  have hswap : ∑ S : Fin l → Finset ι, (Finset.univ.filter fun x : X =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l =
      ∑ x : X, (Finset.univ.filter fun S : Fin l → Finset ι =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l := by
    simp only [Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_comm
  have hle : ∑ x : X, (Finset.univ.filter fun S : Fin l → Finset ι =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, y x j) ^ (p - 1)) : ZMod p) ≠
          if y x = 0 then 0 else 1).card * 2 ^ l ≤ ∑ _x : X, N :=
    Finset.sum_le_sum (fun x _ => hpoint x)
  rw [hswap] at hsum
  have := lt_of_lt_of_le hsum hle
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  rw [← hN, mul_comm] at this
  exact lt_irrefl _ this


def bit (p : ℕ) (b : Bool) : ZMod p := if b = true then 1 else 0


def pt (p : ℕ) {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if x i = true then 1 else 0

theorem bit_eq_zero (b : Bool) : bit p b = 0 ↔ b = false := by
  cases b <;> simp [bit]

theorem bit_eq_one (b : Bool) : bit p b = 1 ↔ b = true := by
  cases b <;> simp [bit]

theorem deg_one_sub {n : ℕ} (a : MvPolynomial (Fin n) (ZMod p)) :
    (1 - a).totalDegree ≤ a.totalDegree :=
  le_trans (MvPolynomial.totalDegree_sub _ _) (by simp)

theorem deg_list_sum {n : ℕ} (L : List ℕ) (F : ℕ → MvPolynomial (Fin n) (ZMod p)) (D : ℕ)
    (h : ∀ i ∈ L, (F i).totalDegree ≤ D) : (L.map F).sum.totalDegree ≤ D := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem sum_bits (L : List ℕ) (f : ℕ → ZMod p) (b : ℕ → Bool)
    (h : ∀ i ∈ L, f i = bit p (b i)) :
    (L.map f).sum = (((L.map b).count true : ℕ) : ZMod p) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    rw [h a (by simp), ih fun i hi => h i (by simp [hi])]
    cases b a <;> simp [bit, add_comm]

theorem getD_snoc_ne {α : Type} (L : List α) (a d : α) (i : ℕ) (h : i ≠ L.length) :
    (L ++ [a]).getD i d = L.getD i d := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (a d : α) :
    (L ++ [a]).getD L.length d = a := by
  simp [List.getD_eq_getElem?_getD]

theorem le_foldr_max (L : List ℕ) (a : ℕ) (h : a ∈ L) : a ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)


theorem or_poly {n : ℕ} (l k : ℕ) (G : Fin k → MvPolynomial (Fin n) (ZMod p)) (Dg : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ Dg) :
    ∃ (Q : MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
      Q.totalDegree ≤ l * ((p - 1) * Dg) ∧ E.card * 2 ^ l ≤ 2 ^ n ∧
      ∀ x, x ∉ E → MvPolynomial.eval (pt p x) Q =
        if (∀ j, MvPolynomial.eval (pt p x) (G j) = 0) then 0 else 1 := by
  classical
  obtain ⟨S, hS⟩ := gate_approx (p := p)
    (fun (x : Fin n → Bool) (j : Fin k) => MvPolynomial.eval (pt p x) (G j)) l
  refine ⟨1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, G j) ^ (p - 1)),
    (Finset.univ.filter fun x : Fin n → Bool =>
        (1 - ∏ i : Fin l, (1 - (∑ j ∈ S i, MvPolynomial.eval (pt p x) (G j)) ^ (p - 1)) :
          ZMod p) ≠
          if (fun j => MvPolynomial.eval (pt p x) (G j)) = 0 then 0 else 1), ?_, ?_, ?_⟩
  rotate_left
  · simpa using hS
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    simp only [map_sub, map_one, map_prod, map_pow, map_sum]
    rw [hx]
    simp [funext_iff]
  · refine le_trans (deg_one_sub _) ?_
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc ∑ i : Fin l, (1 - (∑ j ∈ S i, G j) ^ (p - 1)).totalDegree
        ≤ ∑ _i : Fin l, (p - 1) * Dg := Finset.sum_le_sum (fun i _ => ?_)
      _ = l * ((p - 1) * Dg) := by simp
    refine le_trans (deg_one_sub _) ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    exact Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_finsetSum_le (fun j _ => hG j))


theorem gate_poly {n : ℕ} (l : ℕ) (hl : 1 ≤ l) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (F : ℕ → MvPolynomial (Fin n) (ZMod p)) (Dg : ℕ)
    (hF : ∀ i ∈ g.inputs, (F i).totalDegree ≤ Dg) :
    ∃ (Q : MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
      Q.totalDegree ≤ l * ((p - 1) * Dg) ∧ E.card * 2 ^ l ≤ 2 ^ n ∧
      ∀ x, x ∉ E → ∀ w : List Bool,
        (∀ i ∈ g.inputs, MvPolynomial.eval (pt p x) (F i) = bit p (w.getD i false)) →
        MvPolynomial.eval (pt p x) Q =
          bit p (g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  classical
  obtain ⟨op, inputs⟩ := g
  have hp1 : 1 ≤ p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hmono : ∀ a : ℕ, a ≤ l * ((p - 1) * a) := fun a => by
    calc a = 1 * (1 * a) := by ring
      _ ≤ l * ((p - 1) * a) := Nat.mul_le_mul hl (Nat.mul_le_mul hp1 le_rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hF ⊢
  rcases hop with rfl | rfl | rfl | rfl
  · -- AND
    obtain ⟨Q, E, hQ, hE, hv⟩ := or_poly (p := p) l inputs.length
      (fun j => 1 - F (inputs.get j)) Dg
      (fun j => le_trans (deg_one_sub _) (hF _ (List.get_mem _ _)))
    refine ⟨1 - Q, E, le_trans (deg_one_sub _) hQ, hE, ?_⟩
    intro x hx w hw
    rw [map_sub, map_one, hv x hx]
    have key : (∀ j : Fin inputs.length,
        MvPolynomial.eval (pt p x) (1 - F (inputs.get j)) = 0) ↔
        ∀ i ∈ inputs, w.getD i false = true := by
      constructor
      · intro h i hi
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hi
        have := h j
        rw [map_sub, map_one, hw _ (List.get_mem _ _), sub_eq_zero] at this
        exact (bit_eq_one _).1 this.symm
      · intro h j
        rw [map_sub, map_one, hw _ (List.get_mem _ _), h _ (List.get_mem _ _)]
        simp [bit]
    by_cases hc : ∀ i ∈ inputs, w.getD i false = true
    · rw [if_pos (key.2 hc)]
      have : GateOp.and.eval (inputs.map fun i => w.getD i false) = true := by
        simpa [GateOp.eval] using hc
      rw [this]; simp [bit]
    · rw [if_neg (mt key.1 hc)]
      have : GateOp.and.eval (inputs.map fun i => w.getD i false) = false := by
        rw [← Bool.not_eq_true]
        simpa [GateOp.eval] using hc
      rw [this]; simp [bit]
  · -- OR
    obtain ⟨Q, E, hQ, hE, hv⟩ := or_poly (p := p) l inputs.length
      (fun j => F (inputs.get j)) Dg (fun j => hF _ (List.get_mem _ _))
    refine ⟨Q, E, hQ, hE, ?_⟩
    intro x hx w hw
    rw [hv x hx]
    have key : (∀ j : Fin inputs.length,
        MvPolynomial.eval (pt p x) (F (inputs.get j)) = 0) ↔
        ∀ i ∈ inputs, w.getD i false = false := by
      constructor
      · intro h i hi
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hi
        have := h j
        rw [hw _ (List.get_mem _ _)] at this
        exact (bit_eq_zero _).1 this
      · intro h j
        rw [hw _ (List.get_mem _ _), h _ (List.get_mem _ _)]
        simp [bit]
    by_cases hc : ∀ i ∈ inputs, w.getD i false = false
    · rw [if_pos (key.2 hc)]
      have : GateOp.or.eval (inputs.map fun i => w.getD i false) = false := by
        simpa [GateOp.eval] using hc
      rw [this]; simp [bit]
    · rw [if_neg (mt key.1 hc)]
      have : GateOp.or.eval (inputs.map fun i => w.getD i false) = true := by
        rw [← Bool.not_eq_false]
        simpa [GateOp.eval] using hc
      rw [this]; simp [bit]
  · -- NOT
    cases inputs with
    | nil => exact ⟨1, ∅, by simp, by simp, fun x _ w _ => by simp [GateOp.eval, bit]⟩
    | cons i t =>
      refine ⟨1 - F i, ∅, le_trans (deg_one_sub _) (le_trans (hF i (by simp)) (hmono _)),
        by simp, ?_⟩
      intro x _ w hw
      rw [map_sub, map_one, hw i (by simp)]
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      cases w.getD i false <;> simp [bit]
  · -- MOD p
    refine ⟨1 - ((inputs.map F).sum) ^ (p - 1), ∅, ?_, by simp, ?_⟩
    · refine le_trans (deg_one_sub _) (le_trans (MvPolynomial.totalDegree_pow _ _) ?_)
      exact le_trans (Nat.mul_le_mul_left _ (deg_list_sum _ _ _ hF))
        (Nat.le_mul_of_pos_left _ hl)
    · intro x _ w hw
      have hsum : MvPolynomial.eval (pt p x) (inputs.map F).sum =
          (((inputs.map fun i => w.getD i false).count true : ℕ) : ZMod p) := by
        rw [map_list_sum, List.map_map]
        exact sum_bits inputs _ _ hw
      rw [map_sub, map_one, map_pow, hsum]
      simp only [GateOp.eval]
      set c := (inputs.map fun i => w.getD i false).count true
      by_cases hc : c % p = 0
      · have h0 : ((c : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff c p).2 (Nat.dvd_of_mod_eq_zero hc)
        rw [h0, zero_pow (by omega)]
        simp [bit, hc]
      · have h0 : ((c : ℕ) : ZMod p) ≠ 0 := fun h =>
          hc (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c p).1 h))
        rw [ZMod.pow_card_sub_one_eq_one h0]
        simp [bit, hc]


def Approximated (p n l : ℕ) (ws : (Fin n → Bool) → List Bool) (ds : List ℕ) (m : ℕ) : Prop :=
  ∃ (N : ℕ) (F : ℕ → MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
    ds.length = N ∧ (∀ x, (ws x).length = N) ∧
    (∀ i, (F i).totalDegree ≤ ((p - 1) * l) ^ ds.getD i 0) ∧
    E.card * 2 ^ l ≤ m * 2 ^ n ∧
    ∀ x, x ∉ E → ∀ i, MvPolynomial.eval (pt p x) (F i) = bit p ((ws x).getD i false)

theorem approximated_step {n l : ℕ} (hl : 1 ≤ l) (ws : (Fin n → Bool) → List Bool)
    (ds : List ℕ) (m : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (h : Approximated p n l ws ds m) :
    Approximated p n l
      (fun x => ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)])
      (ds ++ [(g.inputs.map fun i => ds.getD i 0).foldr max 0 + 1]) (m + 1) := by
  classical
  obtain ⟨N, F, E, rfl, hw, hdeg, hE, hval⟩ := h
  have hB : 1 ≤ (p - 1) * l := by
    have := (Fact.out : p.Prime).two_le
    exact Nat.mul_pos (by omega) hl
  obtain ⟨Q, E', hQ, hE', hQv⟩ := gate_poly (p := p) l hl g hop F
    (((p - 1) * l) ^ (g.inputs.map fun i => ds.getD i 0).foldr max 0) (fun i hi =>
      le_trans (hdeg i) (Nat.pow_le_pow_right hB
        (le_foldr_max _ _ (List.mem_map.2 ⟨i, hi, rfl⟩))))
  refine ⟨ds.length + 1, Function.update F ds.length Q, E ∪ E', by simp,
    fun x => by simp [hw x], ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = ds.length
    · rw [hi, Function.update_self, getD_snoc_eq, pow_succ]
      refine le_trans hQ (le_of_eq ?_)
      ring
    · rw [Function.update_of_ne hi, getD_snoc_ne _ _ _ _ hi]
      exact hdeg i
  · have := Nat.mul_le_mul_right (2 ^ l) (Finset.card_union_le E E')
    rw [add_mul] at this
    rw [add_mul, one_mul]
    omega
  · intro x hx i
    rw [Finset.mem_union, not_or] at hx
    by_cases hi : i = ds.length
    · rw [hi, Function.update_self, ← hw x, getD_snoc_eq]
      exact hQv x hx.2 (ws x) (fun i _ => hval x hx.1 i)
    · rw [Function.update_of_ne hi, getD_snoc_ne _ _ _ _ (by rw [hw x]; exact hi)]
      exact hval x hx.1 i

theorem approximated_fold {n l : ℕ} (hl : 1 ≤ l) (gs : List Gate)
    (hgs : ∀ g ∈ gs,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp)) :
    ∀ (ws : (Fin n → Bool) → List Bool) (ds : List ℕ) (m : ℕ), Approximated p n l ws ds m →
      Approximated p n l
        (fun x => gs.foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws x))
        (gs.foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) ds)
        (m + gs.length) := by
  induction gs with
  | nil => intro ws ds m h; simpa using h
  | cons g gs ih =>
    intro ws ds m h
    have := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _ _
      (approximated_step hl ws ds m g (hgs g (by simp)) h)
    have e : m + (g :: gs).length = m + 1 + gs.length := by
      rw [List.length_cons]; omega
    rw [e]
    exact this

theorem approximated_inputs (n l : ℕ) :
    Approximated p n l (fun x => List.ofFn x) (List.replicate n 0) 0 := by
  refine ⟨n, fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0, ∅, by simp,
    fun x => by simp, ?_, by simp, ?_⟩
  · intro i
    have : (List.replicate n 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [this, pow_zero]
    by_cases h : i < n
    · simp [h]
    · simp [h]
  · intro x _ i
    by_cases h : i < n
    · simp [h, pt, bit, List.getD_eq_getElem?_getD]
    · simp [h, bit, List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_clb_827_aux.Floor.Approx

namespace PEqualNP.Outside.L_clb_827_aux.Floor

open PEqualNP.CircuitLowerBounds


theorem approx : ∀ (p : ℕ), Nat.Prime p → ∀ (n s d l : ℕ) (C : Circuit),
    (∀ g ∈ C.gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp)) →
    C.size ≤ s → C.depth n ≤ d → 1 ≤ l →
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ ((p - 1) * l) ^ d ∧
      (Finset.univ.filter fun x : Fin n → Bool =>
        MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) P ≠
          (if C.eval (List.ofFn x) = true then (1 : ZMod p) else 0)).card * 2 ^ l ≤
        s * 2 ^ n := by
  intro p hp n s d l C hC hs hd hl
  have := Fact.mk hp
  obtain ⟨N, F, E, -, -, hdeg, hE, hval⟩ :=
    Approx.approximated_fold (p := p) (n := n) hl C.gates hC _ _ 0 (Approx.approximated_inputs n l)
  have hB : 1 ≤ (p - 1) * l := Nat.mul_pos (by have := hp.two_le; omega) hl
  refine ⟨F C.output, le_trans (hdeg C.output) (Nat.pow_le_pow_right hB hd), ?_⟩
  have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
        MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) (F C.output) ≠
          (if C.eval (List.ofFn x) = true then (1 : ZMod p) else 0)) ⊆ E := by
    intro x hx
    by_contra hxE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx (hval x hxE C.output)
  calc _ ≤ E.card * 2 ^ l := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (0 + C.gates.length) * 2 ^ n := hE
    _ ≤ s * 2 ^ n := Nat.mul_le_mul_right _ (by simpa [Circuit.size] using hs)

end PEqualNP.Outside.L_clb_827_aux.Floor



namespace PEqualNP.Outside.L_clb_827_aux.Floor

open MvPolynomial

section

variable {K : Type*} [Field K] {n : ℕ}


noncomputable def smolE (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) : A → K :=
  fun x => ∏ i ∈ S, (if x.1 i = true then (1 : K) else 0)

open Classical in

noncomputable def smolW (A : Finset (Fin n → Bool)) (t : ℕ) : Submodule K (A → K) :=
  Submodule.span K
    (((Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ t).image (smolE A) :
      Finset (A → K)) : Set (A → K))

theorem smol_card_filter_le (n t : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ t).card ≤
      ∑ i ∈ Finset.range (t + 1), n.choose i := by
  classical
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ t) ⊆
      (Finset.range (t + 1)).biUnion fun i => Finset.powersetCard i Finset.univ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨S.card, by omega, rfl⟩
  calc _ ≤ ((Finset.range (t + 1)).biUnion fun i =>
        Finset.powersetCard i (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (t + 1), (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (t + 1), n.choose i := by simp


theorem smol_restrict_mem (A : Finset (Fin n → Bool)) (t : ℕ) (P : MvPolynomial (Fin n) K)
    (hP : P.totalDegree ≤ t) :
    (fun x : A => eval (fun i => if x.1 i = true then (1 : K) else 0) P) ∈ smolW (K := K) A t := by
  classical
  have h : (fun x : A => eval (fun i => if x.1 i = true then (1 : K) else 0) P) =
      ∑ d ∈ P.support, P.coeff d • smolE (K := K) A d.support := by
    funext x
    rw [eval_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, smolE]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finsupp.mem_support_iff.mp hi
    split_ifs <;> simp [this]
  rw [h]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_setOf_eq]
  refine ⟨d.support, ?_, rfl⟩
  calc d.support.card = ∑ i ∈ d.support, 1 := by simp
    _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ P.totalDegree := le_totalDegree hd
    _ ≤ t := hP

theorem smol_affprod_deg (α β : Fin n → K) (T : Finset (Fin n)) :
    (∏ i ∈ T, (C (α i) * X i + C (β i)) : MvPolynomial (Fin n) K).totalDegree ≤ T.card := by
  calc _ ≤ ∑ i ∈ T, (C (α i) * X i + C (β i) : MvPolynomial (Fin n) K).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ T, 1 := Finset.sum_le_sum fun i _ => by
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, totalDegree_X]
        · rw [totalDegree_C]; exact Nat.zero_le _
    _ = T.card := by simp

theorem smol_affprod_eval (α β : Fin n → K) (T : Finset (Fin n)) (f : Fin n → K) :
    eval f (∏ i ∈ T, (C (α i) * X i + C (β i)) : MvPolynomial (Fin n) K) =
      ∏ i ∈ T, (α i * f i + β i) := by
  simp [map_prod]


theorem smolensky_card_le (ω : K) (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (D : ℕ) (G : MvPolynomial (Fin n) K) (hG : G.totalDegree ≤ D)
    (A : Finset (Fin n → Bool))
    (hA : ∀ x ∈ A, eval (fun i => if x i = true then (1 : K) else 0) G
        = ∏ i, (if x i = true then ω else 1)) :
    A.card ≤ ∑ i ∈ Finset.range (n / 2 + D + 1), n.choose i := by
  classical
  have hω' : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  -- every product of the `y i` over a set of coordinates is in the span
  have hB : ∀ S : Finset (Fin n),
      (fun x : A => ∏ i ∈ S, (if x.1 i = true then ω else 1)) ∈ smolW (K := K) A (n / 2 + D) := by
    intro S
    by_cases hS : S.card ≤ n / 2
    · have h := smol_restrict_mem A (n / 2 + D) (∏ i ∈ S, (C (ω - 1) * X i + C 1))
        ((smol_affprod_deg _ _ S).trans (by omega))
      convert h using 1
      funext x
      rw [smol_affprod_eval]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · have hdeg : (G * ∏ i ∈ Sᶜ, (C (ω⁻¹ - 1) * X i + C 1)).totalDegree ≤ n / 2 + D := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 := smol_affprod_deg (fun _ => ω⁻¹ - 1) (fun _ => (1 : K)) Sᶜ
        have h2 : Sᶜ.card = n - S.card := by simp [Finset.card_compl]
        have h3 : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      have h := smol_restrict_mem A (n / 2 + D) _ hdeg
      convert h using 1
      funext x
      rw [map_mul, hA x.1 x.2, smol_affprod_eval]
      have h1 := Finset.prod_mul_prod_compl S (fun i => if x.1 i = true then ω else 1)
      have h2 : (∏ i ∈ Sᶜ, (if x.1 i = true then ω else 1)) *
          ∏ i ∈ Sᶜ, ((ω⁻¹ - 1) * (if x.1 i = true then (1 : K) else 0) + 1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        split_ifs
        · field_simp
          ring
        · simp
      rw [← h1, mul_assoc, h2, mul_one]
  -- every product of affine forms in the `y i` is in the span
  have hC : ∀ α β : Fin n → K,
      (fun x : A => ∏ i, (α i * (if x.1 i = true then ω else 1) + β i)) ∈
        smolW (K := K) A (n / 2 + D) := by
    intro α β
    have h : (fun x : A => ∏ i, (α i * (if x.1 i = true then ω else 1) + β i)) =
        ∑ S : Finset (Fin n), ((∏ i ∈ S, α i) * ∏ i ∈ Sᶜ, β i) •
          (fun x : A => ∏ i ∈ S, (if x.1 i = true then ω else 1)) := by
      funext x
      rw [Fintype.prod_add, Finset.sum_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      ring
    rw [h]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hB S)
  -- hence every function is
  have hD : ∀ f : A → K, f ∈ smolW (K := K) A (n / 2 + D) := by
    intro f
    have h : f = ∑ a : A, f a • (fun x : A => ∏ i,
        ((if a.1 i = true then (ω - 1)⁻¹ else -(ω - 1)⁻¹) * (if x.1 i = true then ω else 1) +
          (if a.1 i = true then -(ω - 1)⁻¹ else ω * (ω - 1)⁻¹))) := by
      funext x
      have hx : ∀ a : A, (∏ i,
          ((if a.1 i = true then (ω - 1)⁻¹ else -(ω - 1)⁻¹) * (if x.1 i = true then ω else 1) +
            (if a.1 i = true then -(ω - 1)⁻¹ else ω * (ω - 1)⁻¹))) =
          if x = a then (1 : K) else 0 := by
        intro a
        have : ∀ i, ((if a.1 i = true then (ω - 1)⁻¹ else -(ω - 1)⁻¹) *
              (if x.1 i = true then ω else 1) +
            (if a.1 i = true then -(ω - 1)⁻¹ else ω * (ω - 1)⁻¹)) =
            if x.1 i = a.1 i then (1 : K) else 0 := by
          intro i
          cases hxi : x.1 i <;> cases hai : a.1 i <;> simp <;> field_simp <;> ring
        simp only [this]
        rw [Fintype.prod_boole]
        congr 1
        rw [eq_iff_iff]
        constructor
        · intro h; exact Subtype.ext (funext h)
        · intro h i; rw [h]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hx]
      simp
    rw [h]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hC _ _)
  have htop : smolW (K := K) A (n / 2 + D) = ⊤ := Submodule.eq_top_iff'.mpr hD
  calc A.card = Module.finrank K (A → K) := by simp
    _ = Module.finrank K (smolW (K := K) A (n / 2 + D)) := by rw [htop, finrank_top]
    _ ≤ ((Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ n / 2 + D).image
          (smolE (K := K) A)).card := finrank_span_finset_le_card _
    _ ≤ (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ n / 2 + D).card :=
        Finset.card_image_le
    _ ≤ _ := smol_card_filter_le n _

end

end PEqualNP.Outside.L_clb_827_aux.Floor

namespace PEqualNP.Outside.L_clb_827_aux.Floor
open PEqualNP.CircuitLowerBounds MvPolynomial
theorem centralBinom_sq_mul_le (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have h : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [hrec]
        _ = ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) * (4 * (2 * m + 1) * (2 * m + 3)) := by ring
        _ ≤ 16 ^ m * (4 * (2 * m + 1) * (2 * m + 3)) := Nat.mul_le_mul_right _ ih
        _ ≤ 16 ^ m * (16 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)


section

variable {K : Type*} [Field K]

theorem smol_prod_eq_pow (ω : K) : ∀ (n : ℕ) (x : Fin n → Bool),
    ∏ i, (if x i = true then ω else 1) = ω ^ (List.ofFn x).count true := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Fin.prod_univ_succ, List.ofFn_succ, ih, List.count_cons]
    cases h : x 0 <;> simp [pow_succ, mul_comm]


end
theorem avg_sum_lower_half (n h : ℕ) (hh : 2 * h ≤ n) :
    2 * ∑ i ∈ Finset.range h, n.choose i ≤ 2 ^ n := by
  have himg : ∑ i ∈ (Finset.range h).image (fun i => n - i), n.choose i =
      ∑ i ∈ Finset.range h, n.choose i := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      exact Nat.choose_symm (by omega)
    · intro i hi j hj hij
      have := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      simp only at hij
      omega
  have hdisj : Disjoint (Finset.range h) ((Finset.range h).image (fun i => n - i)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi'
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    omega
  have hsub : Finset.range h ∪ (Finset.range h).image (fun i => n - i) ⊆
      Finset.range (n + 1) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (by omega)
  calc 2 * ∑ i ∈ Finset.range h, n.choose i
      = ∑ i ∈ Finset.range h, n.choose i +
          ∑ i ∈ (Finset.range h).image (fun i => n - i), n.choose i := by rw [himg]; ring
    _ = ∑ i ∈ Finset.range h ∪ (Finset.range h).image (fun i => n - i), n.choose i :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ n := Nat.sum_range_choose n


theorem avg_sum_extend (n h k : ℕ) :
    ∑ i ∈ Finset.range (h + k), n.choose i ≤
      ∑ i ∈ Finset.range h, n.choose i + k * n.choose (n / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    have := Nat.choose_le_middle (h + k) n
    calc _ ≤ ∑ i ∈ Finset.range h, n.choose i + k * n.choose (n / 2) + n.choose (n / 2) :=
          Nat.add_le_add ih this
      _ = _ := by ring


theorem avg_sum_choose_le (n D : ℕ) :
    2 * ∑ i ∈ Finset.range (n / 2 + D + 1), n.choose i ≤
      2 ^ n + 2 * (D + 1) * n.choose (n / 2) := by
  have h1 := avg_sum_extend n (n / 2) (D + 1)
  have h2 := avg_sum_lower_half n (n / 2) (by omega)
  rw [add_assoc]
  calc _ ≤ 2 * (∑ i ∈ Finset.range (n / 2), n.choose i + (D + 1) * n.choose (n / 2)) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 * ∑ i ∈ Finset.range (n / 2), n.choose i + 2 * (D + 1) * n.choose (n / 2) := by ring
    _ ≤ _ := Nat.add_le_add_right h2 _


theorem avg_middle_sq_le (n : ℕ) : (n.choose (n / 2)) ^ 2 * (n + 1) ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h := centralBinom_sq_mul_le m
    rw [show 2 * m / 2 = m by omega]
    rw [Nat.centralBinom] at h
    calc _ ≤ 16 ^ m := h
      _ = (2 ^ (2 * m)) ^ 2 := by
          rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul]
          norm_num
  · have h := centralBinom_sq_mul_le (m + 1)
    rw [show (2 * m + 1) / 2 = m by omega]
    have h4 : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      have h7 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
      have h8 : (2 * m + 1 + 1).choose (m + 1) =
          (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := Nat.choose_succ_succ' _ _
      rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h8, h7]
      ring
    rw [h4] at h
    have h5 : (2 ^ (2 * m + 1)) ^ 2 * 4 = 16 ^ (m + 1) := by
      rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring, pow_add, pow_mul, pow_succ]
      norm_num
      ring
    have h6 : ((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) * 4 ≤ (2 ^ (2 * m + 1)) ^ 2 * 4 := by
      rw [h5]
      refine le_trans ?_ h
      nlinarith [Nat.zero_le (((2 * m + 1).choose m) ^ 2)]
    exact Nat.le_of_mul_le_mul_right h6 (by norm_num)

theorem avg_sign_eval {p n : ℕ} [Fact p.Prime] (F : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → Bool)
    (b : Bool) (hb : b = decide ((List.ofFn x).count true % 2 = 1))
    (hF : eval (fun i => if x i = true then (1 : ZMod p) else 0) F =
      (if b = true then (1 : ZMod p) else 0)) :
    eval (fun i => if x i = true then (1 : ZMod p) else 0) (C 1 - C 2 * F) =
      ∏ i, (if x i = true then (-1 : ZMod p) else 1) := by
  rw [smol_prod_eq_pow, map_sub, map_mul, eval_C, eval_C, hF, hb]
  by_cases h : (List.ofFn x).count true % 2 = 1
  · rw [decide_eq_true h, if_pos rfl, (Nat.odd_iff.mpr h).neg_one_pow]
    ring
  · rw [decide_eq_false h, if_neg (by simp),
      (Nat.even_iff.mpr (by omega : (List.ofFn x).count true % 2 = 0)).neg_one_pow]
    ring

theorem avg_sign_deg {p n : ℕ} (F : MvPolynomial (Fin n) (ZMod p)) :
    (C 1 - C 2 * F : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ F.totalDegree := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]


theorem wordFloor (p l d n : ℕ) (T : Circuit) (flip : Bool)
    (hp : p.Prime) (hn2 : p ≠ 2) (hl : 1 ≤ l)
    (hsmall : 16 * (1 + ((p-1)*l)^d)^2 ≤ n+1)
    (hops : ∀ g ∈ T.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (N : ℕ) (W : (Fin n → Bool) → List Bool) (len : ∀ x, (W x).length=N)
    (seed : ∀ i, ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ 1 ∧
      ∀ x, eval (Approx.pt p x) Q = Approx.bit p ((W x).getD i false))
    (hd : T.depth N ≤ d)
    (hc : ∀ x : Fin n → Bool, T.eval (W x) = (decide ((List.ofFn x).count true % 2 = 1) != flip)) :
    2^l ≤ 4*T.size := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  choose polys low val using seed
  have base : Approx.Approximated p n l W (List.replicate N 0) 0 := by
    refine ⟨N,polys,∅,by simp,len,?_,by simp,fun x _ i => val i x⟩
    intro i
    have : (List.replicate N 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [this,pow_zero]; exact low i
  obtain ⟨_,F,E,_,_,degAll,cost0,here⟩ := Approx.approximated_fold (p:=p) hl T.gates hops W _ 0 base
  have hB : 1 ≤ (p-1)*l := Nat.mul_pos (by have := hp.two_le; omega) hl
  have deg : (F T.output).totalDegree ≤ ((p-1)*l)^d :=
    (degAll T.output).trans (Nat.pow_le_pow_right hB hd)
  let FF := F T.output
  have cost : E.card * 2^l ≤ T.size * 2^n := by simpa [Circuit.size] using cost0
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hn2)⟩
  let A := (Finset.univ : Finset (Fin n → Bool)) \ E
  let G := if flip then (1 - FF) else FF
  have dg : G.totalDegree ≤ FF.totalDegree := by
    cases flip
    · exact le_rfl
    · exact (totalDegree_sub _ _).trans (by simp)
  have eq (x : Fin n → Bool) (hx : x ∈ A) :
      eval (fun i => if x i = true then (1 : ZMod p) else 0) G =
        (if decide ((List.ofFn x).count true % 2 = 1) = true then 1 else 0) := by
    have good : eval (fun i => if x i = true then (1 : ZMod p) else 0) FF =
        (if T.eval (W x) = true then 1 else 0) := here x (Finset.mem_sdiff.mp hx).2 T.output
    rw [hc x] at good
    cases flip <;> cases h : decide ((List.ofFn x).count true % 2 = 1) <;> simp [G,h] at good ⊢ <;> simp [good]
  have signs (x : Fin n → Bool) (hx : x ∈ A) :
      eval (fun i => if x i = true then (1 : ZMod p) else 0) (MvPolynomial.C 1 - MvPolynomial.C 2 * G)
        = ∏ i, (if x i = true then (-1 : ZMod p) else 1) := avg_sign_eval G x _ rfl (eq x hx)
  let D := ((p-1)*l)^d
  have hcard := smolensky_card_le (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero) ZMod.neg_one_ne_one
    D _ ((avg_sign_deg G).trans (dg.trans deg)) A signs
  have hsum := avg_sum_choose_le n D
  have hmid := avg_middle_sq_le n
  have cover : A.card + E.card = 2^n := by
    dsimp only [A]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Nat.sub_add_cancel (Finset.card_le_card (Finset.subset_univ E))]
    simp
  change 16 * (1+D)^2 ≤ n+1 at hsmall
  let c := n.choose (n/2)
  have root : (4*((D+1)*c))^2 ≤ (2^n)^2 := calc
    _ = (16 * (1+D)^2) * c^2 := by ring
    _ ≤ (n+1) * c^2 := Nat.mul_le_mul_right _ hsmall
    _ = c^2 * (n+1) := Nat.mul_comm _ _
    _ ≤ _ := hmid
  have h4 : 4*((D+1)*c) ≤ 2^n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp root
  have h2 : 2*A.card ≤ 2^n + 2*((D+1)*c) := by
    apply (Nat.mul_le_mul_left 2 hcard).trans
    convert hsum using 1 <;> dsimp [c] <;> ring
  have elow : 2^n ≤ 4*E.card := by omega
  apply Nat.le_of_mul_le_mul_right (m := 2^n) _ (by positivity)
  calc
    2^l * 2^n ≤ 2^l * (4*E.card) := Nat.mul_le_mul_left _ elow
    _ = 4*(E.card * 2^l) := by ring
    _ ≤ 4*(T.size * 2^n) := Nat.mul_le_mul_left _ cost
    _ = 4*T.size*2^n := by ring

end PEqualNP.Outside.L_clb_827_aux.Floor
