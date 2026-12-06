import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_826

open PEqualNP.CircuitLowerBounds

section A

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
  ·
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
  ·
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
  ·
    cases inputs with
    | nil => exact ⟨1, ∅, by simp, by simp, fun x _ w _ => by simp [GateOp.eval, bit]⟩
    | cons i t =>
      refine ⟨1 - F i, ∅, le_trans (deg_one_sub _) (le_trans (hF i (by simp)) (hmono _)),
        by simp, ?_⟩
      intro x _ w hw
      rw [map_sub, map_one, hw i (by simp)]
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      cases w.getD i false <;> simp [bit]
  ·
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

end A

section B

open MvPolynomial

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

theorem interp (b : Bool) : ∀ (r : ℕ) (f : (Fin n → Bool) → K),
    ∃ g : MvPolynomial (Fin n) K, g.totalDegree ≤ r ∧
      ∀ x : Fin n → Bool, (Finset.univ.filter fun i => x i = b).card ≤ r →
        eval (fun i => if x i = true then (1 : K) else 0) g = f x := by
  classical
  obtain ⟨a, c, hac⟩ : ∃ a c : K, ∀ v : Bool,
      a * (if v = true then (1 : K) else 0) + c = if v = b then (1 : K) else 0 := by
    cases b
    · exact ⟨-1, 1, fun v => by cases v <;> simp⟩
    · exact ⟨1, 0, fun v => by cases v <;> simp⟩
  have hprod : ∀ (x : Fin n → Bool) (S : Finset (Fin n)),
      eval (fun i => if x i = true then (1 : K) else 0) (∏ i ∈ S, (C a * X i + C c)) =
        if S ⊆ Finset.univ.filter (fun i => x i = b) then (1 : K) else 0 := by
    intro x S
    have h1 := smol_affprod_eval (fun _ => a) (fun _ => c) S
      (fun i => if x i = true then (1 : K) else 0)
    rw [h1]
    have h2 : ∀ i ∈ S, (a * (if x i = true then (1 : K) else 0) + c) =
        if x i = b then (1 : K) else 0 := fun i _ => hac (x i)
    by_cases hsub : S ⊆ Finset.univ.filter (fun i => x i = b)
    · rw [if_pos hsub]
      refine Finset.prod_eq_one (fun i hi => ?_)
      rw [h2 i hi, if_pos (Finset.mem_filter.mp (hsub hi)).2]
    · rw [if_neg hsub]
      obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hsub
      refine Finset.prod_eq_zero hi ?_
      rw [h2 i hi, if_neg (fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))]
  intro r
  induction r with
  | zero =>
    intro f
    refine ⟨C (f (fun _ => !b)), by simp, ?_⟩
    intro x hx
    have hx0 : x = fun _ => !b := by
      funext i
      have hi : i ∉ Finset.univ.filter (fun i => x i = b) := by
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hx)]
        simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hxi : x i <;> cases b <;> simp_all
    rw [eval_C, hx0]
  | succ r ih =>
    intro f
    obtain ⟨g, hg, hgv⟩ := ih f
    refine ⟨g + ∑ S ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin n)),
        C (f (fun i => if i ∈ S then b else !b) -
          eval (fun i => if (if i ∈ S then b else !b) = true then (1 : K) else 0) g) *
        ∏ i ∈ S, (C a * X i + C c), ?_, ?_⟩
    · refine (totalDegree_add _ _).trans (max_le (hg.trans (Nat.le_succ r)) ?_)
      refine totalDegree_finsetSum_le (fun S hS => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have h1 := smol_affprod_deg (fun _ => a) (fun _ => c) S
      rw [(Finset.mem_powersetCard.mp hS).2] at h1
      exact h1
    · intro x hx
      rw [map_add, map_sum]
      by_cases hlt : (Finset.univ.filter fun i => x i = b).card ≤ r
      · rw [Finset.sum_eq_zero, add_zero]
        · exact hgv x hlt
        · intro S hS
          rw [map_mul, hprod, if_neg, mul_zero]
          intro hsub
          have h3 := Finset.card_le_card hsub
          rw [(Finset.mem_powersetCard.mp hS).2] at h3
          omega
      · have hcard : (Finset.univ.filter fun i => x i = b).card = r + 1 := by omega
        rw [Finset.sum_eq_single (Finset.univ.filter fun i => x i = b)]
        · have hq : (fun i => if i ∈ Finset.univ.filter (fun i => x i = b) then b else !b) = x := by
            funext i
            by_cases h : x i = b
            · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩), h]
            · have hni : i ∉ Finset.univ.filter (fun i => x i = b) :=
                fun hm => h (Finset.mem_filter.mp hm).2
              rw [if_neg hni]
              cases hxi : x i <;> cases b <;> simp_all
          have hq' : ∀ i, (if i ∈ Finset.univ.filter (fun i => x i = b) then b else !b) = x i :=
            fun i => congrFun hq i
          rw [map_mul, hprod, if_pos (Finset.Subset.refl _), mul_one, eval_C, hq]
          simp only [hq']
          ring
        · intro S hS hne
          rw [map_mul, hprod, if_neg, mul_zero]
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub
            (by rw [hcard, (Finset.mem_powersetCard.mp hS).2]))
        · intro hnot
          exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩) hnot

theorem thr_card_le (t D R : ℕ) (G : MvPolynomial (Fin n) K) (hG : G.totalDegree ≤ D)
    (A : Finset (Fin n → Bool))
    (hA : ∀ x ∈ A, eval (fun i => if x i = true then (1 : K) else 0) G =
        if t ≤ (Finset.univ.filter fun i => x i = true).card then (1 : K) else 0)
    (ht : 1 ≤ t) (hR1 : t - 1 + D ≤ R) (hR2 : n - t + D ≤ R) :
    A.card ≤ ∑ i ∈ Finset.range (R + 1), n.choose i := by
  classical
  have hD : ∀ f : A → K, f ∈ smolW (K := K) A R := by
    intro f
    obtain ⟨g0, hg0, hv0⟩ := interp (K := K) (n := n) true (t - 1)
      (fun x => if h : x ∈ A then f ⟨x, h⟩ else 0)
    obtain ⟨g1, hg1, hv1⟩ := interp (K := K) (n := n) false (n - t)
      (fun x => if h : x ∈ A then f ⟨x, h⟩ else 0)
    have hdeg : (g0 * (1 - G) + g1 * G).totalDegree ≤ R := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have h1 : (1 - G).totalDegree ≤ D :=
          (totalDegree_sub _ _).trans (max_le (by simp) hG)
        omega
      · refine (totalDegree_mul _ _).trans ?_
        omega
    have h := smol_restrict_mem A R _ hdeg
    convert h using 1
    funext x
    rw [map_add, map_mul, map_mul, map_sub, map_one, hA x.1 x.2]
    by_cases hx : t ≤ (Finset.univ.filter fun i => x.1 i = true).card
    · rw [if_pos hx, sub_self, mul_zero, zero_add, mul_one]
      have hz : (Finset.univ.filter fun i => x.1 i = false).card ≤ n - t := by
        have e : (Finset.univ.filter fun i => x.1 i = false) =
            (Finset.univ.filter fun i => x.1 i = true)ᶜ := by
          ext i
          simp
        have hle : (Finset.univ.filter fun i => x.1 i = true).card ≤ n := by
          have h5 := Finset.card_le_univ (Finset.univ.filter fun i => x.1 i = true)
          rw [Fintype.card_fin] at h5
          exact h5
        rw [e, Finset.card_compl, Fintype.card_fin]
        omega
      rw [hv1 x.1 hz, dif_pos x.2]
    · rw [if_neg hx, sub_zero, mul_one, mul_zero, add_zero]
      rw [hv0 x.1 (by omega), dif_pos x.2]
  have htop : smolW (K := K) A R = ⊤ := Submodule.eq_top_iff'.mpr hD
  calc A.card = Module.finrank K (A → K) := by simp
    _ = Module.finrank K (smolW (K := K) A R) := by rw [htop, finrank_top]
    _ ≤ ((Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ R).image
          (smolE (K := K) A)).card := finrank_span_finset_le_card _
    _ ≤ (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ R).card :=
        Finset.card_image_le
    _ ≤ _ := smol_card_filter_le n _

end B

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

theorem sum_choose_le (m D : ℕ) :
    ∑ i ∈ Finset.range (m + D + 1), (2 * m + 1).choose i ≤
      4 ^ m + D * Nat.centralBinom (m + 1) := by
  induction D with
  | zero => simp [Nat.sum_range_choose_halfway]
  | succ D ih =>
    have h1 : (2 * m + 1).choose (m + D + 1) ≤ Nat.centralBinom (m + 1) := by
      have h2 := Nat.choose_le_middle (m + D + 1) (2 * m + 1)
      have h3 : (2 * m + 1) / 2 = m := by omega
      rw [h3] at h2
      have h4 : Nat.centralBinom (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
        rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ]
      omega
    rw [show m + (D + 1) + 1 = (m + D + 1) + 1 by ring, Finset.sum_range_succ]
    calc _ ≤ 4 ^ m + D * Nat.centralBinom (m + 1) + Nat.centralBinom (m + 1) :=
          Nat.add_le_add ih h1
      _ = _ := by ring

def edges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

theorem edges_succ (n : ℕ) : edges (n + 1) = edges n ++ (List.range n).map fun i => (i, n) := by
  simp [edges, List.range_succ, List.flatMap_append]

theorem tri (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => simp
  | succ m =>
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem edges_length (n : ℕ) : (edges n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    rw [edges_succ, List.length_append, ih, List.length_map, List.length_range]
    simp only [Nat.add_sub_cancel]
    exact (tri n).symm

theorem tri_mono (j n : ℕ) (h : j < n) : j * (j - 1) / 2 + j ≤ n * (n - 1) / 2 := by
  rw [← tri j]
  apply Nat.div_le_div_right
  have h1 : j + 1 ≤ n := h
  have h2 : j ≤ n - 1 := by omega
  exact Nat.mul_le_mul h1 h2

theorem edges_get (n : ℕ) : ∀ i j : ℕ, i < j → j < n →
    (edges n)[j * (j - 1) / 2 + i]? = some (i, j) := by
  induction n with
  | zero =>
    intro i j _ hj
    omega
  | succ n ih =>
    intro i j hij hj
    rw [edges_succ]
    by_cases hjn : j < n
    · have hlt : j * (j - 1) / 2 + i < (edges n).length := by
        rw [edges_length]
        have h1 := tri_mono j n hjn
        omega
      rw [List.getElem?_append_left hlt]
      exact ih i j hij hjn
    · have hjeq : j = n := by omega
      subst hjeq
      have hge : (edges j).length ≤ j * (j - 1) / 2 + i := by
        rw [edges_length]
        omega
      rw [List.getElem?_append_right hge, edges_length]
      have e : j * (j - 1) / 2 + i - j * (j - 1) / 2 = i := by omega
      rw [e, List.getElem?_map, List.getElem?_range hij]
      rfl

def yext {M : ℕ} (x : Fin M → Bool) (i : ℕ) : Bool := if h : i < M then x ⟨i, h⟩ else false

def ev (V : ℕ) (y : ℕ → Bool) (e : ℕ × ℕ) : Bool := decide (e.2 < V) && y e.1

def wr (n V : ℕ) {M : ℕ} (x : Fin M → Bool) : List Bool := (edges n).map (ev V (yext x))

theorem wr_length (n V : ℕ) {M : ℕ} (x : Fin M → Bool) : (wr n V x).length = n.choose 2 := by
  rw [wr, List.length_map, edges_length, Nat.choose_two_right]

theorem wr_get (n V : ℕ) {M : ℕ} (x : Fin M → Bool) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (wr n V x).getD (j * (j - 1) / 2 + i) false = (decide (j < V) && yext x i) := by
  rw [wr, List.getD_eq_getElem?_getD, List.getElem?_map, edges_get n i j hij hj]
  rfl

theorem yext_true {M : ℕ} (x : Fin M → Bool) (i : ℕ) (h : yext x i = true) :
    ∃ hi : i < M, x ⟨i, hi⟩ = true := by
  unfold yext at h
  by_cases hi : i < M
  · rw [dif_pos hi] at h
    exact ⟨hi, h⟩
  · rw [dif_neg hi] at h
    exact absurd h (by simp)

theorem clique_iff (n k : ℕ) (hk : 3 ≤ k) (hn : 2 * k ≤ n + 1) (x : Fin (2 * k - 3) → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (wr n (2 * k - 2) x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      k - 1 ≤ (Finset.univ.filter fun i : Fin (2 * k - 3) => x i = true).card := by
  classical
  constructor
  · rintro ⟨S, hcard, hS⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := Finset.max'_mem S hne
    have key : ∀ i ∈ S.erase (S.max' hne), ∃ h : (i : ℕ) < 2 * k - 3, x ⟨i, h⟩ = true := by
      intro i hi
      have hiS := Finset.mem_of_mem_erase hi
      have hne' := Finset.ne_of_mem_erase hi
      have hle := Finset.le_max' S i hiS
      have hlt : (i : ℕ) < ((S.max' hne : Fin n) : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne hle hne')
      have h1 := hS i hiS _ hmem hlt
      rw [wr_get n _ x _ _ hlt (S.max' hne).isLt] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact yext_true x _ h1.2
    have hM : 0 < 2 * k - 3 := by omega
    have hcard' : (S.erase (S.max' hne)).card = k - 1 := by
      rw [Finset.card_erase_of_mem hmem, hcard]
    rw [← hcard']
    refine Finset.card_le_card_of_injOn
      (fun i => if h : (i : ℕ) < 2 * k - 3 then (⟨i, h⟩ : Fin (2 * k - 3)) else ⟨0, hM⟩) ?_ ?_
    · intro i hi
      obtain ⟨h, hx⟩ := key i hi
      have e : (if h : (i : ℕ) < 2 * k - 3 then (⟨i, h⟩ : Fin (2 * k - 3)) else ⟨0, hM⟩) = ⟨i, h⟩ :=
        dif_pos h
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (congrArg x e).trans hx⟩
    · intro i hi j hj hij
      obtain ⟨h, _⟩ := key i hi
      obtain ⟨h', _⟩ := key j hj
      have e1 : (if h : (i : ℕ) < 2 * k - 3 then (⟨i, h⟩ : Fin (2 * k - 3)) else ⟨0, hM⟩) = ⟨i, h⟩ :=
        dif_pos h
      have e2 : (if h : (j : ℕ) < 2 * k - 3 then (⟨j, h⟩ : Fin (2 * k - 3)) else ⟨0, hM⟩) = ⟨j, h'⟩ :=
        dif_pos h'
      have hij' : (⟨i, h⟩ : Fin (2 * k - 3)) = ⟨j, h'⟩ := e1.symm.trans (hij.trans e2)
      exact Fin.ext (Fin.mk.inj hij')
  · intro hcard
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
    have hlt : 2 * k - 3 < n := by omega
    have hemb : Function.Injective
        (fun i : Fin (2 * k - 3) => (⟨i, lt_trans i.isLt hlt⟩ : Fin n)) := by
      intro a b h
      exact Fin.ext (Fin.mk.inj h)
    refine ⟨insert ⟨2 * k - 3, hlt⟩
      (T.image (fun i : Fin (2 * k - 3) => (⟨i, lt_trans i.isLt hlt⟩ : Fin n))), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hemb, hTc]
      · omega
      · intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        have h2 := Fin.mk.inj ha
        have h3 := a.isLt
        omega
    · intro i hi j hj hij
      have hjle : (j : ℕ) ≤ 2 * k - 3 := by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact le_refl _
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj'
          exact le_of_lt a.isLt
      rw [wr_get n _ x _ _ hij j.isLt]
      have hi' : i ∈ T.image (fun i : Fin (2 * k - 3) => (⟨i, lt_trans i.isLt hlt⟩ : Fin n)) := by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exfalso
          have h4 : (2 * k - 3 : ℕ) < (j : ℕ) := hij
          omega
        · exact hi'
      obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hi'
      have hxa : x a = true := (Finset.mem_filter.mp (hT haT)).2
      have hy : yext x (a : ℕ) = true := by
        unfold yext
        rw [dif_pos a.isLt]
        exact hxa
      have hjV : decide ((j : ℕ) < 2 * k - 2) = true := decide_eq_true (by omega)
      show (decide ((j : ℕ) < 2 * k - 2) && yext x (a : ℕ)) = true
      rw [hjV, hy]
      rfl

section D2

variable {p : ℕ} [Fact p.Prime]

noncomputable def epoly (p V M : ℕ) (e : ℕ × ℕ) : MvPolynomial (Fin M) (ZMod p) :=
  if h : e.2 < V ∧ e.1 < M then MvPolynomial.X ⟨e.1, h.2⟩ else 0

theorem epoly_deg (V M : ℕ) (e : ℕ × ℕ) : (epoly p V M e).totalDegree ≤ 1 := by
  unfold epoly
  by_cases h : e.2 < V ∧ e.1 < M
  · rw [dif_pos h, MvPolynomial.totalDegree_X]
  · rw [dif_neg h]
    simp

theorem epoly_eval (V M : ℕ) (x : Fin M → Bool) (e : ℕ × ℕ) :
    MvPolynomial.eval (pt p x) (epoly p V M e) = bit p (ev V (yext x) e) := by
  unfold epoly ev yext
  by_cases h1 : e.2 < V
  · by_cases h2 : e.1 < M
    · rw [dif_pos ⟨h1, h2⟩, MvPolynomial.eval_X, dif_pos h2]
      simp [pt, bit, h1]
    · rw [dif_neg (fun h => h2 h.2), dif_neg h2]
      simp [bit]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [bit, h1]

theorem getD_map_rel {α β γ : Type*} (L : List α) (f : α → β) (g : α → γ) (d1 : β) (d2 : γ)
    (R : β → γ → Prop) (hd : R d1 d2) (h : ∀ a ∈ L, R (f a) (g a)) (i : ℕ) :
    R ((L.map f).getD i d1) ((L.map g).getD i d2) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map]
  cases h' : L[i]? with
  | none => simpa using hd
  | some a => simpa using h a (List.mem_of_getElem? h')

theorem init_approx (n V M l : ℕ) :
    Approximated p M l (fun x => wr n V x) (List.replicate (edges n).length 0) 0 := by
  refine ⟨(edges n).length, fun i => ((edges n).map (epoly p V M)).getD i 0, ∅, by simp,
    fun x => by simp [wr], ?_, by simp, ?_⟩
  · intro i
    have h0 : (List.replicate (edges n).length 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [h0, pow_zero]
    exact getD_map_rel (edges n) (epoly p V M) (fun _ => ()) 0 ()
      (fun P _ => P.totalDegree ≤ 1) (by simp) (fun a _ => epoly_deg V M a) i
  · intro x _ i
    exact getD_map_rel (edges n) (epoly p V M) (ev V (yext x)) 0 false
      (fun P b => MvPolynomial.eval (pt p x) P = bit p b) (by simp [bit])
      (fun a _ => epoly_eval V M x a) i

end D2

theorem core (p d n k l : ℕ) (C : Circuit) (hp : p.Prime) (hl : 1 ≤ l) (hk : 3 ≤ k)
    (hn : 2 * k ≤ n + 1)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not ∨
      g.op = GateOp.mod p)
    (hdepth : C.depth (n.choose 2) ≤ d)
    (hC : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))
    (hD : 64 * (((p - 1) * l) ^ d) ^ 2 ≤ 2 * k - 1) : 2 ^ l ≤ 4 * C.size := by
  classical
  have hfact : Fact p.Prime := Fact.mk hp
  have hops' : ∀ g ∈ C.gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp) := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hops g hg
  obtain ⟨N, F, E, -, -, hdeg, hE, hval⟩ :=
    approximated_fold (p := p) (n := 2 * k - 3) hl C.gates hops' _ _ 0
      (init_approx n (2 * k - 2) (2 * k - 3) l)
  have hB : 1 ≤ (p - 1) * l := Nat.mul_pos (by have := hp.two_le; omega) hl
  have hlen : (edges n).length = n.choose 2 := by rw [edges_length, Nat.choose_two_right]
  have hdegP : (F C.output).totalDegree ≤ ((p - 1) * l) ^ d := by
    refine le_trans (hdeg C.output) (Nat.pow_le_pow_right hB ?_)
    rw [hlen]
    exact hdepth
  have hAeq : ∀ x ∈ Eᶜ,
      MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) (F C.output) =
        if k - 1 ≤ (Finset.univ.filter fun i => x i = true).card then (1 : ZMod p) else 0 := by
    intro x hx
    have hxE : x ∉ E := Finset.mem_compl.mp hx
    have h1 : MvPolynomial.eval (pt p x) (F C.output) =
        bit p (C.eval (wr n (2 * k - 2) x)) := hval x hxE C.output
    have h3 := (hC (wr n (2 * k - 2) x) (wr_length n _ x)).trans (clique_iff n k hk hn x)
    show MvPolynomial.eval (pt p x) (F C.output) = _
    rw [h1]
    by_cases hc : k - 1 ≤ (Finset.univ.filter fun i => x i = true).card
    · rw [if_pos hc, h3.mpr hc]
      simp [bit]
    · rw [if_neg hc]
      have hfalse : C.eval (wr n (2 * k - 2) x) = false := by
        cases hev : C.eval (wr n (2 * k - 2) x)
        · rfl
        · exact absurd (h3.mp hev) hc
      rw [hfalse]
      simp [bit]
  have hW := thr_card_le (K := ZMod p) (n := 2 * k - 3) (k - 1) (((p - 1) * l) ^ d)
    (k - 2 + ((p - 1) * l) ^ d) (F C.output) hdegP Eᶜ hAeq (by omega) (by omega) (by omega)
  have hodd : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
  have hsum : ∑ i ∈ Finset.range (k - 2 + ((p - 1) * l) ^ d + 1), (2 * k - 3).choose i ≤
      4 ^ (k - 2) + ((p - 1) * l) ^ d * Nat.centralBinom (k - 2 + 1) := by
    have h := sum_choose_le (k - 2) (((p - 1) * l) ^ d)
    rw [← hodd] at h
    exact h
  have hEle : E.card ≤ 2 ^ (2 * k - 3) := by
    have h := Finset.card_le_univ E
    simpa using h
  have hcompl : Eᶜ.card + E.card = 2 ^ (2 * k - 3) := by
    rw [Finset.card_compl]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool]
    omega
  have hcb := centralBinom_sq_mul_le (k - 2 + 1)
  have h4 : (2 : ℕ) ^ (2 * k - 3) = 2 * 4 ^ (k - 2) := by
    rw [hodd, pow_succ, pow_mul]
    norm_num
    ring
  have h8 : 8 * (((p - 1) * l) ^ d * Nat.centralBinom (k - 2 + 1)) ≤ 4 * 4 ^ (k - 2) := by
    have hsq : (8 * (((p - 1) * l) ^ d * Nat.centralBinom (k - 2 + 1))) ^ 2 ≤
        (4 * 4 ^ (k - 2)) ^ 2 := by
      calc (8 * (((p - 1) * l) ^ d * Nat.centralBinom (k - 2 + 1))) ^ 2
          = 64 * (((p - 1) * l) ^ d) ^ 2 * Nat.centralBinom (k - 2 + 1) ^ 2 := by ring
        _ ≤ (2 * k - 1) * Nat.centralBinom (k - 2 + 1) ^ 2 := Nat.mul_le_mul_right _ hD
        _ = Nat.centralBinom (k - 2 + 1) ^ 2 * (2 * (k - 2 + 1) + 1) := by
            rw [mul_comm]
            congr 1
            omega
        _ ≤ 16 ^ (k - 2 + 1) := hcb
        _ = (4 * 4 ^ (k - 2)) ^ 2 := by
            rw [pow_succ, mul_pow, ← pow_mul, mul_comm (k - 2) 2, pow_mul]
            norm_num
            ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq
  have hmain : 4 ^ (k - 2) ≤ 2 * E.card := by
    have h5 : Eᶜ.card ≤ 4 ^ (k - 2) + ((p - 1) * l) ^ d * Nat.centralBinom (k - 2 + 1) :=
      hW.trans hsum
    linarith
  have hfinal : 4 ^ (k - 2) * 2 ^ l ≤ 4 ^ (k - 2) * (4 * C.size) := by
    calc 4 ^ (k - 2) * 2 ^ l ≤ 2 * E.card * 2 ^ l := Nat.mul_le_mul_right _ hmain
      _ = 2 * (E.card * 2 ^ l) := by ring
      _ ≤ 2 * ((0 + C.gates.length) * 2 ^ (2 * k - 3)) := Nat.mul_le_mul_left _ hE
      _ = 4 ^ (k - 2) * (4 * C.size) := by
          rw [h4]
          simp only [Circuit.size, zero_add]
          ring
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

theorem size_pos (n k : ℕ) (C : Circuit) (hk : 3 ≤ k) (hn : 2 * k ≤ n + 1)
    (hC : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) : 1 ≤ C.size := by
  classical
  by_contra hs
  have hg : C.gates = [] := List.length_eq_zero_iff.mp (by
    have h0 : C.size = 0 := by omega
    exact h0)
  have hev : ∀ x : Fin (2 * k - 3) → Bool,
      C.eval (wr n (2 * k - 2) x) = (wr n (2 * k - 2) x).getD C.output false := by
    intro x
    simp [Circuit.eval, Circuit.wires, hg]
  have h3 : ∀ x : Fin (2 * k - 3) → Bool,
      ((wr n (2 * k - 2) x).getD C.output false = true ↔
        k - 1 ≤ (Finset.univ.filter fun i => x i = true).card) := by
    intro x
    rw [← hev x]
    exact (hC (wr n (2 * k - 2) x) (wr_length n _ x)).trans (clique_iff n k hk hn x)
  have h1 := (h3 (fun _ => true)).mpr (by
    simp only [Finset.filter_true_of_mem, Finset.mem_univ, implies_true, Finset.card_univ,
      Fintype.card_fin]
    omega)
  unfold wr at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h1
  cases he : (edges n)[C.output]? with
  | none =>
    rw [he] at h1
    simp at h1
  | some e =>
    rw [he] at h1
    simp only [Option.map_some, Option.getD_some, ev, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨he1, _⟩ := yext_true _ _ h1.2
    have h2 := (h3 (fun i => decide ((i : ℕ) = e.1))).mp (by
      unfold wr
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, he]
      simp [ev, yext, he1, h1.1])
    have hle : (Finset.univ.filter fun i : Fin (2 * k - 3) =>
        decide ((i : ℕ) = e.1) = true).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    omega

theorem final (p d n k : ℕ) (C : Circuit) (hp : p.Prime) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hn : 2 * k ≤ n + 1)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not ∨
      g.op = GateOp.mod p)
    (hdepth : C.depth (n.choose 2) ≤ d)
    (hC : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    (2 : ℝ) ^ ((2 * (k : ℝ) - 1) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (48 * ((p : ℝ) - 1))) ≤
      2 * (C.size : ℝ) := by
  have hs : 1 ≤ C.size := size_pos n k C hk hn hC
  have hsR : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hs
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hbase : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (2 * (k : ℝ) - 1) ^ ((1 : ℝ) / (2 * (d : ℝ))) := ⟨_, rfl⟩
  rw [← hY]
  have h48 : (0 : ℝ) < 48 * ((p : ℝ) - 1) := by linarith
  by_cases hX : Y / (48 * ((p : ℝ) - 1)) ≤ 1
  · calc (2 : ℝ) ^ (Y / (48 * ((p : ℝ) - 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
      _ = 2 := Real.rpow_one 2
      _ ≤ 2 * (C.size : ℝ) := by linarith
  · have hX1 : 1 < Y / (48 * ((p : ℝ) - 1)) := lt_of_not_ge hX
    have hY48 : 48 * ((p : ℝ) - 1) < Y := (one_lt_div h48).mp hX1
    obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = Y / (48 * ((p : ℝ) - 1)) := ⟨_, rfl⟩
    rw [← hXdef] at hX1 ⊢
    have hYX : Y = X * (48 * ((p : ℝ) - 1)) := (div_eq_iff (ne_of_gt h48)).mp hXdef.symm
    have hXmul : ((p : ℝ) - 1) * X = Y / 48 := by
      rw [hYX]
      ring
    have hcX : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have hc1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hcast : (((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((⌈X⌉₊ : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_add, Nat.cast_one]
    have hq0 : (0 : ℝ) ≤ (((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hq : (((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ) < Y / 16 := by
      rw [hcast]
      calc ((p : ℝ) - 1) * ((⌈X⌉₊ : ℝ) + 1) < ((p : ℝ) - 1) * (X + 2) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith)
        _ = Y / 48 + 2 * ((p : ℝ) - 1) := by rw [mul_add, hXmul]; ring
        _ < Y / 16 := by linarith
    have hYpow : Y ^ (2 * d) = 2 * (k : ℝ) - 1 := by
      rw [hY]
      have he : (1 : ℝ) / (2 * (d : ℝ)) = (((2 * d : ℕ) : ℝ))⁻¹ := by
        push_cast
        rw [one_div]
      rw [he]
      exact Real.rpow_inv_natCast_pow hbase (by omega)
    have hpow : ((((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ)) ^ (2 * d) < (Y / 16) ^ (2 * d) :=
      pow_lt_pow_left₀ hq hq0 (by omega)
    have h16 : (256 : ℝ) ≤ (16 : ℝ) ^ (2 * d) := by
      calc (256 : ℝ) = 16 ^ 2 := by norm_num
        _ ≤ 16 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlt : 256 * ((((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ)) ^ (2 * d) ≤ 2 * (k : ℝ) - 1 := by
      rw [div_pow, hYpow] at hpow
      have h16pos : (0 : ℝ) < (16 : ℝ) ^ (2 * d) := by positivity
      rw [lt_div_iff₀ h16pos] at hpow
      have hnn : (0 : ℝ) ≤ ((((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ)) ^ (2 * d) := pow_nonneg hq0 _
      nlinarith
    have hnat : 64 * (((p - 1) * (⌈X⌉₊ + 1)) ^ d) ^ 2 ≤ 2 * k - 1 := by
      have h1 : ((64 * (((p - 1) * (⌈X⌉₊ + 1)) ^ d) ^ 2 : ℕ) : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ)) ^ (2 * d) := pow_nonneg hq0 _
        have e1 : ((64 * (((p - 1) * (⌈X⌉₊ + 1)) ^ d) ^ 2 : ℕ) : ℝ) =
            64 * ((((p - 1) * (⌈X⌉₊ + 1) : ℕ) : ℝ)) ^ (2 * d) := by
          push_cast
          rw [← pow_mul, mul_comm d 2]
        have e2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [e1, e2]
        linarith
      exact_mod_cast h1
    have hcore := core p d n k (⌈X⌉₊ + 1) C hp (by omega) hk hn hops hdepth hC hnat
    have h2 : (2 : ℝ) ^ (⌈X⌉₊ + 1) ≤ 4 * (C.size : ℝ) := by exact_mod_cast hcore
    calc (2 : ℝ) ^ X ≤ (2 : ℝ) ^ ((⌈X⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcX
      _ = 2 ^ ⌈X⌉₊ := Real.rpow_natCast 2 _
      _ ≤ 2 * (C.size : ℝ) := by
          rw [pow_succ] at h2
          linarith

end PEqualNP.Outside.L_clb_826

theorem PEqualNP.Outside.L_clb_826 : (
  ∀ (p d n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ d → 3 ≤ k → 2 * k ≤ n + 1 →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.mod p) →
    C.depth (n.choose 2) ≤ d →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (2 : ℝ) ^ ((2 * (k : ℝ) - 1) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (48 * ((p : ℝ) - 1))) ≤ 2 * (C.size : ℝ)
  ) := by
  intro p d n k C hp hd hk hn hops hdepth hC
  exact PEqualNP.Outside.L_clb_826.final p d n k C hp hd hk hn hops hdepth hC
