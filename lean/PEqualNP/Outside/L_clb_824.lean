import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_824

open PEqualNP.CircuitLowerBounds

namespace Approx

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

end Approx

namespace T824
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

def wt (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

noncomputable def dlt (A : Finset (Fin n → Bool)) (b : Fin n → Bool) : A → K :=
  fun x => if x.1 = b then 1 else 0

theorem le_iff_bool (x b : Fin n → Bool) : x ≤ b ↔ ∀ i, b i = false → x i = false := by
  constructor
  · intro h i hb
    have := h i
    rw [hb] at this
    revert this; cases x i <;> simp
  · intro h i
    cases hb : b i
    · rw [h i hb]
    · exact le_top

theorem sum_dlt (A : Finset (Fin n → Bool)) (F : Finset (Fin n → Bool)) (x : A) :
    (∑ w ∈ F, dlt (K := K) A w) x = if x.1 ∈ F then 1 else 0 := by
  rw [Finset.sum_apply]
  simp only [dlt]
  rw [Finset.sum_ite_eq]

theorem thr_card_le (h D t : ℕ) (hn : n ≤ h + h) (ht : h + D ≤ t)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ D)
    (A : Finset (Fin n → Bool))
    (hA : ∀ x ∈ A, eval (fun i => if x i = true then (1 : K) else 0) P
        = if h ≤ wt x then 1 else 0) :
    A.card ≤ ∑ i ∈ Finset.range (t + 1), n.choose i := by
  classical
  have hwt : ∀ b : Fin n → Bool,
      (Finset.univ.filter fun i => b i = false).card + wt b = n := by
    intro b
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n => b i = false)
    simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_false] at this
    simpa [wt] using this

  have hU : ∀ b : Fin n → Bool, h ≤ wt b → dlt (K := K) A b ∈ smolW (K := K) A t := by
    intro b
    induction b using WellFoundedLT.induction with
    | _ b ih =>
    intro hb
    by_cases hbA : b ∈ A
    · set T := Finset.univ.filter fun i => b i = false
      set F := A.filter fun w => h ≤ wt w ∧ w ≤ b
      have hdeg : (P * ∏ i ∈ T, (C (-1 : K) * X i + C 1)).totalDegree ≤ t := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 := smol_affprod_deg (fun _ => (-1 : K)) (fun _ => (1 : K)) T
        have h3 : T.card + wt b = n := hwt b
        omega
      have hmem := smol_restrict_mem A t _ hdeg
      have heq : (fun x : A => eval (fun i => if x.1 i = true then (1 : K) else 0)
          (P * ∏ i ∈ T, (C (-1 : K) * X i + C 1))) = ∑ w ∈ F, dlt (K := K) A w := by
        funext x
        rw [sum_dlt, map_mul, hA x.1 x.2, smol_affprod_eval]
        have hprod : (∏ i ∈ T, ((-1 : K) * (if x.1 i = true then (1 : K) else 0) + 1)) =
            if x.1 ≤ b then 1 else 0 := by
          by_cases hx : ∀ i, b i = false → x.1 i = false
          · rw [if_pos ((le_iff_bool _ _).mpr hx)]
            refine Finset.prod_eq_one fun i hi => ?_
            have := hx i (Finset.mem_filter.mp hi).2
            simp [this]
          · rw [if_neg (fun h' => hx ((le_iff_bool _ _).mp h'))]
            push_neg at hx
            obtain ⟨i, hi1, hi2⟩ := hx
            refine Finset.prod_eq_zero (i := i) (by simp [T, hi1]) ?_
            simp [hi2]
        rw [hprod]
        simp only [F, Finset.mem_filter, x.2, true_and]
        split_ifs <;> simp_all
      have hbF : b ∈ F := by simp [F, hbA, hb]
      rw [heq, ← Finset.add_sum_erase F _ hbF] at hmem
      have hrest : ∑ w ∈ F.erase b, dlt (K := K) A w ∈ smolW (K := K) A t := by
        refine Submodule.sum_mem _ fun w hw => ?_
        obtain ⟨hwb, hwF⟩ := Finset.mem_erase.mp hw
        obtain ⟨-, hw1, hw2⟩ := Finset.mem_filter.mp hwF
        exact ih w (lt_of_le_of_ne hw2 hwb) hw1
      have := Submodule.sub_mem _ hmem hrest
      simpa using this
    · have : dlt (K := K) A b = 0 := by
        funext x
        simp only [dlt, Pi.zero_apply]
        rw [if_neg]
        rintro rfl
        exact hbA x.2
      rw [this]
      exact Submodule.zero_mem _

  have hL : ∀ b : Fin n → Bool, wt b < h → dlt (K := K) A b ∈ smolW (K := K) A t := by
    intro b
    induction b using WellFoundedGT.induction with
    | _ b ih =>
    intro hb
    by_cases hbA : b ∈ A
    · set T := Finset.univ.filter fun i => b i = true
      set F := A.filter fun w => wt w < h ∧ b ≤ w
      have hdeg : ((1 - P) * ∏ i ∈ T, (C (1 : K) * X i + C 0)).totalDegree ≤ t := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 := smol_affprod_deg (fun _ => (1 : K)) (fun _ => (0 : K)) T
        have h2 : (1 - P).totalDegree ≤ D := by
          refine (totalDegree_sub _ _).trans (max_le ?_ hP)
          rw [totalDegree_one]; exact Nat.zero_le _
        have h3 : T.card = wt b := rfl
        omega
      have hmem := smol_restrict_mem A t _ hdeg
      have heq : (fun x : A => eval (fun i => if x.1 i = true then (1 : K) else 0)
          ((1 - P) * ∏ i ∈ T, (C (1 : K) * X i + C 0))) = ∑ w ∈ F, dlt (K := K) A w := by
        funext x
        rw [sum_dlt, map_mul, map_sub, map_one, hA x.1 x.2, smol_affprod_eval]
        have hprod : (∏ i ∈ T, ((1 : K) * (if x.1 i = true then (1 : K) else 0) + 0)) =
            if b ≤ x.1 then 1 else 0 := by
          by_cases hx : ∀ i, x.1 i = false → b i = false
          · rw [if_pos ((le_iff_bool _ _).mpr hx)]
            refine Finset.prod_eq_one fun i hi => ?_
            have hbi := (Finset.mem_filter.mp hi).2
            cases hxi : x.1 i
            · have := hx i hxi; rw [this] at hbi; exact absurd hbi (by simp)
            · simp
          · rw [if_neg (fun h' => hx ((le_iff_bool _ _).mp h'))]
            push_neg at hx
            obtain ⟨i, hi1, hi2⟩ := hx
            have hi2' : b i = true := by simpa using hi2
            refine Finset.prod_eq_zero (i := i) (by simp [T, hi2']) ?_
            simp [hi1]
        rw [hprod]
        simp only [F, Finset.mem_filter, x.2, true_and]
        by_cases h1 : h ≤ wt x.1 <;> by_cases h2 : b ≤ x.1 <;> simp [h1, h2] <;> omega
      have hbF : b ∈ F := by simp [F, hbA, hb]
      rw [heq, ← Finset.add_sum_erase F _ hbF] at hmem
      have hrest : ∑ w ∈ F.erase b, dlt (K := K) A w ∈ smolW (K := K) A t := by
        refine Submodule.sum_mem _ fun w hw => ?_
        obtain ⟨hwb, hwF⟩ := Finset.mem_erase.mp hw
        obtain ⟨-, hw1, hw2⟩ := Finset.mem_filter.mp hwF
        exact ih w (lt_of_le_of_ne hw2 (Ne.symm hwb)) hw1
      have := Submodule.sub_mem _ hmem hrest
      simpa using this
    · have : dlt (K := K) A b = 0 := by
        funext x
        simp only [dlt, Pi.zero_apply]
        rw [if_neg]
        rintro rfl
        exact hbA x.2
      rw [this]
      exact Submodule.zero_mem _
  have hD : ∀ f : A → K, f ∈ smolW (K := K) A t := by
    intro f
    have hf : f = ∑ a : A, f a • dlt (K := K) A a.1 := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, dlt]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        rw [if_neg (fun h => hax (Subtype.ext h).symm), mul_zero]
      · simp
    rw [hf]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    by_cases ha : h ≤ wt a.1
    · exact hU a.1 ha
    · exact hL a.1 (by omega)
  have htop : smolW (K := K) A t = ⊤ := Submodule.eq_top_iff'.mpr hD
  calc A.card = Module.finrank K (A → K) := by simp
    _ = Module.finrank K (smolW (K := K) A t) := by rw [htop, finrank_top]
    _ ≤ ((Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ t).image
          (smolE (K := K) A)).card := finrank_span_finset_le_card _
    _ ≤ (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ t).card :=
        Finset.card_image_le
    _ ≤ _ := smol_card_filter_le n _

end
end T824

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

theorem tri_lt_succ (j i : ℕ) (hij : i < j) : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
  have h1 : j * (j - 1) / 2 = j.choose 2 := (Nat.choose_two_right j).symm
  have h2 : (j + 1) * j / 2 = (j + 1).choose 2 := by
    rw [Nat.choose_two_right]; simp
  have h3 : (j + 1).choose 2 = j.choose 1 + j.choose 2 := Nat.choose_succ_succ j 1
  rw [h1, h2, h3, Nat.choose_one_right]
  omega

theorem tri_le (j j' : ℕ) (h : j ≤ j') : (j + 1) * j / 2 ≤ j' * (j' - 1) / 2 + j' := by
  have h1 : j' * (j' - 1) / 2 = j'.choose 2 := (Nat.choose_two_right j').symm
  have h2 : (j + 1) * j / 2 = (j + 1).choose 2 := by
    rw [Nat.choose_two_right]; simp
  have h3 : (j' + 1).choose 2 = j'.choose 1 + j'.choose 2 := Nat.choose_succ_succ j' 1
  have h4 : (j + 1).choose 2 ≤ (j' + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [h1, h2]
  rw [Nat.choose_one_right] at h3
  omega

theorem tri_le' (j j' : ℕ) (h : j + 1 ≤ j') : (j + 1) * j / 2 ≤ j' * (j' - 1) / 2 := by
  have h1 : j' * (j' - 1) / 2 = j'.choose 2 := (Nat.choose_two_right j').symm
  have h2 : (j + 1) * j / 2 = (j + 1).choose 2 := by
    rw [Nat.choose_two_right]; simp
  rw [h1, h2]
  exact Nat.choose_le_choose 2 h

theorem tri_inj (i j i' j' : ℕ) (hij : i < j) (hij' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : j = j' ∧ i = i' := by
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with h | h | h
    · have := tri_lt_succ j i hij
      have := tri_le' j j' h
      omega
    · exact h
    · have := tri_lt_succ j' i' hij'
      have := tri_le' j' j h
      omega
  subst hjj
  exact ⟨rfl, by omega⟩

theorem tri_lt_choose (n i j : ℕ) (hij : i < j) (hj : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  have := tri_lt_succ j i hij
  have h2 : (j + 1) * j / 2 = (j + 1).choose 2 := by
    rw [Nat.choose_two_right]; simp
  have h4 : (j + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

open Classical in

noncomputable def src (M e : ℕ) : ℕ :=
  if h : ∃ ij : ℕ × ℕ, ij.1 < ij.2 ∧ ij.2 ≤ M ∧ e = ij.2 * (ij.2 - 1) / 2 + ij.1
  then h.choose.1 else M

theorem src_in (M i j : ℕ) (hij : i < j) (hj : j ≤ M) : src M (j * (j - 1) / 2 + i) = i := by
  classical
  have hex : ∃ ij : ℕ × ℕ, ij.1 < ij.2 ∧ ij.2 ≤ M ∧
      j * (j - 1) / 2 + i = ij.2 * (ij.2 - 1) / 2 + ij.1 := ⟨(i, j), hij, hj, rfl⟩
  unfold src
  rw [dif_pos hex]
  obtain ⟨h1, -, h3⟩ := hex.choose_spec
  exact ((tri_inj _ _ _ _ hij h1 h3).2).symm

theorem src_out (M i j : ℕ) (hij : i < j) (hj : M < j) : src M (j * (j - 1) / 2 + i) = M := by
  classical
  unfold src
  rw [dif_neg]
  rintro ⟨⟨i', j'⟩, h1, h2, h3⟩
  have := (tri_inj _ _ _ _ hij h1 h3).1
  simp only at this h2
  omega

noncomputable def proj (M N : ℕ) (y : Fin M → Bool) : List Bool :=
  List.ofFn fun e : Fin N => if hs : src M e.1 < M then y ⟨src M e.1, hs⟩ else false

theorem proj_getD (M N : ℕ) (y : Fin M → Bool) (e : ℕ) :
    (proj M N y).getD e false =
      if h : e < N ∧ src M e < M then y ⟨src M e, h.2⟩ else false := by
  unfold proj
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases he : e < N
  · by_cases hs : src M e < M
    · simp [he, hs, List.ofFnNthVal]
    · simp [he, hs, List.ofFnNthVal]
  · simp [he, List.ofFnNthVal]

theorem approximated_proj {p : ℕ} [Fact p.Prime] (M N l : ℕ) :
    Approx.Approximated p M l (proj M N) (List.replicate N 0) 0 := by
  classical
  refine ⟨N, fun e => if h : e < N ∧ src M e < M then MvPolynomial.X ⟨src M e, h.2⟩ else 0, ∅,
    by simp, fun y => by simp [proj], ?_, by simp, ?_⟩
  · intro i
    have : (List.replicate N 0).getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [this, pow_zero]
    dsimp only
    by_cases h : i < N ∧ src M i < M
    · rw [dif_pos h]; simp
    · rw [dif_neg h]; simp
  · intro y _ e
    rw [proj_getD]
    dsimp only
    by_cases h : e < N ∧ src M e < M
    · rw [dif_pos h, dif_pos h]; simp [Approx.pt, Approx.bit]
    · rw [dif_neg h, dif_neg h]; simp [Approx.bit]

theorem clique_iff (n k M : ℕ) (hk : 3 ≤ k) (hM : M + 1 = 2 * k - 1) (hn : 2 * k ≤ n + 1)
    (y : Fin M → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (proj M (n.choose 2) y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      k - 1 ≤ T824.wt y := by
  classical
  have key : ∀ (i j : ℕ) (hij : i < j) (hj : j < n),
      ((proj M (n.choose 2) y).getD (j * (j - 1) / 2 + i) false = true ↔
        ∃ h : j ≤ M, y ⟨i, by omega⟩ = true) := by
    intro i j hij hj
    rw [proj_getD]
    have hlt := tri_lt_choose n i j hij hj
    by_cases hjM : j ≤ M
    · have hs := src_in M i j hij hjM
      have hc : j * (j - 1) / 2 + i < n.choose 2 ∧ src M (j * (j - 1) / 2 + i) < M := by
        rw [hs]; omega
      rw [dif_pos hc]
      simp only [hjM, exists_true_left]
      have : (⟨src M (j * (j - 1) / 2 + i), hc.2⟩ : Fin M) = ⟨i, by omega⟩ := Fin.ext hs
      rw [this]
    · have hs := src_out M i j hij (by omega)
      rw [dif_neg (by rw [hs]; omega)]
      simp [hjM]
  have hMpos : 0 < M := by omega
  constructor
  · rintro ⟨S, hSc, hS⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hlow : ∀ s ∈ S.erase m, (s : ℕ) < M ∧ ∃ h : (s : ℕ) < M, y ⟨s, h⟩ = true := by
      intro s hs
      obtain ⟨hsm, hsS⟩ := Finset.mem_erase.mp hs
      have hslt : s < m := lt_of_le_of_ne (S.le_max' s hsS) hsm
      have := (key s m hslt m.2).mp (hS s hsS m (S.max'_mem hne) hslt)
      obtain ⟨hmM, hy⟩ := this
      have : (s : ℕ) < M := lt_of_lt_of_le hslt hmM
      exact ⟨this, this, hy⟩
    have hcard : (S.erase m).card = k - 1 := by
      rw [Finset.card_erase_of_mem (S.max'_mem hne), hSc]
    rw [← hcard]
    unfold T824.wt
    refine Finset.card_le_card_of_injOn (fun v : Fin n => (⟨v.1 % M, Nat.mod_lt _ hMpos⟩ : Fin M))
      ?_ ?_
    · intro s hs
      obtain ⟨hsM, hsM', hy⟩ := hlow s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have : (⟨s.1 % M, Nat.mod_lt _ hMpos⟩ : Fin M) = ⟨s, hsM⟩ := Fin.ext (Nat.mod_eq_of_lt hsM)
      rw [this]; exact hy
    · intro a ha b hb hab
      have ha' := (hlow a ha).1
      have hb' := (hlow b hb).1
      simp only [Fin.mk.injEq] at hab
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
      exact Fin.ext hab
  · intro hw
    set U := (Finset.univ : Finset (Fin n)).filter fun v =>
      v.1 = M ∨ ∃ h : v.1 < M, y ⟨v.1, h⟩ = true
    have hMn : M < n := by omega
    have hMU : (⟨M, hMn⟩ : Fin n) ∈ U := by simp [U]
    have hU : k ≤ U.card := by
      rw [← Finset.card_erase_add_one hMU]
      have : k - 1 ≤ (U.erase ⟨M, hMn⟩).card := by
        refine le_trans hw ?_
        unfold T824.wt
        refine Finset.card_le_card_of_injOn (fun i : Fin M => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
          simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff, U,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Or.inr ⟨i.2, hi⟩, ?_⟩
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · intro a _ b _ hab
          simp only [Fin.mk.injEq] at hab
          exact Fin.ext hab
      omega
    obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq hU
    refine ⟨S, hSc, fun i hi j hj hij => ?_⟩
    have hi' := hSU hi
    have hj' := hSU hj
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj'
    have hjM : (j : ℕ) ≤ M := by
      rcases hj' with h | ⟨h, -⟩ <;> omega
    rw [key i j hij j.2]
    refine ⟨hjM, ?_⟩
    rcases hi' with h | ⟨h, hy⟩
    · omega
    · exact hy

theorem final_arith (M D Z A E s l c : ℕ) (hZ : 0 < Z) (hAE : A + E = Z)
    (hE : E * 2 ^ l ≤ s * Z) (hA : 2 * A ≤ Z + 2 * (D + 1) * c)
    (hc : c ^ 2 * (M + 1) ≤ Z ^ 2) (hD : 16 * (1 + D) ^ 2 ≤ M + 1) :
    2 ^ l ≤ 4 * s := by
  have h1 : (4 * (D + 1) * c) ^ 2 ≤ Z ^ 2 := by
    calc (4 * (D + 1) * c) ^ 2 = 16 * (1 + D) ^ 2 * c ^ 2 := by ring
      _ ≤ (M + 1) * c ^ 2 := Nat.mul_le_mul_right _ hD
      _ = c ^ 2 * (M + 1) := by ring
      _ ≤ Z ^ 2 := hc
  have h2 : 4 * (D + 1) * c ≤ Z := (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have h3 : Z ≤ 4 * E := by nlinarith
  have h4 : Z * 2 ^ l ≤ Z * (4 * s) := by
    calc Z * 2 ^ l ≤ 4 * E * 2 ^ l := Nat.mul_le_mul_right _ h3
      _ = 4 * (E * 2 ^ l) := by ring
      _ ≤ 4 * (s * Z) := Nat.mul_le_mul_left _ hE
      _ = Z * (4 * s) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hZ

end PEqualNP.Outside.L_clb_824

open PEqualNP.Outside.L_clb_824 in
theorem PEqualNP.Outside.L_clb_824 : ∀ (p l d n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), p.Prime → 1 ≤ l → 3 ≤ k → 2 * k ≤ n + 1 →
  16 * (1 + ((p - 1) * l) ^ d) ^ 2 ≤ 2 * k - 1 →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.mod p) →
  C.depth (n.choose 2) ≤ d →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval x = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  2 ^ l ≤ 4 * C.size := by
  intro p l d n k C hp hl hk hkn hD hops hdep hspec
  classical
  have : Fact p.Prime := ⟨hp⟩
  set M := 2 * (k - 1) with hMdef
  have hgates : ∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not,
      PEqualNP.CircuitLowerBounds.GateOp.mod p} : Set PEqualNP.CircuitLowerBounds.GateOp) := by
    intro g hg
    rcases hops g hg with h | h | h | h <;> simp [h]
  obtain ⟨N2, F, E, -, -, hdeg, hE, hval⟩ :=
    Approx.approximated_fold (p := p) (n := M) hl C.gates hgates _ _ 0 (approximated_proj M (n.choose 2) l)
  have hB : 1 ≤ (p - 1) * l := Nat.mul_pos (by have := hp.two_le; omega) hl
  set D := ((p - 1) * l) ^ d with hDdef
  have hPdeg : (F C.output).totalDegree ≤ D := by
    refine le_trans (hdeg C.output) (Nat.pow_le_pow_right hB ?_)
    exact hdep
  have hM1 : M + 1 = 2 * k - 1 := by omega

  have hagree : ∀ y ∈ (Finset.univ \ E : Finset (Fin M → Bool)),
      MvPolynomial.eval (fun i => if y i = true then (1 : ZMod p) else 0) (F C.output) =
        if k - 1 ≤ T824.wt y then 1 else 0 := by
    intro y hy
    have hyE : y ∉ E := (Finset.mem_sdiff.mp hy).2
    have := hval y hyE C.output
    have hlen : (proj M (n.choose 2) y).length = n.choose 2 := by simp [proj]
    have hc := hspec (proj M (n.choose 2) y) hlen
    rw [clique_iff n k M hk hM1 hkn y] at hc
    have hev : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (proj M (n.choose 2) y)).getD C.output false = C.eval (proj M (n.choose 2) y) := rfl
    rw [hev] at this
    unfold Approx.pt at this
    rw [this]
    unfold Approx.bit
    by_cases hw : k - 1 ≤ T824.wt y
    · rw [if_pos (hc.mpr hw), if_pos hw]
    · rw [if_neg (fun h => hw (hc.mp h)), if_neg hw]
  have hcard := T824.thr_card_le (K := ZMod p) (k - 1) D ((k - 1) + D) (by omega) le_rfl
    (F C.output) hPdeg _ hagree
  have hsum := avg_sum_choose_le M D
  rw [show M / 2 = k - 1 by omega] at hsum
  have hmid := avg_middle_sq_le M
  rw [show M / 2 = k - 1 by omega] at hmid
  have hAE : (Finset.univ \ E : Finset (Fin M → Bool)).card + E.card = 2 ^ M := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)]
    simp
  have hE' : E.card * 2 ^ l ≤ C.size * 2 ^ M := by
    simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hE
  exact final_arith M D (2 ^ M) _ E.card C.size l (M.choose (k - 1)) (by positivity) hAE hE'
    (by omega) hmid (by omega)
