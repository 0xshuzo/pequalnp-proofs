import Mathlib
import PEqualNP.Defs



namespace PEqualNP.Outside.L_clb_827_aux.Floor.Approx

open PEqualNP.CircuitLowerBounds

variable {p : ℕ} [Fact p.Prime]


theorem half_subsets {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) :
    (Finset.univ.filter fun S : Finset ι => ∑ j ∈ S, v j = 0).card * 2  ≤ 
      2 ^ Fintype.card ι := by
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  set Z := Finset.univ.filter fun S : Finset ι => ∑ j ∈ S, v j = 0 with hZ
  have h1 : Z.card  ≤  Zᶜ.card := by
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
          if y x = 0 then 0 else 1).card * 2 ^ l  ≤  Fintype.card X := by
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
          if y x = 0 then 0 else 1).card * 2 ^ l  ≤  N := by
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
      calc _  ≤  (Fintype.piFinset (fun _ : Fin l => Z)).card * 2 ^ l :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = (Z.card * 2) ^ l := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_pow]
        _  ≤  N := by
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
          if y x = 0 then 0 else 1).card * 2 ^ l  ≤  ∑ _x : X, N :=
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
    (1 - a).totalDegree  ≤  a.totalDegree :=
  le_trans (MvPolynomial.totalDegree_sub _ _) (by simp)

theorem deg_list_sum {n : ℕ} (L : List ℕ) (F : ℕ → MvPolynomial (Fin n) (ZMod p)) (D : ℕ)
    (h : ∀ i ∈ L, (F i).totalDegree  ≤  D) : (L.map F).sum.totalDegree  ≤  D := by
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

theorem le_foldr_max (L : List ℕ) (a : ℕ) (h : a ∈ L) : a  ≤  L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)


theorem or_poly {n : ℕ} (l k : ℕ) (G : Fin k → MvPolynomial (Fin n) (ZMod p)) (Dg : ℕ)
    (hG : ∀ j, (G j).totalDegree  ≤  Dg) :
    ∃ (Q : MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
      Q.totalDegree  ≤  l * ((p - 1) * Dg) ∧ E.card * 2 ^ l  ≤  2 ^ n ∧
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
         ≤  ∑ _i : Fin l, (p - 1) * Dg := Finset.sum_le_sum (fun i _ => ?_)
      _ = l * ((p - 1) * Dg) := by simp
    refine le_trans (deg_one_sub _) ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    exact Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_finsetSum_le (fun j _ => hG j))


theorem gate_poly {n : ℕ} (l : ℕ) (hl : 1  ≤  l) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (F : ℕ → MvPolynomial (Fin n) (ZMod p)) (Dg : ℕ)
    (hF : ∀ i ∈ g.inputs, (F i).totalDegree  ≤  Dg) :
    ∃ (Q : MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
      Q.totalDegree  ≤  l * ((p - 1) * Dg) ∧ E.card * 2 ^ l  ≤  2 ^ n ∧
      ∀ x, x ∉ E → ∀ w : List Bool,
        (∀ i ∈ g.inputs, MvPolynomial.eval (pt p x) (F i) = bit p (w.getD i false)) →
        MvPolynomial.eval (pt p x) Q =
          bit p (g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  classical
  obtain ⟨op, inputs⟩ := g
  have hp1 : 1  ≤  p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hmono : ∀ a : ℕ, a  ≤  l * ((p - 1) * a) := fun a => by
    calc a = 1 * (1 * a) := by ring
      _  ≤  l * ((p - 1) * a) := Nat.mul_le_mul hl (Nat.mul_le_mul hp1 le_rfl)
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
    (∀ i, (F i).totalDegree  ≤  ((p - 1) * l) ^ ds.getD i 0) ∧
    E.card * 2 ^ l  ≤  m * 2 ^ n ∧
    ∀ x, x ∉ E → ∀ i, MvPolynomial.eval (pt p x) (F i) = bit p ((ws x).getD i false)

theorem approximated_step {n l : ℕ} (hl : 1  ≤  l) (ws : (Fin n → Bool) → List Bool)
    (ds : List ℕ) (m : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (h : Approximated p n l ws ds m) :
    Approximated p n l
      (fun x => ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)])
      (ds ++ [(g.inputs.map fun i => ds.getD i 0).foldr max 0 + 1]) (m + 1) := by
  classical
  obtain ⟨N, F, E, rfl, hw, hdeg, hE, hval⟩ := h
  have hB : 1  ≤  (p - 1) * l := by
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

theorem approximated_fold {n l : ℕ} (hl : 1  ≤  l) (gs : List Gate)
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
    C.size  ≤  s → C.depth n  ≤  d → 1  ≤  l →
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree  ≤  ((p - 1) * l) ^ d ∧
      (Finset.univ.filter fun x : Fin n → Bool =>
        MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) P ≠
          (if C.eval (List.ofFn x) = true then (1 : ZMod p) else 0)).card * 2 ^ l  ≤ 
        s * 2 ^ n := by
  intro p hp n s d l C hC hs hd hl
  have := Fact.mk hp
  obtain ⟨N, F, E, -, -, hdeg, hE, hval⟩ :=
    Approx.approximated_fold (p := p) (n := n) hl C.gates hC _ _ 0 (Approx.approximated_inputs n l)
  have hB : 1  ≤  (p - 1) * l := Nat.mul_pos (by have := hp.two_le; omega) hl
  refine ⟨F C.output, le_trans (hdeg C.output) (Nat.pow_le_pow_right hB hd), ?_⟩
  have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
        MvPolynomial.eval (fun i => if x i = true then (1 : ZMod p) else 0) (F C.output) ≠
          (if C.eval (List.ofFn x) = true then (1 : ZMod p) else 0)) ⊆ E := by
    intro x hx
    by_contra hxE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx (hval x hxE C.output)
  calc _  ≤  E.card * 2 ^ l := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _  ≤  (0 + C.gates.length) * 2 ^ n := hE
    _  ≤  s * 2 ^ n := Nat.mul_le_mul_right _ (by simpa [Circuit.size] using hs)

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
    (((Finset.univ.filter fun S : Finset (Fin n) => S.card  ≤  t).image (smolE A) :
      Finset (A → K)) : Set (A → K))

theorem smol_card_filter_le (n t : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card  ≤  t).card  ≤ 
      ∑ i ∈ Finset.range (t + 1), n.choose i := by
  classical
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => S.card  ≤  t) ⊆
      (Finset.range (t + 1)).biUnion fun i => Finset.powersetCard i Finset.univ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨S.card, by omega, rfl⟩
  calc _  ≤  ((Finset.range (t + 1)).biUnion fun i =>
        Finset.powersetCard i (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsub
    _  ≤  ∑ i ∈ Finset.range (t + 1), (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (t + 1), n.choose i := by simp


theorem smol_restrict_mem (A : Finset (Fin n → Bool)) (t : ℕ) (P : MvPolynomial (Fin n) K)
    (hP : P.totalDegree  ≤  t) :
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
    _  ≤  ∑ i ∈ d.support, d i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _  ≤  P.totalDegree := le_totalDegree hd
    _  ≤  t := hP

theorem smol_affprod_deg (α β : Fin n → K) (T : Finset (Fin n)) :
    (∏ i ∈ T, (C (α i) * X i + C (β i)) : MvPolynomial (Fin n) K).totalDegree  ≤  T.card := by
  calc _  ≤  ∑ i ∈ T, (C (α i) * X i + C (β i) : MvPolynomial (Fin n) K).totalDegree :=
        totalDegree_finsetProd _ _
    _  ≤  ∑ i ∈ T, 1 := Finset.sum_le_sum fun i _ => by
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
    (D : ℕ) (G : MvPolynomial (Fin n) K) (hG : G.totalDegree  ≤  D)
    (A : Finset (Fin n → Bool))
    (hA : ∀ x ∈ A, eval (fun i => if x i = true then (1 : K) else 0) G
        = ∏ i, (if x i = true then ω else 1)) :
    A.card  ≤  ∑ i ∈ Finset.range (n / 2 + D + 1), n.choose i := by
  classical
  have hω' : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  
  have hB : ∀ S : Finset (Fin n),
      (fun x : A => ∏ i ∈ S, (if x.1 i = true then ω else 1)) ∈ smolW (K := K) A (n / 2 + D) := by
    intro S
    by_cases hS : S.card  ≤  n / 2
    · have h := smol_restrict_mem A (n / 2 + D) (∏ i ∈ S, (C (ω - 1) * X i + C 1))
        ((smol_affprod_deg _ _ S).trans (by omega))
      convert h using 1
      funext x
      rw [smol_affprod_eval]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · have hdeg : (G * ∏ i ∈ Sᶜ, (C (ω⁻¹ - 1) * X i + C 1)).totalDegree  ≤  n / 2 + D := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 := smol_affprod_deg (fun _ => ω⁻¹ - 1) (fun _ => (1 : K)) Sᶜ
        have h2 : Sᶜ.card = n - S.card := by simp [Finset.card_compl]
        have h3 : S.card  ≤  n := by simpa using Finset.card_le_univ S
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
    _  ≤  ((Finset.univ.filter fun S : Finset (Fin n) => S.card  ≤  n / 2 + D).image
          (smolE (K := K) A)).card := finrank_span_finset_le_card _
    _  ≤  (Finset.univ.filter fun S : Finset (Fin n) => S.card  ≤  n / 2 + D).card :=
        Finset.card_image_le
    _  ≤  _ := smol_card_filter_le n _

end

end PEqualNP.Outside.L_clb_827_aux.Floor

namespace PEqualNP.Outside.L_clb_827_aux.Floor
open PEqualNP.CircuitLowerBounds MvPolynomial
theorem centralBinom_sq_mul_le (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1)  ≤  16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have h : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))  ≤ 
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [hrec]
        _ = ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) * (4 * (2 * m + 1) * (2 * m + 3)) := by ring
        _  ≤  16 ^ m * (4 * (2 * m + 1) * (2 * m + 3)) := Nat.mul_le_mul_right _ ih
        _  ≤  16 ^ m * (16 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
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
theorem avg_sum_lower_half (n h : ℕ) (hh : 2 * h  ≤  n) :
    2 * ∑ i ∈ Finset.range h, n.choose i  ≤  2 ^ n := by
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
    _  ≤  ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ n := Nat.sum_range_choose n


theorem avg_sum_extend (n h k : ℕ) :
    ∑ i ∈ Finset.range (h + k), n.choose i  ≤ 
      ∑ i ∈ Finset.range h, n.choose i + k * n.choose (n / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    have := Nat.choose_le_middle (h + k) n
    calc _  ≤  ∑ i ∈ Finset.range h, n.choose i + k * n.choose (n / 2) + n.choose (n / 2) :=
          Nat.add_le_add ih this
      _ = _ := by ring


theorem avg_sum_choose_le (n D : ℕ) :
    2 * ∑ i ∈ Finset.range (n / 2 + D + 1), n.choose i  ≤ 
      2 ^ n + 2 * (D + 1) * n.choose (n / 2) := by
  have h1 := avg_sum_extend n (n / 2) (D + 1)
  have h2 := avg_sum_lower_half n (n / 2) (by omega)
  rw [add_assoc]
  calc _  ≤  2 * (∑ i ∈ Finset.range (n / 2), n.choose i + (D + 1) * n.choose (n / 2)) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 * ∑ i ∈ Finset.range (n / 2), n.choose i + 2 * (D + 1) * n.choose (n / 2) := by ring
    _  ≤  _ := Nat.add_le_add_right h2 _


theorem avg_middle_sq_le (n : ℕ) : (n.choose (n / 2)) ^ 2 * (n + 1)  ≤  (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h := centralBinom_sq_mul_le m
    rw [show 2 * m / 2 = m by omega]
    rw [Nat.centralBinom] at h
    calc _  ≤  16 ^ m := h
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
    have h6 : ((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) * 4  ≤  (2 ^ (2 * m + 1)) ^ 2 * 4 := by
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
    (C 1 - C 2 * F : MvPolynomial (Fin n) (ZMod p)).totalDegree  ≤  F.totalDegree := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]


theorem wordFloor (p l d n : ℕ) (T : Circuit) (flip : Bool)
    (hp : p.Prime) (hn2 : p ≠ 2) (hl : 1  ≤  l)
    (hsmall : 16 * (1 + ((p-1)*l)^d)^2  ≤  n+1)
    (hops : ∀ g ∈ T.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp))
    (N : ℕ) (W : (Fin n → Bool) → List Bool) (len : ∀ x, (W x).length=N)
    (seed : ∀ i, ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree  ≤  1 ∧
      ∀ x, eval (Approx.pt p x) Q = Approx.bit p ((W x).getD i false))
    (hd : T.depth N  ≤  d)
    (hc : ∀ x : Fin n → Bool, T.eval (W x) = (decide ((List.ofFn x).count true % 2 = 1) != flip)) :
    2^l  ≤  4*T.size := by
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
  have hB : 1  ≤  (p-1)*l := Nat.mul_pos (by have := hp.two_le; omega) hl
  have deg : (F T.output).totalDegree  ≤  ((p-1)*l)^d :=
    (degAll T.output).trans (Nat.pow_le_pow_right hB hd)
  let FF := F T.output
  have cost : E.card * 2^l  ≤  T.size * 2^n := by simpa [Circuit.size] using cost0
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hn2)⟩
  let A := (Finset.univ : Finset (Fin n → Bool)) \ E
  let G := if flip then (1 - FF) else FF
  have dg : G.totalDegree  ≤  FF.totalDegree := by
    cases flip
    · exact le_rfl
    · exact (totalDegree_sub _ _).trans (by simp)
  have eq (x : Fin n → Bool) (hx : x ∈ A) :
      eval (fun i => if x i = true then (1 : ZMod p) else 0) G =
        (if decide ((List.ofFn x).count true % 2 = 1) = true then 1 else 0) := by
    have good : eval (fun i => if x i = true then (1 : ZMod p) else 0) FF =
        (if T.eval (W x) = true then 1 else 0) := here x (Finset.mem_sdiff.mp hx).2 T.output
    rw [hc x] at good
    dsimp only [G]
    generalize decide ((List.ofFn x).count true % 2 = 1) = b at good ⊢
    cases flip <;> cases b <;> simp at good ⊢ <;> simp [good]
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
  change 16 * (1+D)^2  ≤  n+1 at hsmall
  let c := n.choose (n/2)
  have root : (4*((D+1)*c))^2  ≤  (2^n)^2 := calc
    _ = (16 * (1+D)^2) * c^2 := by ring
    _  ≤  (n+1) * c^2 := Nat.mul_le_mul_right _ hsmall
    _ = c^2 * (n+1) := Nat.mul_comm _ _
    _  ≤  _ := hmid
  have h4 : 4*((D+1)*c)  ≤  2^n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp root
  have h2 : 2*A.card  ≤  2^n + 2*((D+1)*c) := by
    apply (Nat.mul_le_mul_left 2 hcard).trans
    convert hsum using 1 <;> dsimp [c] <;> ring
  have elow : 2^n  ≤  4*E.card := by omega
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < 2 ^ n)).mp
  calc
    2^l * 2^n  ≤  2^l * (4*E.card) := Nat.mul_le_mul_left _ elow
    _ = 4*(E.card * 2^l) := by ring
    _  ≤  4*(T.size * 2^n) := Nat.mul_le_mul_left _ cost
    _ = 4*T.size*2^n := by ring

end PEqualNP.Outside.L_clb_827_aux.Floor

namespace PEqualNP.Outside.L_clb_827_aux.HalfLayerBranchCover

namespace HalfLayerMass
theorem fixedEdges (e M r : Nat) (half : 2*(r+e)  ≤  M+e) :
    2^e * M.choose r  ≤  (M+e).choose (r+e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have prev := ih (by omega)
    have pas := Nat.add_one_mul_choose_eq (M+e) (r+e)
    have side : 2*(r+e+1)  ≤  M+e+1 := by omega
    have lift := Nat.mul_le_mul_right ((M+e).choose (r+e)) side
    have step : 2*(M+e).choose (r+e)  ≤  (M+e+1).choose (r+e+1) := by
      apply (Nat.mul_le_mul_right_iff (show 0 < r+e+1 by omega)).mp
      calc
        _ = (2*(r+e+1)) * (M+e).choose (r+e) := by ac_rfl
        _  ≤  _ := lift
        _ = _ := pas
    calc
      _ = 2*(2^e*M.choose r) := by rw [Nat.pow_succ']; ac_rfl
      _  ≤  _ := Nat.mul_le_mul_left 2 prev
      _  ≤  _ := step

end HalfLayerMass

namespace HybridCapacity
open Finset
variable {E : Type} [DecidableEq E]

def offFamily (U : Finset E) (m : Nat) (w : Finset E) :=
  (U.powersetCard m).filter fun g => Disjoint g w

theorem off_cap (U w : Finset E) {m d : Nat} (half : U.card=2*m) (dm : d ≤ m)
    (wu : w ⊆ U) (wide : d  ≤  w.card) :
    2^d*(offFamily U m w).card  ≤  U.card.choose m := by
  obtain ⟨z,zw,sz⟩ := exists_subset_card_eq wide
  have zu := zw.trans wu
  have sub : offFamily U m w ⊆ (U \ z).powersetCard m := by
    intro g hg
    obtain ⟨legal,disj⟩ := mem_filter.mp hg
    obtain ⟨gu,gm⟩ := mem_powersetCard.mp legal
    exact mem_powersetCard.mpr ⟨fun e he => mem_sdiff.mpr ⟨gu he,fun ez => disjoint_left.mp disj he (zw ez)⟩,gm⟩
  have cap := card_le_card sub
  rw [card_powersetCard,card_sdiff_of_subset zu,sz] at cap
  have up : U.card-d+d=U.card := by omega
  have down : m-d+d=m := by omega
  have symm : (U.card-d).choose m = (U.card-d).choose (m-d) := by
    have h := Nat.choose_symm (show m ≤ U.card-d by omega)
    have eq : U.card-d-m=m-d := by omega
    simpa only [eq] using h.symm
  rw [symm] at cap
  have final := HalfLayerMass.fixedEdges d (U.card-d) (m-d) (by omega)
  rw [up,down] at final
  exact (Nat.mul_le_mul_left _ cap).trans final


theorem short (U : Finset E) {m d b : Nat} (half : U.card=2*m) (dm : d ≤ m)
    (H : Finset (Finset E)) (inside : H⊆U.powersetCard m)
    (w : Fin b → Finset E) (within : ∀ i, w i ⊆ U)
    (reject : ∀ g∈H, ∃ i, Disjoint g (w i))
    (density : b*U.card.choose m < 2^d*H.card) : ∃ i, (w i).card < d := by
  classical
  by_contra! large
  have cover : H ⊆ univ.biUnion (fun i => offFamily U m (w i)) := by
    intro g hg
    obtain ⟨i,miss⟩ := reject g hg
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨inside hg,miss⟩⟩
  have cap : 2^d*H.card  ≤  b*U.card.choose m := calc
    _  ≤  2^d*(∑ i, (offFamily U m (w i)).card) :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ i, 2^d*(offFamily U m (w i)).card := Finset.mul_sum ..
    _  ≤  ∑ _i : Fin b, U.card.choose m := sum_le_sum fun i _ => off_cap U _ half dm (within i) (large i)
    _ = _ := by simp
  omega


def accepts {a b : Nat} (w : Fin a → Fin b → Finset E) (g : Finset E) : Prop :=
  ∃ i, ∀ j, ¬ Disjoint g (w i j)

theorem joint (U C : Finset E) (m : Nat) {a b : Nat} (w : Fin a → Fin b → Finset E)
    (pick : Fin a → Fin b) (cu : C ⊆ U) (cm : C.card  ≤  m)
    (cw : Disjoint C (univ.biUnion (fun i => w i (pick i)))) :
    let W := univ.biUnion (fun i => w i (pick i))
    ((U \ W).card-C.card).choose (m-C.card)  ≤ 
      ((U.powersetCard m).filter (fun g => C⊆g ∧ ∀ i, Disjoint g (w i (pick i)))).card := by
  classical
  dsimp only
  let W := univ.biUnion (fun i => w i (pick i))
  have cs : C⊆U \ W := fun e ec => mem_sdiff.mpr ⟨cu ec,fun ew => disjoint_left.mp cw ec ew⟩
  rw [← card_filter_powersetCard_subset C (U \ W) m cs cm]
  apply card_le_card
  intro g hg
  obtain ⟨legal,cg⟩ := mem_filter.mp hg
  obtain ⟨gu,gm⟩ := mem_powersetCard.mp legal
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨gu.trans sdiff_subset,gm⟩,cg,?_⟩
  intro i
  apply disjoint_left.mpr
  intro e eg ew
  exact (mem_sdiff.mp (gu eg)).2 (mem_biUnion.mpr ⟨i,mem_univ _,ew⟩)

omit [DecidableEq E] in
theorem root_off {a b : Nat} (w : Fin a → Fin b → Finset E) (pick : Fin a → Fin b)
    (g : Finset E) (miss : ∀ i, Disjoint g (w i (pick i))) : ¬ accepts w g :=
  fun ⟨i,h⟩ => h (pick i) (miss i)

end HybridCapacity

namespace HybridIndependent
open Finset
variable {V : Type} [DecidableEq V]

theorem avoid (vertices : Finset V) (W : Finset (Finset V)) (valid : W⊆vertices.powersetCard 2)
    {k s : Nat} (ks : k ≤ s) (sv : s ≤ vertices.card) (two : 2 ≤ s)
    (budget : W.card*s.choose 2 < (s-k+1)*vertices.card.choose 2) :
    ∃ K ∈ vertices.powersetCard k, Disjoint (K.powersetCard 2) W := by
  classical
  let samples := vertices.powersetCard s
  have exactCount : ∑ S ∈ samples, (W.filter (· ⊆ S)).card =
      W.card * (vertices.card-2).choose (s-2) := by
    rw [show (∑ S ∈ samples, (W.filter (· ⊆ S)).card) =
        ∑ e ∈ W, (samples.filter (e ⊆ ·)).card from
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=samples) (t:=W) (fun (S e : Finset V) => e ⊆ S)]
    calc
      _ = ∑ _e ∈ W, (vertices.card-2).choose (s-2) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp (valid he)
        rw [show samples = vertices.powersetCard s from rfl,
          card_filter_powersetCard_subset e vertices s sub (by omega),sz]
      _ = _ := by simp
  have someSmall : ∃ S∈samples, (W.filter (· ⊆ S)).card  ≤  s-k := by
    by_contra! big
    have bd : (s-k+1)*vertices.card.choose s  ≤  W.card*(vertices.card-2).choose (s-2) := calc
      _ = ∑ _S∈samples, (s-k+1) := by simp [samples,Nat.mul_comm]
      _  ≤  ∑ S∈samples, (W.filter (· ⊆ S)).card := sum_le_sum fun S h => big _ h
      _ = _ := exactCount
    have cc := Nat.choose_mul (n:=vertices.card) two
    have lift := Nat.mul_le_mul_right (s.choose 2) bd
    rw [Nat.mul_assoc, cc] at lift
    have rearr : W.card * (vertices.card - 2).choose (s - 2) * s.choose 2 =
        (W.card*s.choose 2)*(vertices.card-2).choose (s-2) := by ac_rfl
    rw [rearr,← Nat.mul_assoc] at lift
    have pos := Nat.choose_pos (show s-2 ≤ vertices.card-2 by omega)
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right_iff pos).mp lift)) budget
  obtain ⟨S,hs,small⟩ := someSmall
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  let edges := W.filter (· ⊆ S)
  let point (e : Finset V) (he : e∈edges) : V := Classical.choose
    (show e.Nonempty from card_pos.mp (by have eq := (mem_powersetCard.mp (valid (mem_filter.mp he).1)).2; omega))
  have belongs (e : Finset V) (he : e∈edges) : point e he ∈ e := Classical.choose_spec _
  let deleted := edges.attach.image fun e => point e.val e.property
  have fewer : deleted.card  ≤  edges.card := by simpa [deleted] using (card_image_le (s:=edges.attach) (f:=fun e => point e.val e.property))
  have room : k  ≤  (S \ deleted).card := by
    have h := le_card_sdiff deleted S
    dsimp only [edges] at fewer
    omega
  obtain ⟨K,subK,sk⟩ := exists_subset_card_eq room
  refine ⟨K,mem_powersetCard.mpr ⟨(subK.trans sdiff_subset).trans sub,sk⟩,disjoint_left.mpr ?_⟩
  intro e ek ew
  have eK := (mem_powersetCard.mp ek).1
  have he : e ∈ edges := mem_filter.mpr ⟨ew,(eK.trans subK).trans sdiff_subset⟩
  have dp : point e he ∈ deleted := mem_image.mpr ⟨⟨e,he⟩,mem_attach _ _,rfl⟩
  exact (mem_sdiff.mp (subK (eK (belongs e he)))).2 dp
end HybridIndependent

namespace HybridClique
open Finset
open HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]



theorem obstruction (vertices : Finset V) {m k s d a b : Nat}
    (U : Finset (Finset V)) (ground : U=vertices.powersetCard 2)
    (half : U.card=2*m) (dm : d ≤ m) (ks : k ≤ s) (sv : s ≤ vertices.card) (two : 2 ≤ s)
    (H : Finset (Finset (Finset V))) (inside : H⊆U.powersetCard m)
    (w : Fin a → Fin b → Finset (Finset V)) (within : ∀ i j, w i j ⊆ U)
    (negative : ∀ g∈H, ¬ accepts w g)
    (density : b*U.card.choose m < 2^d*H.card)
    (edgeBudget : (a*(d-1))*s.choose 2 < (s-k+1)*vertices.card.choose 2)
    (space : m+a*(d-1) ≤ U.card) (cliqueFits : k.choose 2 ≤ m) :
    ∃ K∈vertices.powersetCard k,
      0 < ((U.powersetCard m).filter (fun g => K.powersetCard 2⊆g ∧ ¬ accepts w g)).card ∧
      (U.card-a*(d-1)-k.choose 2).choose (m-k.choose 2)  ≤ 
        ((U.powersetCard m).filter (fun g => K.powersetCard 2⊆g ∧ ¬ accepts w g)).card := by
  classical
  have reject (i : Fin a) (g) (h : g∈H) : ∃ j, Disjoint g (w i j) := by
    by_contra! miss
    exact negative g h ⟨i,miss⟩
  choose pick small using fun i => short U half dm H inside (w i) (within i) (reject i) density
  let W := univ.biUnion fun i => w i (pick i)
  have valid : W⊆U := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact within i (pick i) hi
  have bound : W.card  ≤  a*(d-1) := calc
    _  ≤  ∑ i, (w i (pick i)).card := card_biUnion_le
    _  ≤  ∑ _i : Fin a, (d-1) := sum_le_sum fun i _ => by have := small i; omega
    _ = _ := by simp
  have hits := (Nat.mul_le_mul_right (s.choose 2) bound).trans_lt edgeBudget
  obtain ⟨K,hK,disj⟩ := HybridIndependent.avoid vertices W (by rwa [← ground]) ks sv two hits
  obtain ⟨Ksub,Kcard⟩ := mem_powersetCard.mp hK
  let C := K.powersetCard 2
  have cu : C⊆U := by
    rw [ground]
    intro e he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨sub.trans Ksub,sz⟩
  have cs : C.card=k.choose 2 := by simp [C,card_powersetCard,Kcard]
  have jcount := joint U C m w pick cu (by rwa [cs]) disj
  let refused := (U.powersetCard m).filter fun g => C⊆g ∧ ¬accepts w g
  have counted : ((U \ W).card-C.card).choose (m-C.card)  ≤  refused.card := by
    refine jcount.trans (card_le_card ?_)
    intro g hg
    obtain ⟨legal,cg,dead⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨legal,cg,root_off w pick g dead⟩
  rw [card_sdiff_of_subset valid,cs] at counted
  have base : U.card-a*(d-1)-k.choose 2  ≤  U.card-W.card-k.choose 2 := by omega
  have lb := (Nat.choose_le_choose (m-k.choose 2) base).trans counted
  have pos := Nat.choose_pos (show m-k.choose 2  ≤  U.card-a*(d-1)-k.choose 2 by omega)
  exact ⟨K,hK,pos.trans_le lb,lb⟩

end HybridClique


end PEqualNP.Outside.L_clb_827_aux.HalfLayerBranchCover


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace HybridCapacity
export PEqualNP.Outside.L_clb_827_aux.HalfLayerBranchCover.HybridCapacity (offFamily accepts)
end HybridCapacity

namespace HalfLayerMass
export PEqualNP.Outside.L_clb_827_aux.HalfLayerBranchCover.HalfLayerMass (fixedEdges)
open Finset



theorem paired {G : Type} [DecidableEq G] (graphs : Finset G) (flip : G → G)
    (inj : Function.Injective flip) (closed : ∀ g∈graphs, flip g∈graphs)
    (high bad : G → Prop) [DecidablePred high] [DecidablePred bad]
    (pair : ∀ g∈graphs, high g ∨ high (flip g)) :
    graphs.card  ≤  2*((graphs.filter fun g => high g ∧ ¬bad g).card + (graphs.filter bad).card) := by
  classical
  have le := Finset.card_le_card_of_injOn (s:=graphs.filter fun g => ¬high g) (t:=graphs.filter high) flip
    (by intro g hg; obtain ⟨inG,low⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_filter.mpr ⟨closed g inG,(pair g inG).resolve_left low⟩)
    (fun _ _ _ _ h => inj h)
  have total := Finset.card_filter_add_card_filter_not (s:=graphs) high
  have split := Finset.card_filter_add_card_filter_not (s:=graphs.filter high) bad
  have sub : ((graphs.filter high).filter bad).card  ≤  (graphs.filter bad).card :=
    Finset.card_le_card (by intro g h; simp_all)
  have good : (graphs.filter high).filter (fun g => ¬bad g) = graphs.filter fun g => high g ∧ ¬bad g := by
    ext; simp [and_assoc]
  rw [good] at split
  omega
end HalfLayerMass

namespace ComplementTheta
open Finset
open scoped BigOperators
def inner {A : Type} [Fintype A] ( x y : A → ℝ) := ∑ a, x a * y a



def low {V : Type} (g : V → V → Prop) (k : ℝ) := ∃ t : ℝ, t < k ∧
  ∃ d : Nat, ∃ a : Fin d, ∃ u : V → Fin d → ℝ,
  (∀ i, u i a=1) ∧ (∀ i j, i≠j → g i j → inner (u i) (u j)=0) ∧ (∀ i, inner (u i) (u i) ≤ t)

private theorem tensor {A B : Type} [Fintype A] [Fintype B] (x y : A→ℝ) (z w : B→ℝ) :
    inner (fun p : A×B => x p.1*z p.2) (fun p => y p.1*w p.2) = inner x y * inner z w := by
  unfold inner
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem total {V A : Type} [Fintype V] [Fintype A] (w : V→A→ℝ) :
    (∑ a, (∑ i, w i a)^2) = ∑ i, ∑ j, inner (w i) (w j) := by
  unfold inner
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem pair {V : Type} [Fintype V] [Nonempty V] (g : V→V→Prop) (k : ℝ)
    (room : k^2  ≤  Fintype.card V) :
    ¬low g k ∨ ¬low (fun i j => i≠j ∧ ¬g i j) k := by
  classical
  by_cases h : low g k
  · right
    rintro ⟨s,sk,b,e,v,ev,ov,capv⟩
    obtain ⟨t,tk,a,d,u,du,ou,capu⟩ := h
    let w (i : V) (p : Fin a × Fin b) := u i p.1*v i p.2
    have off (i j : V) (dif : i≠j) : inner (w i) (w j)=0 := by
      dsimp only [w]
      rw [tensor]
      by_cases eg : g i j
      · rw [ou i j dif eg,zero_mul]
      · rw [ov i j dif ⟨dif,eg⟩,mul_zero]
    have pos {D : Type} [Fintype D] (x : D→ℝ) : 0  ≤  inner x x :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)
    have tpos : 0 ≤ t := le_trans (pos _) (capu (Classical.arbitrary V))
    have spos : 0 ≤ s := le_trans (pos _) (capv (Classical.arbitrary V))
    have diag (i : V) : inner (w i) (w i)  ≤  t*s := by
      dsimp only [w]
      rw [tensor]; exact mul_le_mul (capu i) (capv i) (pos _) tpos
    have summ (i : V) : (∑ j, inner (w i) (w j))=inner (w i) (w i) :=
      Finset.sum_eq_single i (fun j _ ne => off i j ne.symm) (by simp)
    have upper : (∑ p, (∑ i, w i p)^2)  ≤  Fintype.card V*(t*s) := by
      rw [total]
      simp_rw [summ]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => diag i)
    have lower := Finset.single_le_sum (s:=Finset.univ) (f:=fun p => (∑ i, w i p)^2)
      (fun p _ => sq_nonneg _) (Finset.mem_univ (d,e))
    have hand : (∑ i, w i (d,e)) = Fintype.card V := by simp [w,du,ev]
    rw [hand] at lower
    have cardPos : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have product : t*s < k*k := lt_of_le_of_lt (mul_le_mul_of_nonneg_right tk.le spos) (mul_lt_mul_of_pos_left sk (lt_of_le_of_lt tpos tk))
    have chain := le_trans lower upper
    rw [sq] at chain
    have nv := (mul_le_mul_iff_right₀ cardPos).mp chain
    nlinarith
  · exact Or.inl h

end ComplementTheta

namespace UniformCliqueLayer
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def edgeSet (V : Type) [Fintype V] [DecidableEq V] := (univ : Finset V).powersetCard 2
def rel (g : Finset (Finset V)) (i j : V) := i≠j ∧ ({i,j} : Finset V)∈g
def clan (g : Finset (Finset V)) (k : Nat) := ∃ s ∈ (univ : Finset V).powersetCard k, s.powersetCard 2 ⊆ g

noncomputable def favorable (V : Type) [Fintype V] [DecidableEq V] (r k : Nat) := by
  classical
  exact ((edgeSet V).powersetCard r).filter fun g => ¬ComplementTheta.low (rel g) k ∧ ¬clan g k
end UniformCliqueLayer

namespace ThetaReserve
open Finset UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

omit [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D] in
theorem liftBlock (f : D ↪ V) (g : V→V→Prop) (r : D→D→Prop) (k : ℝ)
    (keep : ∀ i j, r i j → g (f i) (f j)) (high : ¬ComplementTheta.low r k) :
    ¬ComplementTheta.low g k := by
  rintro ⟨t,tk,d,a,u,coord,orth,bound⟩
  exact high ⟨t,tk,d,a,fun i => u (f i),fun i => coord _,fun i j dif edge =>
    orth _ _ (fun eq => dif (f.injective eq)) (keep i j edge),fun i => bound _⟩

theorem half (f : D ↪ V) (k : Nat) {m : Nat} (room : k^2 ≤ Fintype.card D)
    (size : (Fintype.card V).choose 2=2*m) :
    let gs := (edgeSet V).powersetCard m
    gs.card  ≤  2*(gs.filter (fun P => ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)).card := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard m
  let toggle (P : Finset (Finset V)) := (U\P) ∪ (P\U)
  have ucard : U.card=2*m := by simpa [U,edgeSet,card_powersetCard] using size
  have inv (P) : toggle (toggle P)=P := by ext e; by_cases h : e∈U <;> by_cases h' : e∈P <;> simp [toggle,h,h']
  have closed (P) (hp : P∈gs) : toggle P∈gs := by
    obtain ⟨pu,sz⟩ := mem_powersetCard.mp hp
    have z : P\U=∅ := sdiff_eq_empty_iff_subset.mpr pu
    simp only [toggle,z,union_empty]
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset pu,ucard,sz]; omega⟩
  let R := fun (P : Finset (Finset V)) (i j : D) => rel P (f i) (f j)
  have comp (P) : R (toggle P) = fun i j => i≠j ∧ ¬ R P i j := by
    funext i j
    apply propext
    by_cases h : i=j
    · simp [R,rel,h]
    · have dif : f i≠f j := fun eq => h (f.injective eq)
      have eg : ({f i,f j} : Finset V)∈U := by simp [U,edgeSet,card_pair dif]
      simp [R,rel,h,toggle,eg]
  have paired := HalfLayerMass.paired gs toggle (Function.LeftInverse.injective inv) closed
    (fun P => ¬ComplementTheta.low (R P) k) (fun _ => False) (by
      intro P _
      rw [comp]
      exact ComplementTheta.pair (R P) k (by exact_mod_cast room))
  simpa [gs,U,R] using paired
end ThetaReserve

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace WidePrefix
open Finset
variable {E : Type} [DecidableEq E]

private theorem ratio (p q d N r : Nat) (pq : p ≤ q) (rate : q*(r+d) ≤ p*(N+d)) :
    q^d*N.choose r  ≤  p^d*(N+d).choose (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have prior : q*(r+d)  ≤  p*(N+d) := by
      rw [Nat.add_succ,Nat.mul_succ,Nat.add_succ,Nat.mul_succ] at rate
      omega
    have pas := Nat.add_one_mul_choose_eq (N+d) (r+d)
    have step : q*(N+d).choose (r+d)  ≤  p*(N+d+1).choose (r+d+1) := by
      apply (Nat.mul_le_mul_right_iff (show 0 < r+d+1 by omega)).mp
      calc
        _ = (q*(r+(d+1)))*(N+d).choose (r+d) := by ac_rfl
        _  ≤  (p*(N+(d+1)))*(N+d).choose (r+d) := Nat.mul_le_mul_right _ rate
        _ = p*((N+d+1).choose (r+d+1)*(r+d+1)) := by rw [←pas]; ac_rfl
        _ = _ := by ac_rfl
    calc
      _ = q*(q^d*N.choose r) := by rw [Nat.pow_succ']; ac_rfl
      _  ≤  q*(p^d*(N+d).choose (r+d)) := Nat.mul_le_mul_left q (ih prior)
      _ = p^d*(q*(N+d).choose (r+d)) := by ac_rfl
      _  ≤  p^d*(p*(N+d+1).choose (r+d+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [Nat.pow_succ]; ac_rfl



theorem emptyCap (U C : Finset E) {r d p q : Nat} (legal : C⊆U) (width : d ≤ C.card)
    (room : r ≤ U.card) (pq : p ≤ q) (rate : q*(U.card-r) ≤ p*U.card) :
    q^d*(HybridCapacity.offFamily U r C).card  ≤  p^d*U.card.choose r := by
  obtain ⟨Z,zc,sz⟩ := exists_subset_card_eq width
  have zu := zc.trans legal
  have zd : d ≤ U.card := by rw [←sz]; exact card_le_card zu
  have sub : HybridCapacity.offFamily U r C ⊆ (U \ Z).powersetCard r := by
    intro g hg
    obtain ⟨ok,off⟩ := mem_filter.mp hg
    obtain ⟨gu,gs⟩ := mem_powersetCard.mp ok
    exact mem_powersetCard.mpr ⟨fun e eg => mem_sdiff.mpr ⟨gu eg,fun ez => disjoint_left.mp off eg (zc ez)⟩,gs⟩
  have first := card_le_card sub
  rw [card_powersetCard,card_sdiff_of_subset zu,sz] at first
  by_cases ok : r ≤ U.card-d
  · have eq := Nat.choose_symm ok
    have eq' := Nat.choose_symm room
    have up : U.card-d+d=U.card := by omega
    have adjusted : U.card-d-r+d=U.card-r := by omega
    have h := ratio p q d (U.card-d) (U.card-d-r) pq (by rwa [up,adjusted])
    rw [up,adjusted,eq,eq'] at h
    exact (Nat.mul_le_mul_left _ first).trans h
  · rw [Nat.choose_eq_zero_of_lt (by omega)] at first
    simp [Nat.eq_zero_of_le_zero first]

theorem allClauses {b d r p q : Nat} (U : Finset E) (C : Fin b → Finset E)
    (legal : ∀ i, C i ⊆ U) (width : ∀ i, d ≤ (C i).card) (room : r ≤ U.card)
    (pq : p ≤ q) (rate : q*(U.card-r) ≤ p*U.card) :
    q^d*(univ.biUnion (fun i => HybridCapacity.offFamily U r (C i))).card  ≤ 
      b*p^d*U.card.choose r := calc
  _  ≤  q^d* ∑ i, (HybridCapacity.offFamily U r (C i)).card := Nat.mul_le_mul_left _ card_biUnion_le
  _ = ∑ i, q^d*(HybridCapacity.offFamily U r (C i)).card := mul_sum ..
  _  ≤  ∑ _ : Fin b, p^d*U.card.choose r := sum_le_sum fun i _ => emptyCap U _ (legal i) (width i) room pq rate
  _ = _ := by simp [Nat.mul_assoc]

end WidePrefix

namespace JointBackground
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]



theorem liftFailure (U : Finset E) {r m x y : Nat} (rm : r ≤ m) (_mu : m ≤ U.card)
    (bad : Finset (Finset E)) (legal : bad⊆U.powersetCard r)
    (rate : x*bad.card ≤ y*(U.card.choose r)) :
    let stuck := (U.powersetCard m).filter fun P => P.powersetCard r ⊆ bad
    x*stuck.card ≤ y*U.card.choose m := by
  classical
  let stuck := (U.powersetCard m).filter fun P => P.powersetCard r ⊆ bad
  let ms := U.powersetCard m
  have sumOrder :
      ∑ P∈stuck, (bad.filter (·⊆P)).card = ∑ B∈bad, (stuck.filter (B⊆·)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=stuck) (t:=bad) (fun (P B : Finset E) => B⊆P)
  have cap : stuck.card*m.choose r  ≤  bad.card*(U.card-r).choose (m-r) := calc
    _ = ∑ P∈stuck, m.choose r := by simp
    _  ≤  ∑ P∈stuck, (bad.filter (·⊆P)).card := by
      apply sum_le_sum
      intro P hp
      obtain ⟨pm,allBad⟩ := mem_filter.mp hp
      have sub : P.powersetCard r ⊆ bad.filter (·⊆P) := fun B hb =>
        mem_filter.mpr ⟨allBad hb,(mem_powersetCard.mp hb).1⟩
      simpa [card_powersetCard,(mem_powersetCard.mp pm).2] using card_le_card sub
    _ = _ := sumOrder
    _  ≤  ∑ _B∈bad, (U.card-r).choose (m-r) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨bu,sz⟩ := mem_powersetCard.mp (legal hb)
      have sub : stuck.filter (B⊆·) ⊆ ms.filter (B⊆·) := fun P hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      simpa [ms,card_filter_powersetCard_subset B U m bu (by omega),sz] using card_le_card sub
    _ = _ := by simp
  have fact := Nat.choose_mul (n:=U.card) rm
  have both := Nat.mul_le_mul_right ((U.card-r).choose (m-r)) rate
  have cancel : (x*stuck.card)*m.choose r  ≤  (y*U.card.choose m)*m.choose r := calc
    _  ≤  x*(bad.card*(U.card-r).choose (m-r)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cap
    _  ≤  y*(U.card.choose r*(U.card-r).choose (m-r)) := by simpa only [Nat.mul_assoc] using both
    _ = _ := by rw [←fact,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right_iff (Nat.choose_pos rm)).mp cancel



theorem pool (P B A D : Finset E) (bp : B⊆P) {t : Nat}
    (budget : t+B.card+A.card+D.card  ≤  P.card) :
    ∃ Q : Finset E, Q⊆P \ B ∧ Q.card=t ∧ Disjoint Q A ∧ Disjoint Q D := by
  let F := (P \ B) \ (A∪D)
  have room : t ≤ F.card := by
    have h := le_card_sdiff (A∪D) (P\B)
    rw [card_sdiff_of_subset bp] at h
    have := card_union_le A D
    dsimp [F]; omega
  obtain ⟨Q,qf,sz⟩ := exists_subset_card_eq room
  exact ⟨Q,qf.trans sdiff_subset,sz,
    disjoint_left.mpr fun e eq ea => (mem_sdiff.mp (qf eq)).2 (mem_union_left _ ea),
    disjoint_left.mpr fun e eq ed => (mem_sdiff.mp (qf eq)).2 (mem_union_right _ ed)⟩


theorem chooseBackground {P T : Type} [DecidableEq P] [DecidableEq T]
    (graphs high stuck : Finset P) (plants : Finset T) (bad : P → Finset T)
    (hs : high⊆graphs) (bs : ∀ p∈graphs, bad p⊆plants)
    (nonempty : 0 < graphs.card) (tp : 0 < plants.card)
    (enough : graphs.card ≤ 2*high.card) (rare : 8*stuck.card ≤ graphs.card)
    (tail : 8*(∑ p∈graphs, (bad p).card) ≤ graphs.card*plants.card) :
    ∃ p∈high, p∉stuck ∧ plants.card ≤ 2*(plants \ bad p).card := by
  classical
  let safe := high \ stuck
  have large : 3*graphs.card  ≤  8*safe.card := by
    have h := le_card_sdiff stuck high
    dsimp [safe]; omega
  by_contra! allSmall
  have charge : safe.card*plants.card  ≤  2* ∑ p∈graphs, (bad p).card := calc
    _ = ∑ _p∈safe, plants.card := by simp
    _  ≤  ∑ p∈safe, 2*(bad p).card := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ph,ns⟩ := mem_sdiff.mp hp
      have h := allSmall p ph ns
      rw [card_sdiff_of_subset (bs p (hs ph))] at h
      omega
    _  ≤  ∑ p∈graphs, 2*(bad p).card := sum_le_sum_of_subset (sdiff_subset.trans hs)
    _ = _ := (mul_sum ..).symm
  have low := Nat.mul_le_mul_right plants.card large
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos nonempty tp))
  rw [Nat.mul_assoc,Nat.mul_assoc] at low
  omega

end JointBackground

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace RivalCount
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

theorem marked (U C : Finset (Finset V)) {m d : Nat} (half : U.card=2*m)
    (cu : C⊆U) (sz : C.card=d) :
    2^d*((U.powersetCard m).filter (C⊆·)).card  ≤  U.card.choose m := by
  by_cases h : d ≤ m
  · rw [card_filter_powersetCard_subset C U m cu (by omega),sz]
    have stop := HalfLayerMass.fixedEdges d (U.card-d) (m-d) (by omega)
    simpa only [Nat.sub_add_cancel h,Nat.sub_add_cancel (show d ≤ U.card by omega)] using stop
  · have none : (U.powersetCard m).filter (C⊆·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨ok,cg⟩ := mem_filter.mp hg
      have gm := (mem_powersetCard.mp ok).2
      have := card_le_card cg
      omega
    simp [none]



theorem rivals (v T : Finset V) {k j m : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) :
    let ks := (v.powersetCard k).filter (fun K => (K \ T).card=j)
    let U := v.powersetCard 2
    let hits := ks.biUnion (fun K => (U.powersetCard m).filter
      (fun P => K.powersetCard 2⊆P∪T.powersetCard 2))
    2^(k.choose 2-(k-j).choose 2)*hits.card  ≤ 
      (k.choose j*(v.card-k).choose j)*U.card.choose m := by
  classical
  dsimp only
  let U := v.powersetCard 2
  let ks := (v.powersetCard k).filter (fun K => (K \ T).card=j)
  obtain ⟨tv,ts⟩ := mem_powersetCard.mp tk
  have bound : ks.card  ≤  k.choose j*(v.card-k).choose j := by
    have h := card_le_card_of_injOn (s:=ks) (t:=(T.powersetCard j) ×ˢ ((v \ T).powersetCard j))
      (fun K => (T\K,K\T)) (by
        intro K mem
        obtain ⟨valid,diff⟩ := mem_filter.mp mem
        obtain ⟨kv,ss⟩ := mem_powersetCard.mp valid
        have h₁ := card_inter_add_card_sdiff K T
        have h₂ := card_inter_add_card_sdiff T K
        rw [inter_comm T K] at h₂
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by dsimp only; omega⟩,
          mem_powersetCard.mpr ⟨fun e he => mem_sdiff.mpr ⟨kv (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩,diff⟩⟩)
      (by
        intro K _ L _ eq
        have eq₁ : T\K=T\L := congrArg Prod.fst eq
        have eq₂ : K\T=L\T := congrArg Prod.snd eq
        ext x
        by_cases xt : x∈T
        · have eq := congrArg (fun s : Finset V => x∈s) eq₁
          exact not_iff_not.mp (by simpa [xt] using eq)
        · have eq := congrArg (fun s : Finset V => x∈s) eq₂
          simpa [xt] using eq)
    simpa [card_product,card_powersetCard,card_sdiff_of_subset tv,ts] using h
  let fam := fun K : Finset V => (U.powersetCard m).filter (fun P => K.powersetCard 2⊆P∪T.powersetCard 2)
  let d := k.choose 2-(k-j).choose 2
  have per (K) (hk : K∈ks) : 2^d*(fam K).card ≤ U.card.choose m := by
    obtain ⟨ok,diff⟩ := mem_filter.mp hk
    obtain ⟨kv,sc⟩ := mem_powersetCard.mp ok
    let C := K.powersetCard 2 \ T.powersetCard 2
    have cu : C⊆U := by
      intro e he
      obtain ⟨ek,sz⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
      exact mem_powersetCard.mpr ⟨ek.trans kv,sz⟩
    have inter : K.powersetCard 2 ∩ T.powersetCard 2=(K∩T).powersetCard 2 := by
      ext e
      simp only [mem_inter,mem_powersetCard,subset_inter_iff]
      tauto
    have kc := card_inter_add_card_sdiff K T
    have szI : (K∩T).card=k-j := by omega
    have ids := card_inter_add_card_sdiff (K.powersetCard 2) (T.powersetCard 2)
    rw [inter,card_powersetCard,card_powersetCard,szI,sc] at ids
    have cs : C.card=d := by dsimp [C,d]; omega
    have sub : fam K⊆(U.powersetCard m).filter (C⊆·) := by
      intro P hp
      obtain ⟨legal,hit⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨legal,fun e he => (mem_union.mp (hit (mem_sdiff.mp he).1)).resolve_right (mem_sdiff.mp he).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (marked U C half cu cs)
  calc
    _  ≤  2^d* ∑ K∈ks, (fam K).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ K∈ks, 2^d*(fam K).card := mul_sum ..
    _  ≤  ∑ _K∈ks, U.card.choose m := sum_le_sum per
    _ = ks.card*U.card.choose m := by simp
    _  ≤  _ := Nat.mul_le_mul_right _ bound
end RivalCount

namespace ColdVertex
open Finset
variable {V : Type} [DecidableEq V]

theorem count (v T : Finset V) {k m : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) :
    let U := v.powersetCard 2
    let bad := (U.powersetCard m).filter fun P =>
      ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P
    2^(k-1)*bad.card  ≤  k*U.card.choose m := by
  dsimp only
  let U := v.powersetCard 2
  let star := fun x : V => (T.erase x).image (fun y => ({x,y}:Finset V))
  let seen := fun x : V => (U.powersetCard m).filter (star x⊆·)
  obtain ⟨tv,sz⟩ := mem_powersetCard.mp tk
  have each (x) (xt : x∈T) : 2^(k-1)*(seen x).card ≤ U.card.choose m := by
    have cs : (star x).card=k-1 := by
      have inj : Set.InjOn (fun y => ({x,y}:Finset V)) (T.erase x) := by
        intro y hy z _ eq
        have yne := (mem_erase.mp hy).1
        change ({x,y}:Finset V)={x,z} at eq
        have mem : y∈({x,z}:Finset V) := by rw [←eq]; simp
        simpa [yne] using mem
      rw [show (star x).card=((T.erase x).image (fun y => ({x,y}:Finset V))).card from rfl,
        card_image_of_injOn inj,card_erase_of_mem xt,sz]
    apply RivalCount.marked U _ half _ cs
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ne,yt⟩ := mem_erase.mp hy
    exact mem_powersetCard.mpr ⟨insert_subset (tv xt) (singleton_subset_iff.mpr (tv yt)),by simp [ne.symm]⟩
  have cover : ((U.powersetCard m).filter fun P =>
      ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P) ⊆ T.biUnion seen := by
    intro P hp
    simp only [mem_filter] at hp
    obtain ⟨pp,x,xt,allHit⟩ := hp
    refine mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨pp,?_⟩⟩
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact allHit y (mem_erase.mp hy).2 (mem_erase.mp hy).1
  calc
    _  ≤  2^(k-1)*∑ x∈T, (seen x).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ x∈T, 2^(k-1)*(seen x).card := mul_sum ..
    _  ≤  ∑ _x∈T, U.card.choose m := sum_le_sum each
    _ = _ := by simp [sz,U,card_powersetCard]
end ColdVertex

namespace RivalTail
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

private theorem twice (n : Nat) : 2*n.choose 2=n*(n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simpa [Nat.mul_comm] using h.symm

theorem degree {k j h : Nat} (jk : j ≤ k) (jpos : 0 < j) (hh : 2*h+1 ≤ k) :
    j*h  ≤  k.choose 2-(k-j).choose 2 := by
  have le := Nat.choose_le_choose 2 (Nat.sub_le k j)
  have a := twice k
  have b := twice (k-j)
  by_cases eq : j=k
  · subst j
    simp only [Nat.sub_self,Nat.choose_zero_succ,Nat.sub_zero]
    have prod := Nat.mul_le_mul_left k (show 2*h ≤ k-1 by omega)
    rw [←a] at prod
    have id : k*(2*h)=2*(k*h) := by ring
    rw [id] at prod
    omega
  · have diff : 0 < k-j := by omega
    zify [show 1 ≤ k by omega,jk,show 1 ≤ k-j by omega,le] at a b ⊢
    have hrate : (2:ℤ)*h+1 ≤ k := by exact_mod_cast hh
    have kJ : (j:ℤ) ≤ k := by exact_mod_cast jk
    have j0 : (0:ℤ) ≤ j := by omega
    have mult := mul_nonneg j0 (sub_nonneg.mpr kJ)
    have gap := mul_le_mul_of_nonneg_right hrate j0
    nlinarith

theorem ratio {k v j h : Nat} (jk : j ≤ k) (jpos : 0 < j)
    (hh : 2*h+1 ≤ k) (margin : 32*k*(k*v) ≤ 2^h) :
    (32*k)*(k.choose j*(v-k).choose j)  ≤  2^(k.choose 2-(k-j).choose 2) := by
  have c := Nat.mul_le_mul (Nat.choose_le_pow k j)
    ((Nat.choose_le_pow (v-k) j).trans (Nat.pow_le_pow_left (Nat.sub_le v k) j))
  have kpos : 0 < 32*k := by omega
  have pow : 32*k ≤ (32*k)^j := calc
    _ = (32*k)^1 := (pow_one _).symm
    _  ≤  _ := Nat.pow_le_pow_right kpos jpos
  calc
    _  ≤  (32*k)^j*(k^j*v^j) := Nat.mul_le_mul pow c
    _ = (32*k*(k*v))^j := by simp only [Nat.mul_pow]
    _  ≤  (2^h)^j := Nat.pow_le_pow_left margin j
    _ = 2^(j*h) := by rw [←Nat.pow_mul,Nat.mul_comm h j]
    _  ≤  _ := Nat.pow_le_pow_right (by decide) (degree jk jpos hh)

end RivalTail

namespace CompleteTail
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

def bad (v : Finset V) (P : Finset (Finset V)) (T : Finset V) : Prop :=
  (∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P) ∨
  ∃ K∈v.powersetCard T.card, K≠T ∧ K.powersetCard 2⊆P∪T.powersetCard 2

theorem fixed (v T : Finset V) {k m h : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) (hh : 2*h+1 ≤ k)
    (margin : 32*k*(k*v.card) ≤ 2^h) (cold : 32*k ≤ 2^(k-1)) :
    let gs := (v.powersetCard 2).powersetCard m
    16*(gs.filter (fun P => bad v P T)).card  ≤  gs.card := by
  classical
  let U := v.powersetCard 2
  let gs := U.powersetCard m
  let N := U.card.choose m
  let holes := gs.filter (fun P => ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P)
  let rivals := fun j : Nat => ((v.powersetCard k).filter (fun K => (K\T).card=j)).biUnion
    (fun K => gs.filter (fun P => K.powersetCard 2⊆P∪T.powersetCard 2))
  have kpos : 0 < k := by omega
  have ts := (mem_powersetCard.mp tk).2
  have bh : 32*holes.card ≤ N := by
    have base := ColdVertex.count v T tk half
    dsimp only at base
    have cap : 2^(k-1)*holes.card ≤ k*N := by
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) base
      intro P hP
      simp only [holes,mem_filter] at hP
      simpa only [mem_filter] using hP
    have small := (Nat.mul_le_mul_right holes.card cold).trans cap
    apply (Nat.mul_le_mul_left_iff kpos).mp
    calc k*(32*holes.card) = (32*k)*holes.card := by ac_rfl
         _  ≤  _ := small
  have byj (j : Fin k) : (32*k)*(rivals (j.val+1)).card ≤ N := by
    let z := j.val+1
    let C := k.choose z*(v.card-k).choose z
    let D := k.choose 2-(k-z).choose 2
    have rate : (32*k)*C ≤ 2^D :=
      RivalTail.ratio (by have := j.isLt; dsimp [z]; omega) (by dsimp [z]; omega) hh margin
    have cap : 2^D*(rivals z).card ≤ C*N := RivalCount.rivals v T tk half
    by_cases pos : 0 < C
    · apply (Nat.mul_le_mul_left_iff pos).mp
      calc
        _ = (32*k*C)*(rivals z).card := by ac_rfl
        _  ≤  2^D*(rivals z).card := Nat.mul_le_mul_right _ rate
        _  ≤  _ := cap
    · have zero : C=0 := by omega
      rw [zero,zero_mul] at cap
      have empty : (rivals z).card=0 := by
        have h₀ := Nat.eq_zero_of_le_zero cap
        exact (Nat.mul_eq_zero.mp h₀).resolve_left (Nat.two_pow_pos D).ne'
      change (32*k)*(rivals z).card ≤ N
      simp [empty]
  let others := univ.biUnion (fun j : Fin k => rivals (j.val+1))
  have total : (32*k)*others.card ≤ k*N := calc
    _  ≤  (32*k)*∑ j : Fin k, (rivals (j.val+1)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j : Fin k, (32*k)*(rivals (j.val+1)).card := mul_sum ..
    _  ≤  ∑ _j : Fin k, N := sum_le_sum fun i _ => byj i
    _ = _ := by simp
  have bo : 32*others.card ≤ N := (Nat.mul_le_mul_left_iff kpos).mp (by
    calc k*(32*others.card) = (32*k)*others.card := by ac_rfl
         _  ≤  _ := total)
  have cover : gs.filter (fun P => bad v P T) ⊆ holes∪others := by
    intro P hp
    obtain ⟨pm,fail⟩ := mem_filter.mp hp
    rcases fail with sat | ⟨K,hK,dif,hit⟩
    · apply mem_union_left
      simp only [holes,mem_filter]
      exact ⟨pm,sat⟩
    · rw [ts] at hK
      have ks := (mem_powersetCard.mp hK).2
      let j := (K\T).card
      have pos : 0 < j := by
        by_contra! eq
        have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero eq)
        exact dif (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp empty) (by omega))
      have top : j ≤ k := (card_le_card sdiff_subset).trans ks.le
      let idx : Fin k := ⟨j-1,by omega⟩
      have back : idx.val+1=j := by change j-1+1=j; omega
      refine mem_union_right _ (mem_biUnion.mpr ⟨idx,mem_univ _,?_⟩)
      rw [back]
      exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hK,rfl⟩,mem_filter.mpr ⟨pm,hit⟩⟩
  have out := (card_le_card cover).trans (card_union_le holes others)
  change 16*(gs.filter (fun P => bad v P T)).card  ≤  gs.card
  have size : gs.card=N := card_powersetCard ..
  omega
end CompleteTail

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace GraphBackground
open Finset UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]



theorem select (A : Finset V) (f : D ↪ V) {k m r d h b : Nat}
    (C : Fin b → Finset (Finset V))
    (half : (Fintype.card V).choose 2=2*m) (kr : k^2 ≤ Fintype.card D) (ak : k ≤ A.card)
    (smallR : r ≤ m) (prefixFrac : 8*(2*m-r) ≤ 5*(2*m))
    (poolSize : k.choose 2+r+A.card.choose 2+(Fintype.card D).choose 2 ≤ m)
    (legal : ∀ i, C i⊆edgeSet V) (wide : ∀ i, d ≤ (C i).card) (price : 8*b*5^d ≤ 8^d)
    (hk : 2*h+1 ≤ k) (margin : 32*k*(k*Fintype.card V) ≤ 2^h) (cold : 32*k ≤ 2^(k-1)) :
    let U := edgeSet V
    let block := (univ : Finset D).map f
    ∃ P∈U.powersetCard m, ∃ B∈P.powersetCard r, ∃ Q : Finset (Finset V),
      Q⊆P\B ∧ Q.card=k.choose 2 ∧ Disjoint Q (A.powersetCard 2) ∧ Disjoint Q (block.powersetCard 2) ∧
      (∀ i, ¬Disjoint B (C i)) ∧ ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k ∧
      A.card.choose k  ≤  2*((A.powersetCard k).filter (fun T => ¬ CompleteTail.bad univ P T)).card := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard m
  let plants := A.powersetCard k
  let block := (univ : Finset D).map f
  let hi := gs.filter (fun P => ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)
  let misses := univ.biUnion (fun i => HybridCapacity.offFamily U r (C i))
  let stuck := gs.filter (fun P => P.powersetCard r⊆misses)
  let bad := fun P => plants.filter (CompleteTail.bad univ P)
  have ucard : U.card=2*m := by simpa [U,edgeSet,card_powersetCard] using half
  have hiRate : gs.card ≤ 2*hi.card := ThetaReserve.half f k kr half
  have valid : misses⊆U.powersetCard r := by
    intro B hb
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hit).1
  have raw := WidePrefix.allClauses U C legal wide (show r ≤ U.card by omega) (by decide : 5 ≤ 8)
    (by rwa [ucard])
  have cheap : 8*misses.card ≤ U.card.choose r := by
    apply (Nat.mul_le_mul_left_iff (show 0 < 8^d from Nat.pow_pos (by decide))).mp
    have h₁ := Nat.mul_le_mul_left 8 raw
    have h₂ := Nat.mul_le_mul_right (U.card.choose r) price
    calc
      _ = 8*(8^d*misses.card) := by ac_rfl
      _  ≤  _ := h₁
      _ = (8*b*5^d)*U.card.choose r := by ac_rfl
      _  ≤  _ := h₂
  have stuckRate : 8*stuck.card ≤ gs.card := by
    have cap := JointBackground.liftFailure U smallR (by omega : m ≤ U.card) misses valid
      (show 8*misses.card ≤ 1*U.card.choose r by simpa using cheap)
    simpa [stuck,gs,card_powersetCard] using cap
  have swap : ∑ P∈gs, (bad P).card = ∑ T∈plants, (gs.filter (fun P => CompleteTail.bad univ P T)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=gs) (t:=plants) (fun P T => CompleteTail.bad univ P T)
  have each (T) (t : T∈plants) : 16*(gs.filter (fun P => CompleteTail.bad univ P T)).card ≤ gs.card := by
    have tk : T∈(univ : Finset V).powersetCard k :=
      mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp t).2⟩
    exact CompleteTail.fixed univ T tk ucard hk (by simpa using margin) cold
  have tail : 8*(∑ P∈gs, (bad P).card) ≤ gs.card*plants.card := calc
    _  ≤  16*(∑ P∈gs, (bad P).card) := Nat.mul_le_mul_right _ (by decide)
    _ = ∑ T∈plants, 16*(gs.filter (fun P => CompleteTail.bad univ P T)).card := by rw [swap,mul_sum]
    _  ≤  ∑ _T∈plants, gs.card := sum_le_sum each
    _ = _ := by simp [Nat.mul_comm]
  have gp : 0 < gs.card := by rw [show gs=U.powersetCard m from rfl,card_powersetCard]; exact Nat.choose_pos (by omega)
  have tp : 0 < plants.card := by simpa [plants,card_powersetCard] using Nat.choose_pos ak
  obtain ⟨P,good,can,many⟩ := JointBackground.chooseBackground gs hi stuck plants bad (filter_subset ..)
    (fun _ _ => filter_subset ..) gp tp hiRate stuckRate tail
  obtain ⟨pm,theta⟩ := mem_filter.mp good
  have ex : ∃ B∈P.powersetCard r, B∉misses := by
    by_contra! fail
    exact can (mem_filter.mpr ⟨pm,fail⟩)
  obtain ⟨B,bp,clean⟩ := ex
  have szP := (mem_powersetCard.mp pm).2
  obtain ⟨subB,szB⟩ := mem_powersetCard.mp bp
  have bs : block.card=Fintype.card D := by simp [block]
  obtain ⟨Q,inc,sz,da,dd⟩ := JointBackground.pool P B (A.powersetCard 2) (block.powersetCard 2) subB
    (by simpa only [szB,card_powersetCard,bs,szP] using poolSize)
  refine ⟨P,pm,B,bp,Q,inc,sz,da,dd,?_,theta,?_⟩
  · intro i hit
    have bu : B∈U.powersetCard r := mem_powersetCard.mpr ⟨subB.trans (mem_powersetCard.mp pm).1,szB⟩
    exact clean (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨bu,hit⟩⟩)
  · have eq : plants \ bad P = plants.filter (fun T => ¬CompleteTail.bad univ P T) := by ext T; simp [bad]; tauto
    rw [eq] at many
    simpa only [plants,card_powersetCard] using many

end GraphBackground

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace BranchGrowth
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]



theorem leafBound (vertices : Finset V) (A : Finset (Finset V)) {k w : Nat}
    (legal : A ⊆ vertices.powersetCard k)
    (step : ∀ S⊆vertices, S.card < k → ∃ D : Finset V, D.card ≤ w ∧
      Disjoint S D ∧ ∀ K∈A, S⊆K → ∃ x∈D, x∈K) : A.card ≤ w^k := by
  classical
  let family := fun S : Finset V => A.filter (S⊆·)
  have bound (t : Nat) (S : Finset V) (sv : S⊆vertices) (st : S.card+t=k) :
      (family S).card  ≤  w^t := by
    induction t generalizing S with
    | zero =>
      have sub : family S ⊆ {S} := by
        intro K h
        obtain ⟨ka,sk⟩ := mem_filter.mp h
        have eq := (mem_powersetCard.mp (legal ka)).2
        exact mem_singleton.mpr (eq_of_subset_of_card_le sk (by omega)).symm
      simpa using card_le_card sub
    | succ t ih =>
      obtain ⟨D,dw,clean,next⟩ := step S sv (by omega)
      let choices := D ∩ vertices
      have cover : family S ⊆ choices.biUnion (fun x => family (insert x S)) := by
        intro K h
        obtain ⟨ka,sk⟩ := mem_filter.mp h
        obtain ⟨x,xd,xk⟩ := next K ka sk
        refine mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨xd,(mem_powersetCard.mp (legal ka)).1 xk⟩,?_⟩
        exact mem_filter.mpr ⟨ka,insert_subset xk sk⟩
      calc
        _  ≤  ∑ x∈choices, (family (insert x S)).card := (card_le_card cover).trans card_biUnion_le
        _  ≤  ∑ _x∈choices, w^t := by
          apply sum_le_sum
          intro x hx
          obtain ⟨xd,xv⟩ := mem_inter.mp hx
          have xs : x∉S := fun h => disjoint_left.mp clean h xd
          exact ih _ (insert_subset xv sv) (by rw [card_insert_of_notMem xs]; omega)
        _  ≤  w^t*w := by
          simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
          rw [Nat.mul_comm (w^t)]
          exact Nat.mul_le_mul_right _ ((card_le_card (inter_subset_left : choices⊆D)).trans dw)
        _ = w^t.succ := (Nat.pow_succ ..).symm
  simpa [family] using bound k ∅ (empty_subset _) (by simp)
end BranchGrowth

namespace PadBranchFloor
open Finset HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]

def clique (U : Finset V) (k : Nat) (g : Finset (Finset V)) :=
  ∃ K∈U.powersetCard k, K.powersetCard 2 ⊆ g
end PadBranchFloor

namespace NestedPlant
open Finset PadBranchFloor
open scoped Classical
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Finset (Finset V)

def make (P R : Edges V) (S : Finset V) := (P \ R) ∪ S.powersetCard 2

theorem weight (P R : Edges V) (S : Finset V) (rp : R⊆P)
    (outside : Disjoint R (S.powersetCard 2)) (count : R.card=(S.powersetCard 2 \ P).card) :
    (make P R S).card = P.card := by
  classical
  have split : make P R S = (P \ R) ∪ (S.powersetCard 2 \ P) := by
    ext e
    simp only [make,mem_union,mem_sdiff]
    constructor
    · rintro (left|yes)
      · exact Or.inl left
      · by_cases h : e∈P
        · exact Or.inl ⟨h,fun er => disjoint_left.mp outside er yes⟩
        · exact Or.inr ⟨yes,h⟩
    · rintro (left|right)
      · exact Or.inl left
      · exact Or.inr right.1
  have dis : Disjoint (P \ R) (S.powersetCard 2 \ P) :=
    disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_sdiff.mp l).1
  rw [split,card_union_of_disjoint dis,card_sdiff_of_subset rp,←count]
  exact Nat.sub_add_cancel (card_le_card rp)

theorem growth (P R R' : Edges V) (S T : Finset V) (nest : R⊆R') :
    make P R' T \ make P R S ⊆ T.powersetCard 2 \ S.powersetCard 2 := by
  intro e h
  obtain ⟨inT,absent⟩ := mem_sdiff.mp h
  rcases mem_union.mp inT with bg | plant
  · obtain ⟨ep,nr⟩ := mem_sdiff.mp bg
    exact False.elim (absent (mem_union_left _ (mem_sdiff.mpr ⟨ep,fun er => nr (nest er)⟩)))
  · exact mem_sdiff.mpr ⟨plant,fun es => absent (mem_union_right _ es)⟩


theorem completed (P R : Edges V) (S T : Finset V) (outside : Disjoint R (T.powersetCard 2)) :
    T.powersetCard 2 ⊆ make P R S ↔ T.powersetCard 2 \ S.powersetCard 2 ⊆ P := by
  constructor
  · intro sub e h
    have ⟨t,s⟩ := mem_sdiff.mp h
    exact (mem_sdiff.mp ((mem_union.mp (sub t)).resolve_right s)).1
  · intro haveIt e t
    by_cases es : e∈S.powersetCard 2
    · exact mem_union_right _ es
    · exact mem_union_left _ (mem_sdiff.mpr ⟨haveIt (mem_sdiff.mpr ⟨t,es⟩),
        fun er => disjoint_left.mp outside er t⟩)

theorem negative (vertices S T : Finset V) (P R : Edges V) (sub : S⊆T) (proper : S≠T)
    (unique : ∀ K∈vertices.powersetCard T.card, K.powersetCard 2 ⊆ P∪T.powersetCard 2 → K=T)
    (cold : ∀ x∈T, ∃ y∈T, y≠x ∧ ({x,y} : Finset V)∉P) :
    ¬clique vertices T.card (make P R S) := by
  intro ⟨K,hK,hit⟩
  have up : make P R S ⊆ P ∪ T.powersetCard 2 := by
    apply union_subset_union sdiff_subset
    intro e he
    obtain ⟨es,sz⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨es.trans sub,sz⟩
  have eq := unique K hK (hit.trans up)
  subst K
  have notSub : ¬T⊆S := fun h => proper (Subset.antisymm sub h)
  obtain ⟨x,xt,xs⟩ : ∃ x∈T, x∉S := by simpa [Finset.subset_iff] using notSub
  obtain ⟨y,yt,ne,missing⟩ := cold x xt
  have et : ({x,y} : Finset V)∈T.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset xt (singleton_subset_iff.mpr yt),by simp [ne.symm]⟩
  rcases mem_union.mp (hit et) with old | newEdge
  · exact missing (mem_sdiff.mp old).1
  · exact xs ((mem_powersetCard.mp newEdge).1 (by simp))
end NestedPlant

namespace NestedCount
open Finset HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]



theorem count (A : Finset V) (good : Finset (Finset V)) {k a b w : Nat}
    (legal : good⊆A.powersetCard k) (G : Finset V → Finset (Finset V))
    (bank : Fin a → Fin b → Finset (Finset V))
    (positive : ∀ K∈good, accepts bank (G K))
    (negative : ∀ K∈good, ∀ S⊆K, S.card < k → ¬accepts bank (G S))
    (growth : ∀ K∈good, ∀ S⊆K, G K \ G S ⊆ K.powersetCard 2 \ S.powersetCard 2)
    (wide : ∀ i j S, S⊆A → S.card < k → w < (bank i j).card → ¬Disjoint (G S) (bank i j)) :
    good.card ≤ a*w^k := by
  classical
  let fam := fun i : Fin a => good.filter (fun K => ∀ j, ¬Disjoint (G K) (bank i j))
  have bd (i : Fin a) : (fam i).card ≤ w^k := by
    apply BranchGrowth.leafBound A _ ((filter_subset ..).trans legal)
    intro S sa small
    by_cases alive : ∃ K∈good, S⊆K
    · obtain ⟨T,tg,st⟩ := alive
      have missing : ∃ j, Disjoint (G S) (bank i j) := by
        by_contra! every
        exact negative T tg S st small ⟨i,every⟩
      obtain ⟨j,off⟩ := missing
      have width : (bank i j).card ≤ w := by
        by_contra! big
        exact wide i j S sa small big off
      let C := (bank i j).filter (fun e => e.card=2 ∧ ¬e⊆S)
      have out (e) (he : e∈C) : ∃ x, x∈e ∧ x∉S := by
        simpa [Finset.subset_iff] using (mem_filter.mp he).2.2
      let pt := fun e : {e // e∈C} => Classical.choose (out e e.property)
      let D := C.attach.image pt
      have size : D.card ≤ w := calc
        _  ≤  C.attach.card := card_image_le
        _ = C.card := card_attach
        _  ≤  (bank i j).card := card_le_card (filter_subset ..)
        _  ≤  w := width
      refine ⟨D,size,disjoint_left.mpr ?_,?_⟩
      · intro x xs xd
        obtain ⟨e,_,rfl⟩ := mem_image.mp xd
        exact (Classical.choose_spec (out e e.property)).2 xs
      · intro K hi sk
        obtain ⟨kg,hits⟩ := mem_filter.mp hi
        obtain ⟨e,ek,ej⟩ := not_disjoint_iff.mp (hits j)
        have new := mem_sdiff.mp (growth K kg S sk (mem_sdiff.mpr
          ⟨ek,fun es => disjoint_left.mp off es ej⟩))
        have pair := mem_powersetCard.mp new.1
        have c : e∈C := mem_filter.mpr ⟨ej,pair.2, fun es => new.2 (mem_powersetCard.mpr ⟨es,pair.2⟩)⟩
        exact ⟨pt ⟨e,c⟩,mem_image.mpr ⟨⟨e,c⟩,mem_attach _ _,rfl⟩,pair.1 (Classical.choose_spec (out e c)).1⟩
    · refine ⟨∅,by simp,by simp,?_⟩
      intro K hf sk
      exact False.elim (alive ⟨K,(mem_filter.mp hf).1,sk⟩)
  have cover : good⊆univ.biUnion fam := by
    intro K kg
    obtain ⟨i,hit⟩ := positive K kg
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨kg,hit⟩⟩
  calc
    _  ≤  ∑ i, (fam i).card := (card_le_card cover).trans card_biUnion_le
    _  ≤  ∑ _i : Fin a, w^k := sum_le_sum (fun i _ => bd i)
    _ = _ := by simp
end NestedCount

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace UseBackground
open Finset HybridCapacity UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

private noncomputable def first {E : Type} [DecidableEq E] (Q : Finset E) (n : Nat) :=
  (Q.toList.take n).toFinset

private theorem firstSub {E : Type} [DecidableEq E] (Q : Finset E) (n : Nat) : first Q n⊆Q := by
  intro e he
  exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp he))
private theorem firstMono {E : Type} [DecidableEq E] (Q : Finset E) {n m : Nat} (le : n ≤ m) : first Q n⊆first Q m := by
  intro e he
  exact List.mem_toFinset.mpr ((List.take_prefix_take_left le).subset (List.mem_toFinset.mp he))
private theorem firstCard {E : Type} [DecidableEq E] (Q : Finset E) {n : Nat} (le : n ≤ Q.card) : (first Q n).card=n := by
  rw [first,List.toFinset_card_of_nodup (Q.nodup_toList.take),List.length_take,length_toList,Nat.min_eq_left le]



omit [Nonempty D] in
theorem floor (A : Finset V) (f : D ↪ V) {k m w a b : Nat}
    (bank : Fin a → Fin b → Finset (Finset V))
    (P B Q : Finset (Finset V)) (legalP : P∈(edgeSet V).powersetCard m)
    (bsub : B⊆P) (qsub : Q⊆P\B) (sz : Q.card=k.choose 2)
    (da : Disjoint Q (A.powersetCard 2)) (dd : Disjoint Q (((univ : Finset D).map f).powersetCard 2))
    (wide : ∀ i j, w < (bank i j).card → ¬Disjoint B (bank i j))
    (theta : ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)
    (many : A.card.choose k ≤ 2*((A.powersetCard k).filter (fun T => ¬CompleteTail.bad univ P T)).card)
    (positive : ∀ g∈(edgeSet V).powersetCard m, clan g k → accepts bank g)
    (negative : ∀ g∈favorable V m k, ¬accepts bank g) :
    A.card.choose k ≤ 2*(a*w^k) := by
  classical
  let good := (A.powersetCard k).filter (fun T => ¬CompleteTail.bad univ P T)
  let delta := fun S : Finset V => (S.powersetCard 2\P).card
  let R := fun S : Finset V => first Q (delta S)
  let G := fun S : Finset V => NestedPlant.make P (R S) S
  have eMono {S T : Finset V} (sub : S⊆T) : S.powersetCard 2 ⊆ T.powersetCard 2 :=
    fun e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans sub,(mem_powersetCard.mp he).2⟩
  have rp S : R S⊆P := ((firstSub Q _).trans qsub).trans sdiff_subset
  have gd (S : Finset V) (sa : S⊆A) (sc : S.card ≤ k) : G S∈(edgeSet V).powersetCard m := by
    have outside := da.mono (firstSub Q (delta S)) (eMono sa)
    have cap : delta S ≤ Q.card := calc
      _  ≤  (S.powersetCard 2).card := card_le_card sdiff_subset
      _ = S.card.choose 2 := card_powersetCard ..
      _  ≤  k.choose 2 := Nat.choose_le_choose _ sc
      _ = _ := sz.symm
    have weight := NestedPlant.weight P (R S) S (rp S) outside (firstCard Q cap)
    refine mem_powersetCard.mpr ⟨?_,weight.trans (mem_powersetCard.mp legalP).2⟩
    exact union_subset (sdiff_subset.trans (mem_powersetCard.mp legalP).1) (eMono (subset_univ _))
  have high (S : Finset V) : ¬ComplementTheta.low (rel (G S)) k := by
    apply ThetaReserve.liftBlock f _ _ _ _ theta
    rintro i j ⟨dif,edge⟩
    refine ⟨dif,mem_union_left _ (mem_sdiff.mpr ⟨edge,?_⟩)⟩
    intro lost
    have inD (z : D) : f z∈(univ : Finset D).map f := mem_map.mpr ⟨z,mem_univ _,rfl⟩
    exact disjoint_left.mp dd (firstSub Q _ lost) (mem_powersetCard.mpr
      ⟨insert_subset (inD i) (singleton_subset_iff.mpr (inD j)),by simp [dif]⟩)
  have pos (T) (ht : T∈good) : accepts bank (G T) := by
    obtain ⟨valid,_⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp valid
    exact positive _ (gd T ta tc.le)
      ⟨T,mem_powersetCard.mpr ⟨subset_univ _,tc⟩,subset_union_right⟩
  have neg (T) (ht : T∈good) (S) (st : S⊆T) (sc : S.card < k) : ¬accepts bank (G S) := by
    obtain ⟨tk,ok⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp tk
    have cold (x) (xt : x∈T) : ∃ y∈T, y≠x ∧ ({x,y}:Finset V)∉P := by
      by_contra! allHot
      exact ok (Or.inl ⟨x,xt,allHot⟩)
    have uniq (K) (kk : K∈(univ : Finset V).powersetCard T.card)
        (hit : K.powersetCard 2⊆P∪T.powersetCard 2) : K=T := by
      by_contra ne
      exact ok (Or.inr ⟨K,kk,ne,hit⟩)
    have neq : S≠T := by intro eq; subst S; omega
    have missing := NestedPlant.negative univ S T P (R S) st neq uniq cold
    rw [tc] at missing
    exact negative _ (mem_filter.mpr ⟨gd S (st.trans ta) sc.le,high S,missing⟩)
  have mono (T) (_ : T∈good) (S) (st : S⊆T) : G T\G S ⊆ T.powersetCard 2\S.powersetCard 2 :=
    NestedPlant.growth P _ _ S T (firstMono Q (card_le_card (sdiff_subset_sdiff (eMono st) Subset.rfl)))
  have base (S : Finset V) : B⊆G S := by
    intro e eb
    exact mem_union_left _ (mem_sdiff.mpr ⟨bsub eb,fun er => (mem_sdiff.mp (qsub (firstSub Q _ er))).2 eb⟩)
  have total := NestedCount.count A good (filter_subset ..) G bank pos neg mono
    (fun i j S _ _ big off => wide i j big (off.mono_left (base S)))
  exact many.trans (Nat.mul_le_mul_left _ total)
end UseBackground

namespace HybridUnrestricted
open Finset HybridCapacity UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

theorem tradeoff (A : Finset V) (f : D ↪ V) {k m r d h a b : Nat}
    (bank : Fin a → Fin b → Finset (Finset V)) (legal : ∀ i j, bank i j⊆edgeSet V)
    (half : (Fintype.card V).choose 2=2*m) (kr : k^2 ≤ Fintype.card D) (ak : k ≤ A.card)
    (smallR : r ≤ m) (prefixFrac : 8*(2*m-r) ≤ 5*(2*m))
    (poolSize : k.choose 2+r+A.card.choose 2+(Fintype.card D).choose 2 ≤ m)
    (price : 8*(a*b)*5^d ≤ 8^d) (hk : 2*h+1 ≤ k)
    (margin : 32*k*(k*Fintype.card V) ≤ 2^h) (cold : 32*k ≤ 2^(k-1))
    (positive : ∀ g∈(edgeSet V).powersetCard m, clan g k → accepts bank g)
    (negative : ∀ g∈favorable V m k, ¬accepts bank g) :
    A.card.choose k ≤ 2*a*d^k := by
  classical
  let Wide := {p : Fin a × Fin b // d ≤ (bank p.1 p.2).card}
  let J := Fintype.card Wide
  let idx := Fintype.equivFin Wide
  let C := fun j : Fin J => bank (idx.symm j).val.1 (idx.symm j).val.2
  have jb : J ≤ a*b := by
    simpa [J,Wide,Fintype.card_prod] using (Fintype.card_subtype_le (fun p : Fin a × Fin b =>
      d ≤ (bank p.1 p.2).card))
  have cbud : 8*J*5^d ≤ 8^d :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jb)).trans price
  obtain ⟨P,hp,B,hb,Q,q,sz,da,dd,touch,theta,many⟩ := GraphBackground.select A f C
    half kr ak smallR prefixFrac poolSize (fun j => legal _ _) (fun j => (idx.symm j).property)
    cbud hk margin cold
  have lights (i j) (large : d < (bank i j).card) : ¬Disjoint B (bank i j) := by
    let entry : Wide := ⟨(i,j),large.le⟩
    have eq : C (idx entry) = bank i j := by simp [C,entry]
    rw [←eq]; exact touch _
  have out := UseBackground.floor A f bank P B Q hp (mem_powersetCard.mp hb).1
    q sz da dd lights theta many positive negative
  simpa [Nat.mul_assoc] using out
end HybridUnrestricted

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow

namespace WidthPower
open Finset PadBranchFloor
open scoped Classical

theorem power {a w n k r : ℕ} (kw : 0 < k*w) (room : k*w*r ≤ n+1-k)
    (count : n.choose k ≤ a*w^k) : r^k ≤ a := by
  have h : (k*w*r)^k  ≤  k.factorial*n.choose k := calc
    _  ≤  (n+1-k)^k := Nat.pow_le_pow_left room k
    _  ≤  n.descFactorial k := Nat.pow_sub_le_descFactorial n k
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose ..
  have upper := Nat.mul_le_mul (Nat.factorial_le_pow k) count
  have j := h.trans upper
  have l : (k*w*r)^k=(k*w)^k*r^k := Nat.mul_pow .. 
  have rr : k^k*(a*w^k)=(k*w)^k*a := by rw [Nat.mul_pow]; ac_rfl
  rw [l,rr] at j
  exact (Nat.mul_le_mul_left_iff (Nat.pow_pos kw)).mp j
end WidthPower

namespace WindowParameters
def k (u : Nat) := 2^(u+8)
def n (u : Nat) := (k u)^4
def v (u : Nat) := 80*n u
def unit (u : Nat) := 5*n u*(v u-1)
def h (u : Nat) := 2^(u+7)-1

theorem kbig (u : Nat) : 256 ≤ k u := by
  change 2^8 ≤ 2^(u+8)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fitsExponent (u : Nat) : 12+6*(u+8) ≤ h u := by
  unfold h
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show u+1+7=(u+7)+1 by omega,Nat.pow_succ]
    omega

theorem margin (u : Nat) : 32*k u*(k u*v u) ≤ 2^(h u) := by
  have cost : 32*k u*(k u*v u) = 2560*(k u)^6 := by unfold v n; ring
  have pp : (k u)^6=2^(6*(u+8)) := by unfold k; rw [←Nat.pow_mul,Nat.mul_comm]
  calc
    _ = _ := cost
    _  ≤  2^12*(k u)^6 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(12+6*(u+8)) := by rw [pp,Nat.pow_add]
    _  ≤  _ := Nat.pow_le_pow_right (by decide) (fitsExponent u)

theorem room (u : Nat) :
    2*h u+1 ≤ k u ∧ 32*k u ≤ 2^(k u-1) ∧ k u ≤ n u ∧
    (v u).choose 2=8*unit u ∧
    (k u).choose 2+3*unit u+(16*n u).choose 2+(16*n u).choose 2  ≤  4*unit u := by
  have large := kbig u
  have positive : 0 < k u := by omega
  have kn : k u ≤ n u := by
    unfold n
    calc k u = k u^1 := (pow_one _).symm
         _  ≤  _ := Nat.pow_le_pow_right positive (by decide)
  have halfK : 2*h u+1 ≤ k u := by
    unfold h k
    rw [show u+8=(u+7)+1 by omega,Nat.pow_succ 2 (u+7)]
    have hp := Nat.two_pow_pos (u+7); omega
  have evenV : (v u).choose 2=8*unit u := by
    rw [Nat.choose_two_right]
    have identity : v u*(v u-1) = (8*unit u)*2 := by unfold unit v; ring
    rw [identity,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have cv : k u*v u ≥ 1 := Nat.mul_pos positive (by unfold v; omega)
  have upper := (Nat.le_mul_of_pos_right (32*k u) cv).trans (margin u)
  have cold := upper.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show h u ≤ k u-1 by omega))
  refine ⟨halfK,cold,kn,evenV,?_⟩
  let N := n u
  have nn : 1 ≤ N := by dsimp [N]; omega
  have triangle : (16*N).choose 2 = 8*N*(16*N-1) := by
    rw [Nat.choose_two_right]
    have id : 16*N*(16*N-1)=(8*N*(16*N-1))*2 := by ring
    rw [id,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have bound : (16*N).choose 2 ≤ 128*(N*N) := by
    rw [triangle]
    calc
      _  ≤  8*N*(16*N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have cl : (k u).choose 2 ≤ N*N := calc
    _  ≤  (k u)^2 := Nat.choose_le_pow _ _
    _  ≤  N^2 := Nat.pow_le_pow_left kn 2
    _ = _ := by ring
  have lower : 395*(N*N) ≤ unit u := calc
    _ = (5*N)*(79*N) := by ring
    _  ≤  (5*N)*(80*N-1) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := rfl
  change (k u).choose 2+3*unit u+(16*N).choose 2+(16*N).choose 2  ≤  4*unit u
  omega

theorem price {a b : Nat} (u : Nat) (ha : a ≤ 2^(k u)) (hb : b ≤ 2^(k u)) :
    8*(a*b)*5^(8*k u) ≤ 8^(8*k u) := by
  have large := kbig u
  have eight : 8 ≤ 2^(k u) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k u by omega)
  have prod := Nat.mul_le_mul eight (Nat.mul_le_mul ha hb)
  calc
    _  ≤  (2^(k u)*(2^(k u)*2^(k u)))*5^(8*k u) := Nat.mul_le_mul_right _ prod
    _ = (8*5^8)^(k u) := by rw [Nat.mul_pow,Nat.pow_mul]; simp only [show 8=2*(2*2) by decide,Nat.mul_pow]
    _  ≤  (8^8)^(k u) := Nat.pow_le_pow_left (by decide) _
    _ = _ := (Nat.pow_mul ..).symm

theorem impossible {a : Nat} (u : Nat) (ha : a ≤ 2^(k u))
    (hard : (16*n u).choose (k u)  ≤  2*a*(8*k u)^(k u)) : False := by
  have large := kbig u
  have kp : 0 < k u := by omega
  have k2 : k u*k u ≤ (k u)^4 := by
    calc _ = (k u)^2 := by ring
         _  ≤  _ := Nat.pow_le_pow_right kp (by decide)
  have k4 : 4*(k u)^2  ≤  (k u)^4 := by
    have sq : 4  ≤  (k u)^2 := by nlinarith
    have mult := Nat.mul_le_mul_right ((k u)^2) sq
    calc _  ≤  _ := mult
         _ = _ := by ring
  have kn := (room u).2.2.1
  have need : k u*(8*k u)*4  ≤  (16*n u)+1-k u := by
    have e : k u*(8*k u)*4=32*(k u)^2 := by ring
    change 4*(k u)^2 ≤ n u at k4
    omega
  have up := WidthPower.power (a:=2*a) (w:=8*k u) (r:=4) (Nat.mul_pos kp (by omega)) need hard
  have more : 2*2^(k u) < 4^(k u) := by
    rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (show 2 < 2^(k u) by
      exact lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.two_pow_pos _)
  omega

end WindowParameters

namespace WindowExponential
open Finset HybridCapacity UniformCliqueLayer WindowParameters
open scoped Classical




theorem fanIn (u a b : Nat) (bank : Fin a → Fin b → Finset (Finset (Fin (v u))))
    (legal : ∀ i j, bank i j⊆edgeSet (Fin (v u)))
    (positive : ∀ g∈(edgeSet (Fin (v u))).powersetCard ((v u).choose 2/2),
      clan g (k u) → accepts bank g)
    (negative : ∀ g∈favorable (Fin (v u)) ((v u).choose 2/2) (k u), ¬accepts bank g) :
    2^(k u) < a ∨ 2^(k u) < b := by
  classical
  by_contra! caps
  obtain ⟨hk,cold,kn,edges,space⟩ := room u
  have trueHalf : (v u).choose 2/2=4*unit u := by omega
  rw [trueHalf] at positive negative
  have base : 16*n u ≤ v u := by unfold v; omega
  let f : Fin (16*n u) ↪ Fin (v u) := ⟨Fin.castLE base,Fin.castLE_injective base⟩
  let A := (univ : Finset (Fin (16*n u))).map f
  have ac : A.card=16*n u := by simp [A]
  have large := kbig u
  let _ : Nonempty (Fin (16*n u)) := ⟨⟨0,by omega⟩⟩
  have th : (k u)^2 ≤ 16*n u := by
    have h : (k u)^2 ≤ (k u)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    change (k u)^2 ≤ n u at h
    omega
  have out := HybridUnrestricted.tradeoff A f (k:=k u) (m:=4*unit u) (r:=3*unit u)
    (d:=8*k u) (h:=h u) bank legal (by simpa only [Fintype.card_fin] using (show (v u).choose 2=2*(4*unit u) by omega))
    (by simpa using th) (by rw [ac]; omega) (by omega) (by omega)
    (by simpa only [ac,Fintype.card_fin] using space) (price u caps.1 caps.2) hk
    (by simpa using margin u) cold positive negative
  rw [ac] at out
  exact impossible u caps.1 out

end WindowExponential

end PEqualNP.Outside.L_clb_827_aux.CliqueWindow


namespace PEqualNP.Outside.L_clb_827_aux.CliqueParity

namespace ParityBlocks
open Finset
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer
open scoped Classical
abbrev E (V : Type) := Finset (Finset V)
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

def lift {V W : Type} (f : V ↪ W) (G : E V) := G.map (mapEmbedding f).toEmbedding
def join (G : E A) (H : E B) : E (A ⊕ B) := lift .inl G ∪ lift .inr H

theorem memLift {V W : Type} (f : V ↪ W) (g : E V) (e : Finset V) :
    e.map f ∈ lift f g ↔ e∈g := by
  exact mem_map' (mapEmbedding f).toEmbedding

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem leftOnly (s : Finset (A⊕B)) (G : E A) (h : s ∈ lift .inl G) :
    ∀ b : B, Sum.inr b ∉ s := by
  obtain ⟨e,_,rfl⟩ := mem_map.mp h
  intro b; change Sum.inr b ∉ e.map .inl
  simp
omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem rightOnly (s : Finset (A⊕B)) (H : E B) (h : s ∈ lift .inr H) :
    ∀ a : A, Sum.inl a ∉ s := by
  obtain ⟨e,_,rfl⟩ := mem_map.mp h
  intro a; change Sum.inl a ∉ e.map .inr
  simp

omit [Fintype A] [Fintype B] in
theorem leftEdge (g : E A) (h : E B) (a b : A) :
    ({Sum.inl a,Sum.inl b}:Finset (A⊕B))∈join g h ↔ {a,b}∈g := by
  have eq : ({a,b}:Finset A).map (.inl : A ↪ A⊕B) = {Sum.inl a,Sum.inl b} := by simp
  rw [join,mem_union,←eq,(memLift _ _ _)]
  exact or_iff_left (fun v => rightOnly _ h v a (by simp))
omit [Fintype A] [Fintype B] in
theorem rightEdge (g : E A) (h : E B) (a b : B) :
    ({Sum.inr a,Sum.inr b}:Finset (A⊕B))∈join g h ↔ {a,b}∈h := by
  have eq : ({a,b}:Finset B).map (.inr : B ↪ A⊕B) = {Sum.inr a,Sum.inr b} := by simp
  rw [join,mem_union,←eq,(memLift _ _ _)]
  exact or_iff_right (fun v => leftOnly _ g v a (by simp))
omit [Fintype A] [Fintype B] in
theorem cross (g : E A) (h : E B) (a : A) (b : B) :
    ({Sum.inl a,Sum.inr b}:Finset (A⊕B))∉join g h := by
  intro e
  rcases mem_union.mp e with l|r
  · exact leftOnly _ g l b (by simp)
  · exact rightOnly _ h r a (by simp)

theorem pairClique {V : Type} [DecidableEq V] [Fintype V] (g : E V) (k : Nat) :
    clan g k ↔ ∃ S : Finset V, S.card=k ∧ ∀ a∈S, ∀ b∈S, a≠b → {a,b}∈g := by
  constructor
  · rintro ⟨S,s,cl⟩
    refine ⟨S,(mem_powersetCard.mp s).2,fun a ha b hb ne => ?_⟩
    exact cl (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩)
  · rintro ⟨S,sz,cl⟩
    refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,?_⟩
    intro e he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,dif,rfl⟩ := card_eq_two.mp sz
    exact cl p (sub (by simp)) q (sub (by simp)) dif

theorem joinClique (g : E A) (h : E B) (k : Nat) :
    clan (join g h) k ↔ clan g k ∨ clan h k := by
  simp only [pairClique]
  constructor
  · rintro ⟨S,size,cl⟩
    have card := card_toLeft_add_card_toRight (u:=S)
    by_cases empty : S.toLeft=∅
    · right
      refine ⟨S.toRight,by simp_all,?_⟩
      intro p hp q hq dif
      exact (rightEdge g h p q).mp (cl _ (mem_toRight.mp hp) _ (mem_toRight.mp hq) (by simpa using dif))
    · obtain ⟨a,al⟩ := nonempty_iff_ne_empty.mpr empty
      have none : S.toRight=∅ := eq_empty_iff_forall_notMem.mpr (fun b br =>
        cross g h a b (cl _ (mem_toLeft.mp al) _ (mem_toRight.mp br) (by simp)))
      left
      refine ⟨S.toLeft,by simp_all,?_⟩
      intro p hp q hq dif
      exact (leftEdge g h p q).mp (cl _ (mem_toLeft.mp hp) _ (mem_toLeft.mp hq) (by simpa using dif))
  · rintro (⟨S,sz,cl⟩|⟨S,sz,cl⟩)
    · refine ⟨S.map .inl,by simpa,?_⟩
      rintro _ hp _ hq dif
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
      exact (leftEdge g h a b).mpr (cl a ha b hb (fun e => dif (congrArg Sum.inl e)))
    · refine ⟨S.map .inr,by simpa,?_⟩
      rintro _ hp _ hq dif
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
      exact (rightEdge g h a b).mpr (cl a ha b hb (fun e => dif (congrArg Sum.inr e)))

theorem liftLegal {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (g : E V) (legal : g⊆edgeSet V) : lift f g ⊆ edgeSet W := by
  intro e he
  obtain ⟨s,hs,rfl⟩ := mem_map.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_map f).trans (mem_powersetCard.mp (legal hs)).2⟩

theorem joinLegal (g : E A) (h : E B) (ga : g⊆edgeSet A) (hb : h⊆edgeSet B) :
    join g h⊆edgeSet (A⊕B) := union_subset (liftLegal _ _ ga) (liftLegal _ _ hb)

omit [Fintype B] in
theorem joinSize (g : E A) (h : E B) (ga : g⊆edgeSet A) : (join g h).card=g.card+h.card := by
  have dis : Disjoint (lift (.inl : A ↪ A⊕B) g) (lift .inr h) := by
    apply disjoint_left.mpr
    intro e ea eb
    obtain ⟨s,hs,rfl⟩ := mem_map.mp ea
    have two := (mem_powersetCard.mp (ga hs)).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    exact rightOnly _ h eb a (mem_map.mpr ⟨a,ha,rfl⟩)
  rw [join,card_union_of_disjoint dis]
  simp [lift]

end ParityBlocks

namespace ParityReservoir
open Finset ParityBlocks
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.WindowParameters
open scoped Classical
abbrev Board (r : Nat) := Fin 16 × Fin r
def colorClass (r : Nat) (i : Fin 16) : Finset (Board r) := univ.image (Prod.mk i)
def reservoir (r : Nat) := edgeSet (Board r) \ univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)

theorem cap (r : Nat) : 120*(r*r) ≤ (reservoir r).card := by
  classical
  have rc (i : Fin 16) : (colorClass r i).card=r := by
    have inj : Function.Injective (fun t : Fin r => (i,t)) := fun _ _ eq => congrArg Prod.snd eq
    simp [colorClass,card_image_of_injective _ inj]
  have removed : (univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)).card ≤ 16*r.choose 2 := calc
    _  ≤  ∑ i : Fin 16, ((colorClass r i).powersetCard 2).card := card_biUnion_le
    _ = _ := by simp [card_powersetCard,rc]
  have total : (edgeSet (Board r)).card=(16*r).choose 2 := by simp [edgeSet,card_powersetCard,Fintype.card_prod]
  have cnt := le_card_sdiff (univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)) (edgeSet (Board r))
  rw [total] at cnt
  have twice (s : Nat) : 2*s.choose 2=s*(s-1) := by
    cases s with
    | zero => decide
    | succ t => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq t 1).symm
  have a := twice (16*r)
  have b := twice r
  have eq : (16*r).choose 2=120*(r*r)+16*r.choose 2 := by
    cases r with
    | zero => decide
    | succ z =>
      rw [show 16*(z+1)-1=16*z+15 by omega] at a
      simp only [Nat.add_one_sub_one] at b
      nlinarith
  unfold reservoir
  omega

theorem noClan (r k : Nat) (large : 16 < k) {h : E (Board r)} (sub : h⊆reservoir r) : ¬clan h k := by
  classical
  rintro ⟨S,hS,cl⟩
  have size := (mem_powersetCard.mp hS).2
  have inj : Set.InjOn Prod.fst (S : Set (Board r)) := by
    intro a ha b hb eq
    by_contra ne
    have pair := sub (cl (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩))
    apply (mem_sdiff.mp pair).2
    apply mem_biUnion.mpr
    refine ⟨a.1,mem_univ _,mem_powersetCard.mpr ⟨insert_subset ?_ (singleton_subset_iff.mpr ?_),card_pair ne⟩⟩
    · exact mem_image.mpr ⟨a.2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨b.2,mem_univ _,by rw [eq]⟩
  have bound := card_le_univ (S.image Prod.fst)
  rw [card_image_of_injOn inj,Fintype.card_fin,size] at bound
  omega

def width (u : Nat) := 2^(u+4)*(3*k u-2)

theorem roomForFiller (u : Nat) :
    2*k u+(k u)^2+16*width u=4*(k u)^2 ∧
    (4*(k u)^2).choose 2/2  ≤  120*(width u*width u) ∧
    (2*k u).choose 2 + ((k u)^2).choose 2  ≤  (4*(k u)^2).choose 2/2 := by
  let K := k u
  let D := K^2
  let R := width u
  have large : 256 ≤ K := kbig u
  have fact : K = 16*2^(u+4) := by
    dsimp [K,k]
    rw [show u+8=4+(u+4) by omega,Nat.pow_add]
  have a : 16*R+2*K=3*D := by
    calc 16*R+2*K = K*(3*K-2)+2*K := by unfold R width; rw [←Nat.mul_assoc,←fact]
         _ = K*((3*K-2)+2) := by ring
         _ = 3*D := by rw [Nat.sub_add_cancel (show 2 ≤ 3*K by omega)]; dsimp [D]; ring
  have lower : 32*K ≤ D := by dsimp [D]; nlinarith
  have ratio : 11*D ≤ 60*R := by omega
  have sq := Nat.mul_self_le_mul_self ratio
  have size : (4*D).choose 2/2 = D*(4*D-1) := by
    rw [Nat.choose_two_right,Nat.div_div_eq_div_mul]
    have e : 4*D*(4*D-1)=(D*(4*D-1))*4 := by ring
    rw [e,Nat.mul_div_cancel _ (by decide : 0 < 2*2)]
  have up := Nat.mul_le_mul_left D (Nat.sub_le (4*D) 1)
  have lo := Nat.mul_le_mul_left D (show 3*D ≤ 4*D-1 by omega)
  have ea := Nat.choose_le_pow (2*K) 2
  have eb := Nat.choose_le_pow D 2
  change 2*K+D+16*R=4*D ∧ _ ≤ 120*(R*R) ∧ _ ≤ _
  change 2*K+D+16*R=4*D ∧ (4*D).choose 2/2 ≤ 120*(R*R) ∧ (2*K).choose 2+D.choose 2 ≤ (4*D).choose 2/2
  rw [size]
  have ds : (2*K)^2=4*D := by dsimp [D]; ring
  rw [ds] at ea
  refine ⟨by omega,by nlinarith,?_⟩
  have dpos : 2 ≤ D := by omega
  nlinarith [Nat.mul_le_mul_left D dpos]

end ParityReservoir

end PEqualNP.Outside.L_clb_827_aux.CliqueParity


namespace PEqualNP.Outside.L_clb_827_aux.CliqueParity

namespace ParityPairs
open Finset
open scoped Classical
abbrev Vertex (n : Nat) := Fin (n+1) × Bool

def parity (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => parity x i ^^ x i

def step (n : Nat) (x : Nat → Bool) (p q : Vertex n) : Prop :=
  (q.1.val=p.1.val+1 → q.2=(p.2 ^^ x p.1.val)) ∧
  (p.1.val=n → q.1.val=0 → q.2=(p.2 ^^ x n))

def adj (n : Nat) (x : Nat → Bool) (p q : Vertex n) : Prop :=
  p.1≠q.1 ∧ step n x p q ∧ step n x q p

theorem symmetric (n x) (p q : Vertex n) : adj n x p q → adj n x q p :=
  fun h => ⟨h.1.symm,h.2.2,h.2.1⟩

def hasClique (n : Nat) (x : Nat → Bool) := ∃ K : Finset (Vertex n),
  K.card=n+1 ∧ ∀ p∈K, ∀ q∈K, p≠q → adj n x p q

theorem transversal (n : Nat) (nz : 0 < n) (x : Nat → Bool) : hasClique n x ↔ ∃ s : Fin (n+1) → Bool,
    (∀ i : Fin n, s i.succ = (s i.castSucc ^^ x i.val)) ∧
    s 0 = (s (Fin.last n) ^^ x n) := by
  classical
  constructor
  · rintro ⟨K,sz,edges⟩
    have inj : Set.InjOn Prod.fst (K : Set (Vertex n)) := by
      intro p hp q hq eq
      by_contra ne
      exact (edges p hp q hq ne).1 eq
    have full : K.image Prod.fst = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn inj,sz,Fintype.card_fin]
    have has (i : Fin (n+1)) : ∃ b : Bool, (i,b)∈K := by
      have h : i∈K.image Prod.fst := full ▸ mem_univ i
      obtain ⟨⟨j,b⟩,mem,eq⟩ := mem_image.mp h
      exact ⟨b,eq ▸ mem⟩
    let s (i : Fin (n+1)) := Classical.choose (has i)
    have mem (i) : (i,s i)∈K := Classical.choose_spec (has i)
    refine ⟨s,?_,?_⟩
    · intro i
      have ne : (i.castSucc,s i.castSucc) ≠ (i.succ,s i.succ) := by
        intro e
        have := congrArg (fun p : Vertex n => p.1.val) e
        simp at this
      exact (edges _ (mem _) _ (mem _) ne).2.1.1 rfl
    · have ne : (Fin.last n,s (Fin.last n)) ≠ (0,s 0) := by
        intro e
        have eq := congrArg (fun p : Vertex n => p.1.val) e
        exact (Nat.ne_of_gt nz) eq
      exact (edges _ (mem _) _ (mem _) ne).2.1.2 rfl rfl
  · rintro ⟨s,follow,close⟩
    let f (i : Fin (n+1)) : Vertex n := (i,s i)
    have inj : Function.Injective f := fun _ _ eq => congrArg Prod.fst eq
    refine ⟨univ.image f,by simp [card_image_of_injective _ inj],?_⟩
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have stepOk (i j : Fin (n+1)) : step n x (f i) (f j) := by
      constructor
      · intro next
        change j.val=i.val+1 at next
        let t : Fin n := ⟨i.val,by omega⟩
        have ii : t.castSucc=i := Fin.ext rfl
        have jj : t.succ=j := Fin.ext next.symm
        change s j = (s i ^^ x i.val)
        calc s j = s t.succ := congrArg s jj.symm
             _ = (s t.castSucc ^^ x t.val) := follow t
             _ = _ := by rw [ii]
      · intro last start
        have ii : i=Fin.last n := Fin.ext last
        have jj : j=0 := Fin.ext start
        simpa [f,ii,jj] using close
    exact ⟨fun eq => ne (congrArg f eq),stepOk i j,stepOk j i⟩

theorem detects (n : Nat) (nz : 0 < n) (x : Nat → Bool) :
    hasClique n x ↔ parity x (n+1)=false := by
  rw [transversal n nz x]
  constructor
  · rintro ⟨s,follow,close⟩
    have law (i : Nat) (hi : i ≤ n) : s ⟨i,by omega⟩ = (s 0 ^^ parity x i) := by
      induction i with
      | zero => simp [parity]
      | succ i ih =>
        let t : Fin n := ⟨i,by omega⟩
        have a := follow t
        change s ⟨i+1,_⟩ = (s ⟨i,_⟩ ^^ x i) at a
        rw [a,ih (by omega),parity,Bool.xor_assoc]
    have e : s (Fin.last n) = _ := law n (le_refl n)
    rw [e] at close
    change (parity x n ^^ x n)=false
    have cancel : ∀ a b c : Bool, a = ((a ^^ b) ^^ c) → (b ^^ c) = false := by decide
    exact cancel _ _ _ close
  · intro even
    let s (i : Fin (n+1)) := parity x i.val
    refine ⟨s,fun i => rfl,?_⟩
    exact even.symm

end ParityPairs

namespace ParityEdges
open Finset ParityPairs
open scoped Classical
abbrev Col (n : Nat) := {p : Fin (n+1) × Fin (n+1) // p.1 < p.2}
abbrev Wire (n : Nat) := Col n × (Bool × Bool)

def labels {n} (c : Col n) (bits : Bool × Bool) : Vertex n × Vertex n :=
  ((c.val.1,bits.1),(c.val.2,bits.2))

def pairSet {n} (w : Wire n) : Finset (Vertex n) :=
  {(labels w.1 w.2).1,(labels w.1 w.2).2}

private theorem ordered {n} (w : Wire n) : (labels w.1 w.2).1.1 < (labels w.1 w.2).2.1 :=
  w.1.property

private theorem recover {V : Type} [DecidableEq V] {p q r s : V} (key : V → Nat)
    (lt₁ : key p < key q) (lt₂ : key r < key s) (eq : ({p,q} : Finset V)={r,s}) :
    p=r ∧ q=s := by
  have hp : p∈({r,s}:Finset V) := eq ▸ (by simp)
  have hq : q∈({r,s}:Finset V) := eq ▸ (by simp)
  rcases (show p=r ∨ p=s by simpa using hp) with h|h <;>
    rcases (show q=r ∨ q=s by simpa using hq) with j|j <;> subst_vars <;> simp_all; omega

theorem embed {n} : Function.Injective (@pairSet n) := by
  rintro ⟨⟨⟨i,j⟩,ij⟩,⟨a,b⟩⟩ ⟨⟨⟨i',j'⟩,ij'⟩,⟨a',b'⟩⟩ eq
  obtain ⟨h,t⟩ := recover (fun p : Vertex n => p.1.val) ij ij' eq
  change (i,a)=(i',a') at h
  change (j,b)=(j',b') at t
  cases h; cases t; rfl

def cyclePair {n} (c : Col n) := c.val.2.val=c.val.1.val+1 ∨ (c.val.1.val=0 ∧ c.val.2.val=n)
instance {n} (c : Col n) : Decidable (cyclePair c) := by unfold cyclePair; infer_instance

def index {n} (c : Col n) := if c.val.2.val=c.val.1.val+1 then c.val.1.val else n

def choices {n} (x : Nat → Bool) (c : Col n) : Finset (Bool × Bool) :=
  if cyclePair c then univ.image (fun a => (a,a ^^ x (index c))) else univ

theorem number {n} (x : Nat → Bool) (c : Col n) :
    (choices x c).card = if cyclePair c then 2 else 4 := by
  by_cases h : cyclePair c
  · have inject : Function.Injective (fun a : Bool => (a,a ^^ x (index c))) := fun _ _ eq => congrArg Prod.fst eq
    simp [choices,h]
  · simp [choices,h,Fintype.card_prod]

private theorem matchNext : ∀ a b v : Bool,
    (a=true ∧ b=(!v) ∨ a=false ∧ b=v) ↔ b=(a ^^ v) := by decide
private theorem matchBack : ∀ a b v : Bool,
    (a=true ∧ b=(!v) ∨ a=false ∧ b=v) ↔ a=(b ^^ v) := by decide

theorem valid {n} (big : 2 ≤ n) (x : Nat → Bool) (c : Col n) (t : Bool × Bool) :
    t ∈ choices x c ↔ adj n x (labels c t).1 (labels c t).2 := by
  rcases c with ⟨⟨i,j⟩,lt⟩
  rcases t with ⟨a,b⟩
  obtain ⟨iv,hi⟩ := i; obtain ⟨jv,hj⟩ := j
  change iv < jv at lt
  have diff : (⟨iv,hi⟩ : Fin (n+1)) ≠ ⟨jv,hj⟩ := fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  have ii : iv≠n := by omega
  have notBack : iv≠jv+1 := by omega
  by_cases succ : jv=iv+1 <;> by_cases first : iv=0 <;> by_cases last : jv=n <;>
    simp_all [choices,cyclePair,index,adj,step,labels] <;> first | omega | exact matchNext .. | exact matchBack ..
  
def wires (n : Nat) (x : Nat → Bool) : Finset (Wire n) :=
  univ.biUnion (fun c => (choices x c).image (Prod.mk c))

def graph (n : Nat) (x : Nat → Bool) := (wires n x).image pairSet

theorem wireSize (n : Nat) (x : Nat → Bool) : (graph n x).card =
    ∑ c : Col n, if cyclePair c then 2 else 4 := by
  classical
  have dis : ((univ : Finset (Col n)) : Set (Col n)).PairwiseDisjoint
      (fun c => (choices x c).image (Prod.mk c)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hz kz
    obtain ⟨s,_,eq⟩ := mem_image.mp hz
    obtain ⟨t,_,eq'⟩ := mem_image.mp kz
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))
  rw [graph,card_image_of_injective _ embed,wires,card_biUnion dis]
  apply sum_congr rfl
  intro c _
  rw [card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),number]

theorem wireMem {n} (x : Nat → Bool) (w : Wire n) : w∈wires n x ↔ w.2∈choices x w.1 := by
  rcases w with ⟨c,t⟩
  simp [wires]

theorem graphLegal {n} (x : Nat → Bool) :
    graph n x ⊆ (univ : Finset (Vertex n)).powersetCard 2 := by
  intro e he
  obtain ⟨w,_,rfl⟩ := mem_image.mp he
  have ne : (labels w.1 w.2).1 ≠ (labels w.1 w.2).2 := by
    intro eq
    exact (ne_of_lt (ordered w)) (congrArg Prod.fst eq)
  exact mem_powersetCard.mpr ⟨subset_univ _,Finset.card_pair ne⟩

theorem undirected {n} (big : 2 ≤ n) (x : Nat → Bool) (p q : Vertex n) (dif : p≠q) :
    ({p,q}:Finset (Vertex n)) ∈ graph n x ↔ adj n x p q := by
  constructor
  · intro hit
    obtain ⟨w,mem,eq⟩ := mem_image.mp hit
    have good := (valid big x w.1 w.2).mp ((wireMem x w).mp mem)
    let r := (labels w.1 w.2).1
    let s := (labels w.1 w.2).2
    change ({r,s}:Finset (Vertex n))={p,q} at eq
    have ep : p∈({r,s}:Finset _) := eq.symm ▸ (by simp)
    have eq' : q∈({r,s}:Finset _) := eq.symm ▸ (by simp)
    rcases (show p=r ∨ p=s by simpa using ep) with a|a <;>
      rcases (show q=r ∨ q=s by simpa using eq') with b|b
    · exact False.elim (dif (a.trans b.symm))
    · simpa only [a,b,r,s] using good
    · simpa only [a,b,r,s] using symmetric n x _ _ good
    · exact False.elim (dif (a.trans b.symm))
  · have add (r s : Vertex n) (rs : r.1 < s.1) (h : adj n x r s) : ({r,s}:Finset _)∈graph n x := by
      let w : Wire n := (⟨(r.1,s.1),rs⟩,r.2,s.2)
      exact mem_image.mpr ⟨w,(wireMem x w).mpr ((valid big x w.1 w.2).mpr h),rfl⟩
    intro h
    rcases lt_or_gt_of_ne h.1 with lt|gt
    · exact add p q lt h
    · simpa only [pair_comm] using add q p gt (symmetric n x p q h)

theorem cliqueParity {n} (big : 2 ≤ n) (x : Nat → Bool) :
    PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.clan (graph n x) (n+1)
      ↔ parity x (n+1)=false := by
  rw [← detects n (by omega) x]
  constructor
  · rintro ⟨K,hK,cl⟩
    refine ⟨K,(mem_powersetCard.mp hK).2,?_⟩
    intro p hp q hq dif
    apply (undirected big x p q dif).mp
    exact cl (mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_pair dif⟩)
  · rintro ⟨K,sz,cl⟩
    refine ⟨K,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,?_⟩
    intro e he
    obtain ⟨es,two⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,dif,rfl⟩ := card_eq_two.mp two
    exact (undirected big x p q dif).mpr (cl p (es (by simp)) q (es (by simp)) dif)

end ParityEdges

end PEqualNP.Outside.L_clb_827_aux.CliqueParity


namespace PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem oneWitness {E : Type} [DecidableEq E] (U P : Finset E) (sub : P⊆U) (r : Nat) :
    ((U.powersetCard r).filter (P⊆·)).card  ≤  (U.card-P.card).choose (r-P.card) := by
  classical
  have h := Finset.card_le_card_of_injOn (s:=(U.powersetCard r).filter (P⊆·))
    (t:=(U\P).powersetCard (r-P.card)) (fun g => g\P)
    (by
      intro g hg
      obtain ⟨gg,pg⟩ := mem_filter.mp hg
      obtain ⟨gu,gr⟩ := mem_powersetCard.mp gg
      apply mem_powersetCard.mpr
      exact ⟨fun x hx => mem_sdiff.mpr ⟨gu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
        by rw [card_sdiff_of_subset pg,gr]⟩)
    (by
      intro g hg h hh eq
      have a := (mem_filter.mp hg).2
      have b := (mem_filter.mp hh).2
      simpa [sdiff_union_of_subset a,sdiff_union_of_subset b] using congrArg (· ∪ P) eq)
  simpa only [card_powersetCard,card_sdiff_of_subset sub] using h



theorem count [Nonempty V] (r k : Nat) (half : (Fintype.card V).choose 2=2*r)
    (room : k^2 ≤ Fintype.card V) (fits : k.choose 2 ≤ r) :
    let N := ((Fintype.card V).choose 2).choose r
    let Y := (favorable V r k).card
    2^(k.choose 2)*N  ≤  2*(2^(k.choose 2)*Y+(Fintype.card V).choose k*N) := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard r
  let bs := (univ : Finset V).powersetCard k
  let e := k.choose 2
  let toggle (g : Finset (Finset V)) := (U\g) ∪ (g\U)
  have sizeU : U.card=(Fintype.card V).choose 2 := by simp [U,edgeSet,card_powersetCard]
  have inv (g) : toggle (toggle g)=g := by
    ext x
    by_cases a : x∈U <;> by_cases b : x∈g <;> simp [toggle,a,b]
  have closed (g) (hg : g∈gs) : toggle g∈gs := by
    obtain ⟨gu,gr⟩ := mem_powersetCard.mp hg
    have z : g\U=∅ := sdiff_eq_empty_iff_subset.mpr gu
    simp only [toggle,z,union_empty]
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset,by rw [card_sdiff_of_subset gu,sizeU,gr,half]; omega⟩
  have comp (g) : rel (toggle g) = fun i j => i≠j ∧ ¬rel g i j := by
    funext i j
    apply propext
    by_cases diff : i=j
    · simp [rel,diff]
    · have present : ({i,j} : Finset V)∈U := by simp [U,edgeSet,Finset.card_pair diff]
      simp [toggle,rel,diff,present]
  have both := HalfLayerMass.paired gs toggle (Function.LeftInverse.injective inv) closed
    (fun g => ¬ComplementTheta.low (rel g) k) (fun g => clan g k) (by
      intro g _
      rw [comp]
      exact ComplementTheta.pair (rel g) k (by exact_mod_cast room))
  have covers : gs.filter (fun g => clan g k) = bs.biUnion (fun s => gs.filter ((s.powersetCard 2)⊆·)) := by
    ext g
    constructor
    · intro h
      obtain ⟨hg,s,hs,inc⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hg,inc⟩⟩
    · intro h
      obtain ⟨s,hs,hg⟩ := mem_biUnion.mp h
      obtain ⟨hg,inc⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hg,⟨s,hs,inc⟩⟩
  have bound (s) (hs : s∈bs) :
      (gs.filter ((s.powersetCard 2)⊆·)).card  ≤  (U.card-e).choose (r-e) := by
    have sc := (mem_powersetCard.mp hs).2
    have su : s.powersetCard 2⊆U := by
      intro p hp
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩
    simpa only [card_powersetCard,sc,e,gs] using oneWitness U (s.powersetCard 2) su r
  have badmax : (gs.filter fun g => clan g k).card  ≤  bs.card*((U.card-e).choose (r-e)) := calc
    _ = _ := congrArg Finset.card covers
    _  ≤  _ := Finset.card_biUnion_le
    _  ≤  _ := by simpa using Finset.sum_le_sum bound
  have ec : e ≤ U.card := by dsimp [e]; omega
  have eu : U.card-e+e=U.card := Nat.sub_add_cancel ec
  have er : r-e+e=r := Nat.sub_add_cancel fits
  have one := HalfLayerMass.fixedEdges e (U.card-e) (r-e) (by rw [eu,er,sizeU,half])
  rw [eu,er] at one
  have bad : 2^e*(gs.filter fun g => clan g k).card  ≤  bs.card*(U.card.choose r) := calc
    _  ≤  _ := Nat.mul_le_mul_left _ badmax
    _ = bs.card*(2^e*((U.card-e).choose (r-e))) := by ac_rfl
    _  ≤  _ := Nat.mul_le_mul_left _ one
  have tall := Nat.mul_le_mul_left (2^e) both
  have gcard : gs.card = U.card.choose r := card_powersetCard .. 
  have bcard : bs.card=(Fintype.card V).choose k := by simp [bs,card_powersetCard]
  change 2^e * ((Fintype.card V).choose 2).choose r  ≤ 
    2*(2^e * (gs.filter fun g => ¬ComplementTheta.low (rel g) k ∧ ¬clan g k).card+
      (Fintype.card V).choose k*((Fintype.card V).choose 2).choose r)
  rw [←sizeU,←bcard,←gcard]
  rw [←gcard] at bad
  rw [Nat.mul_left_comm (2^e) 2,Nat.mul_add] at tall
  exact tall.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left bad _))
end PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer


namespace PEqualNP.Outside.L_clb_827_aux.CliqueParity

namespace ParityGuard
open Finset
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.WindowParameters
open scoped Classical

theorem existsGuard (u : Nat) :
    ∃ G∈(PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.edgeSet (Fin ((k u)^2))).powersetCard (((k u)^2).choose 2/2),
      ¬ PEqualNP.Outside.L_clb_827_aux.CliqueWindow.ComplementTheta.low (PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.rel G) (k u) ∧
      ¬ PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.clan G (k u) := by
  classical
  let K := k u
  let D := K^2
  let m := D.choose 2/2
  have big : 256 ≤ K := kbig u
  have kd : K ≤ D := by dsimp [D]; nlinarith
  have sq : 2*K ≤ D := by dsimp [D]; nlinarith
  have cap : D+K ≤ v u := by
    have cap' : D ≤ n u := Nat.pow_le_pow_right (show 0 < K by omega) (by decide : 2 ≤ 4)
    unfold v; omega
  obtain ⟨hk,_,_,_,_⟩ := room u
  have rc := PEqualNP.Outside.L_clb_827_aux.CliqueWindow.RivalTail.ratio (k:=K) (v:=D+K) (j:=K) (h:=h u) (le_refl _) (by omega) hk
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans (margin u))
  have cost : (32*K)*D.choose K ≤ 2^(K.choose 2) := by simpa using rc
  have ke : K=2*(2^(u+7)) := by dsimp [K,k]; rw [show u+8=(u+7)+1 by omega,Nat.pow_succ']
  have four : ∃ t, D=4*t := ⟨(2^(u+7))^2,by dsimp [D]; rw [ke]; ring⟩
  obtain ⟨s,sd⟩ := four
  have half : D.choose 2=2*m := by
    dsimp [m]; rw [Nat.choose_two_right]
    have id : D*(D-1) = 2*(2*(s*(D-1))) := by nth_rw 1 [sd]; ring
    rw [id,Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have fits : K.choose 2 ≤ m := by
    have le := Nat.choose_le_choose 2 sq
    rw [Nat.choose_two_right] at le
    have prod := Nat.mul_le_mul (show K ≤ 2*K by omega) (show K-1 ≤ 2*K-1 by omega)
    have b := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K (show K-1 ≤ 2*K-1 by omega))
    rw [Nat.choose_two_right]
    have id : 2*K*(2*K-1)=2*(K*(2*K-1)) := by ring
    rw [id,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at le
    omega
  have non : Nonempty (Fin D) := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty (Fin D) := non
  have count := PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.count (V:=Fin D) m K (by simpa using half) (by simp [D]) fits
  simp only [Fintype.card_fin] at count
  have pos : 0 < (D.choose 2).choose m := Nat.choose_pos (by omega)
  have bc := Nat.choose_pos kd
  have realGap : 2*D.choose K < 2^(K.choose 2) :=
    lt_of_lt_of_le ((Nat.mul_lt_mul_right (by omega : 0 < D.choose K)).mpr (by omega)) cost
  have many : 0 < (PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer.favorable (Fin D) m K).card := by
    by_contra! zero
    have eq := Nat.eq_zero_of_le_zero zero
    simp only [eq,Nat.mul_zero,Nat.zero_add] at count
    have impossible := Nat.mul_lt_mul_of_pos_right realGap pos
    rw [Nat.mul_assoc] at impossible
    omega
  obtain ⟨G,hit⟩ := card_pos.mp many
  exact ⟨G,(mem_filter.mp hit).1,(mem_filter.mp hit).2⟩

end ParityGuard

end PEqualNP.Outside.L_clb_827_aux.CliqueParity


namespace PEqualNP.Outside.L_clb_827_aux.CliqueParity

namespace ParityWindow
open Finset ParityBlocks ParityReservoir
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.WindowParameters
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer
open scoped Classical
abbrev Site (u : Nat) := (ParityPairs.Vertex (k u-1) ⊕ Fin ((k u)^2)) ⊕ Board (width u)

theorem siteCount (u : Nat) : Fintype.card (Site u)=4*(k u)^2 := by
  have big := kbig u
  obtain ⟨count,_,_⟩ := roomForFiller u
  simpa [Site,ParityPairs.Vertex,Board,Fintype.card_sum,Fintype.card_prod,Nat.sub_add_cancel (show 1 ≤ k u by omega),Nat.mul_comm 2 (k u)] using count

theorem projection (u : Nat) :
    ∃ guard : E (Fin ((k u)^2)), ∃ filler : E (Board (width u)), ∀ x : Nat → Bool,
      let G := join (join (ParityEdges.graph (k u-1) x) guard) filler
      G∈(edgeSet (Site u)).powersetCard ((4*(k u)^2).choose 2/2) ∧
      ¬ PEqualNP.Outside.L_clb_827_aux.CliqueWindow.ComplementTheta.low (rel G) (k u) ∧
      (clan G (k u) ↔ ParityPairs.parity x (k u)=false) := by
  classical
  let K := k u
  let n := K-1
  let R := width u
  let m := (4*K^2).choose 2/2
  have big : 256 ≤ K := kbig u
  have succ : n+1=K := Nat.sub_add_cancel (by omega)
  have activeCard : Fintype.card (ParityPairs.Vertex n)=2*K := by
    simp [ParityPairs.Vertex,Fintype.card_prod,succ,Nat.mul_comm]
  obtain ⟨guard,gh,high,free⟩ := ParityGuard.existsGuard u
  have guardLegal := (mem_powersetCard.mp gh).1
  let base := ParityEdges.graph n (fun _ => false)
  let c := base.card
  have cost : c ≤ (2*K).choose 2 := by
    have le := card_le_card (ParityEdges.graphLegal (n:=n) (fun _ => false))
    simpa [c,base,edgeSet,card_powersetCard,activeCard] using le
  have guardCost : guard.card ≤ (K^2).choose 2 := by
    simpa [edgeSet,card_powersetCard] using card_le_card guardLegal
  obtain ⟨_,cap,low⟩ := roomForFiller u
  change m ≤ 120*(R*R) at cap
  change (2*K).choose 2+(K^2).choose 2 ≤ m at low
  have fits : m-(c+guard.card) ≤ (reservoir R).card := (Nat.sub_le _ _).trans (cap.trans (ParityReservoir.cap R))
  obtain ⟨filler,sub,fs⟩ := exists_subset_card_eq fits
  refine ⟨guard,filler,?_⟩
  intro x
  let g := ParityEdges.graph n x
  let combo := join (join g guard) filler
  have fl : filler⊆edgeSet (Board R) := sub.trans sdiff_subset
  have gl := ParityEdges.graphLegal (n:=n) x
  have legal := joinLegal _ _ (joinLegal _ _ gl guardLegal) fl
  have sizeG : g.card=c :=
    (ParityEdges.wireSize n x).trans (ParityEdges.wireSize n (fun _ => false)).symm
  have sz : combo.card=m := by
    dsimp only [combo]
    rw [joinSize _ _ (joinLegal _ _ gl guardLegal),joinSize _ _ gl,fs,sizeG]
    omega
  change combo∈(edgeSet (Site u)).powersetCard m ∧ _ ∧ _
  constructor
  · have can : combo ⊆ edgeSet (Site u) := by with_reducible_and_instances exact legal
    have gen {V : Type} [Fintype V] [DecidableEq V] (F : E V) (m : Nat) (h : F⊆edgeSet V) (sz : F.card=m) : F∈(edgeSet V).powersetCard m := mem_powersetCard.mpr ⟨h,sz⟩
    with_reducible_and_instances exact gen combo m can sz
  constructor
  · let f : Fin (K^2) ↪ Site u := ⟨fun i => Sum.inl (Sum.inr i),fun _ _ e => Sum.inr.inj (Sum.inl.inj e)⟩
    apply PEqualNP.Outside.L_clb_827_aux.CliqueWindow.ThetaReserve.liftBlock f (rel combo) (rel guard) (K:ℝ) _ high
    intro a b h
    refine ⟨fun e => h.1 (f.injective e),?_⟩
    exact (leftEdge _ _ _ _).mpr ((rightEdge _ _ _ _).mpr h.2)
  · change clan combo K ↔ _
    unfold combo
    rw [joinClique,joinClique,or_iff_left (noClan R K (by omega) sub),or_iff_left free]
    have dec := ParityEdges.cliqueParity (n:=n) (by dsimp [n]; omega) x
    exact Eq.mp (congrArg (fun z => clan g z ↔ ParityPairs.parity x z=false) succ) dec

end ParityWindow

end PEqualNP.Outside.L_clb_827_aux.CliqueParity


namespace PEqualNP.Outside.L_clb_827_aux.CliqueParity

namespace ParityLiterals
open Finset ParityBlocks ParityEdges ParityWindow
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.WindowParameters
open PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer
open scoped Classical

inductive Lit (k : Nat)
  | constant (b : Bool)
  | signed (i : Fin k) (invert : Bool)
deriving DecidableEq

def Lit.eval {k} : Lit k → (Nat → Bool) → Bool
  | .constant b, _ => b
  | .signed i flip, x => x i.val ^^ flip

def byLiteral {V : Type} (k : Nat) (F : (Nat → Bool) → E V) :=
  ∀ e : Finset V, ∃ l : Lit k, ∀ x, (e∈F x ↔ l.eval x=true)

theorem active (n : Nat) : byLiteral (n+1) (graph n) := by
  classical
  intro e
  by_cases named : ∃ w : Wire n, pairSet w=e
  · obtain ⟨w,rfl⟩ := named
    have mem (x) : pairSet w∈graph n x ↔ w.2∈choices x w.1 := by
      rw [←wireMem]
      constructor
      · rintro h
        obtain ⟨v,hv,eq⟩ := mem_image.mp h
        exact embed eq ▸ hv
      · exact fun h => mem_image_of_mem _ h
    by_cases sp : cyclePair w.1
    · let j := index w.1
      have bound : j < n+1 := by
        dsimp [j,index]
        split <;> first | exact w.1.val.1.isLt | omega
      let a := w.2.1
      let b := w.2.2
      refine ⟨.signed ⟨j,bound⟩ (!(a ^^ b)),?_⟩
      intro x
      rw [mem]
      change (a,b)∈choices x w.1 ↔ (x j ^^ !(a ^^ b))=true
      have prop : ∀ a b t : Bool, (∃ z : Bool, (z,z ^^ t)=(a,b)) ↔ (t ^^ !(a ^^ b))=true := by decide
      simpa only [choices,ite_eq_left sp,mem_image,mem_univ,true_and,j] using prop a b (x j)
    · refine ⟨.constant true,fun x => ?_⟩
      rw [mem]; simp [choices,sp,Lit.eval]
  · refine ⟨.constant false,fun x => ?_⟩
    simp only [Lit.eval,Bool.false_eq_true,iff_false]
    intro hit
    obtain ⟨w,_,eq⟩ := mem_image.mp hit
    exact named ⟨w,eq⟩

theorem addFixed {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    {k : Nat} {F : (Nat → Bool) → E A} (literal : byLiteral k F) (fixed : E B) :
    byLiteral k (fun x => join (F x) fixed) := by
  classical
  intro e
  by_cases right : e∈lift (.inr : B ↪ A⊕B) fixed
  · exact ⟨.constant true,fun _ => iff_of_true (mem_union_right _ right) rfl⟩
  have eq (x) : e∈join (F x) fixed ↔ e∈lift .inl (F x) := mem_union.trans (or_iff_left right)
  by_cases left : ∃ z : Finset A, z.map (.inl : A ↪ A⊕B)=e
  · obtain ⟨z,rfl⟩ := left
    obtain ⟨l,yes⟩ := literal z
    exact ⟨l, fun x => (eq x).trans ((memLift _ _ _).trans (yes x))⟩
  · refine ⟨.constant false,fun x => ?_⟩
    rw [eq]; simp only [Lit.eval,Bool.false_eq_true,iff_false]
    intro hit
    obtain ⟨z,_,e⟩ := mem_map.mp hit
    exact left ⟨z,e⟩

theorem halfLayer (u : Nat) :
    ∃ F : (Nat → Bool) → E (Site u), byLiteral (k u) F ∧ ∀ x,
      F x∈(edgeSet (Site u)).powersetCard ((4*(k u)^2).choose 2/2) ∧
      ¬ PEqualNP.Outside.L_clb_827_aux.CliqueWindow.ComplementTheta.low (rel (F x)) (k u) ∧
      (clan (F x) (k u) ↔ ParityPairs.parity x (k u)=false) := by
  obtain ⟨G,H,correct⟩ := projection u
  have big := kbig u
  have signed := addFixed (addFixed (active (k u-1)) G) H
  let F := fun x => join (join (graph (k u-1) x) G) H
  exact ⟨F,Eq.mp (congrArg (fun z => byLiteral z F) (Nat.sub_add_cancel (show 1 ≤ k u by omega))) signed,correct⟩

end ParityLiterals

end PEqualNP.Outside.L_clb_827_aux.CliqueParity
namespace PEqualNP.Outside.L_clb_827_aux.Link
open Finset CliqueWindow.UniformCliqueLayer CliqueWindow.WindowParameters
open CliqueParity.ParityBlocks CliqueParity.ParityWindow CliqueParity.ParityLiterals
open PEqualNP.CircuitLowerBounds MvPolynomial

theorem liftMem {A B : Type} (e : A ≃ B) (G : E A) (t : Finset B) :
    t ∈ lift e.toEmbedding G ↔ t.map e.symm.toEmbedding ∈ G := by
  have heq : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by simp [Finset.map_map]
  calc
    t ∈ lift e.toEmbedding G ↔ (t.map e.symm.toEmbedding).map e.toEmbedding ∈ lift e.toEmbedding G := by rw [heq]
    _ ↔ _ := memLift e.toEmbedding G (t.map e.symm.toEmbedding)

theorem pairForward {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (g : E A) (h : E B) (k : Nat)
    (edge : ∀ a b, ({a,b} : Finset A) ∈ g → ({e a,e b} : Finset B) ∈ h)
    (has : clan g k) : clan h k := by
  obtain ⟨s,sz,core⟩ := (pairClique g k).mp has
  apply (pairClique h k).mpr
  refine ⟨s.map e.toEmbedding,by simpa using sz,?_⟩
  intro a ha b hb ne
  obtain ⟨a0,ha0,ea⟩ := Finset.mem_map.mp ha
  obtain ⟨b0,hb0,eb⟩ := Finset.mem_map.mp hb
  subst a; subst b
  exact edge a0 b0 (core a0 ha0 b0 hb0 (fun q => ne (congrArg e q)))

theorem runParity (x : Nat → Bool) : ∀ n,
    CliqueParity.ParityPairs.parity x n = decide (((List.range n).map x).count true % 2 = 1) := by
  intro n
  induction n with
  | zero => simp [CliqueParity.ParityPairs.parity]
  | succ n ih =>
    rw [CliqueParity.ParityPairs.parity,ih,List.range_succ,List.map_append,List.count_append]
    have h : ((List.range n).map x).count true % 2 = 0 ∨ ((List.range n).map x).count true % 2 = 1 := by omega
    rcases h with h|h <;> cases hx : x n <;> simp [hx,h,Nat.add_mod]

def extend {n : Nat} (x : Fin n → Bool) (i : Nat) := (List.ofFn x).getD i false

theorem extAt {n : Nat} (x : Fin n → Bool) (i : Fin n) : extend x i.val = x i := by
  simp [extend,List.getD_eq_getElem?_getD,List.getElem?_ofFn]

theorem countParity {n : Nat} (x : Fin n → Bool) :
    CliqueParity.ParityPairs.parity (extend x) n = decide ((List.ofFn x).count true % 2 = 1) := by
  rw [runParity]
  have eq : (List.range n).map (extend x) = List.ofFn x := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hin : i < n := by simpa using hj
      simpa using (extAt x (⟨i,hin⟩ : Fin n))
  rw [eq]

theorem literalSeed {p n : ℕ} [Fact p.Prime] (z : Lit n) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree  ≤  1 ∧ ∀ x : Fin n → Bool,
      eval (Floor.Approx.pt p x) Q = Floor.Approx.bit p (z.eval (extend x)) := by
  cases z with
  | constant b =>
    exact ⟨MvPolynomial.C (Floor.Approx.bit p b),by simp,fun x => by simp [Lit.eval]⟩
  | signed i flip =>
    cases flip
    · exact ⟨MvPolynomial.X i,by simp,fun x => by simp [Lit.eval,Floor.Approx.pt,Floor.Approx.bit,extAt]⟩
    · refine ⟨1-MvPolynomial.X i,(totalDegree_sub _ _).trans (by simp),?_⟩
      intro x
      cases h : x i <;> simp [Lit.eval,Floor.Approx.pt,Floor.Approx.bit,extAt,h]

theorem transport {A V : Type} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
    (n : ℕ) (e : A ≃ V) (F : (Nat → Bool) → E A) (lits : byLiteral n F)
    (good : ∀ x, F x ∈ (edgeSet A).powersetCard ((4*n^2).choose 2/2) ∧
      ¬ CliqueWindow.ComplementTheta.low (rel (F x)) n ∧ (clan (F x) n ↔ CliqueParity.ParityPairs.parity x n=false)) :
    ∃ G : (Fin n → Bool) → E V,
      (∀ x, G x ∈ (edgeSet V).powersetCard ((4*n^2).choose 2 / 2) ∧
        ¬ CliqueWindow.ComplementTheta.low (rel (G x)) n ∧
        (clan (G x) n ↔ decide ((List.ofFn x).count true % 2 = 1) = false)) ∧
      ∀ t : Finset V, ∃ z : Lit n, ∀ x, (t ∈ G x ↔ z.eval (extend x) = true) := by
  classical
  let G := fun x : Fin n → Bool => lift e.toEmbedding (F (extend x))
  refine ⟨G,?_,?_⟩
  · intro x
    obtain ⟨mem,theta,cl⟩ := good (extend x)
    obtain ⟨leg,sz⟩ := Finset.mem_powersetCard.mp mem
    have pairs (a b : A) : ({e a,e b} : Finset V) ∈ G x ↔ ({a,b} : Finset (A)) ∈ F (extend x) := by
      simpa [G] using memLift e.toEmbedding (F (extend x)) ({a,b} : Finset (A))
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_,?_⟩
    · intro s hs
      obtain ⟨r,hr,eq⟩ := Finset.mem_map.mp hs
      have hsz := (Finset.mem_powersetCard.mp (leg hr)).2
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _,?_⟩
      subst s
      simpa using hsz
    · simpa [G,lift] using sz
    · apply CliqueWindow.ThetaReserve.liftBlock e.toEmbedding (rel (G x)) (rel (F (extend x))) _ _ theta
      intro a b h
      exact ⟨fun eq => h.1 (e.injective eq),(pairs a b).mpr h.2⟩
    · rw [← countParity,← cl]
      constructor
      · apply pairForward e.symm
        intro a b h
        exact (pairs _ _).mp (by simpa using h)
      · exact pairForward e _ _ _ (fun a b => (pairs a b).mpr)
  · intro t
    obtain ⟨z,hz⟩ := lits (t.map e.symm.toEmbedding)
    exact ⟨z,fun x => (liftMem e _ _).trans (hz (extend x))⟩

theorem sliceInputs (u : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (sizes : Fintype.card V = 4 * (k u)^2) :
    ∃ G : (Fin (k u) → Bool) → E V,
      (∀ x, G x ∈ (edgeSet V).powersetCard ((4*(k u)^2).choose 2 / 2) ∧
        ¬ CliqueWindow.ComplementTheta.low (rel (G x)) (k u) ∧
        (clan (G x) (k u) ↔ decide ((List.ofFn x).count true % 2 = 1) = false)) ∧
      ∀ t : Finset V, ∃ z : Lit (k u), ∀ x, (t ∈ G x ↔ z.eval (extend x) = true) := by
  classical
  let e : Site u ≃ V := Fintype.equivOfCardEq ((siteCount u).trans sizes.symm)
  obtain ⟨F,lits,good⟩ := halfLayer u
  exact transport (k u) e F lits good

end PEqualNP.Outside.L_clb_827_aux.Link

open PEqualNP.Outside.L_clb_827_aux PEqualNP.Outside.L_clb_827_aux.Link PEqualNP.Outside.L_clb_827_aux.CliqueWindow.UniformCliqueLayer PEqualNP.Outside.L_clb_827_aux.CliqueWindow.WindowParameters PEqualNP.CircuitLowerBounds MvPolynomial

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_clb_827 :
∀ (p l d u : ℕ) (V : Type) [Fintype V] [DecidableEq V] (C : PEqualNP.CircuitLowerBounds.Circuit),
  p.Prime → p ≠ 2 → 1 ≤ l → 16 * (1 + ((p - 1) * l) ^ (d + 1)) ^ 2 ≤ 2 ^ (u + 8) + 1 →
  Fintype.card V = (4 * (2 ^ (u + 8)) ^ 2) →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.mod p) →
  C.depth ((4 * (2 ^ (u + 8)) ^ 2).choose 2) ≤ d →
  (∀ g ∈ ((Finset.univ : Finset V).powersetCard 2).powersetCard ((4 * (2 ^ (u + 8)) ^ 2).choose 2 / 2),
    ¬ (∃ t : ℝ, t < ((2 ^ (u + 8) : ℕ) : ℝ) ∧ ∃ m : ℕ, ∃ c : Fin m, ∃ y : V → Fin m → ℝ,
        (∀ i, y i c = 1) ∧
        (∀ i j, i ≠ j → ({i, j} : Finset V) ∈ g → (Finset.univ.sum fun z => y i z * y j z) = 0) ∧
        (∀ i, (Finset.univ.sum fun z => y i z * y i z) ≤ t)) →
    (C.eval (((Finset.univ : Finset V).powersetCard 2).toList.map fun e => decide (e ∈ g)) = true ↔
      ∃ S ∈ (Finset.univ : Finset V).powersetCard (2 ^ (u + 8)), S.powersetCard 2 ⊆ g)) →
  2 ^ l ≤ 4 * ((4 * (2 ^ (u + 8)) ^ 2).choose 2 + C.size) := by
  intro p l d u V _ _ C hp hp2 hl bounds sz ops dep correct
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let n := k u
  let N := (4*n^2).choose 2
  obtain ⟨G,good,literals⟩ := sliceInputs u V sz
  let U := (edgeSet V).toList
  let W := fun x : Fin n → Bool => U.map (fun t => decide (t ∈ G x))
  have hU : U.length = N := by simp [U,N,edgeSet,sz,n,k]
  have length (x : Fin n → Bool) : (W x).length = N := by simp [W,hU]
  have seed (i : Nat) : ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree  ≤  1 ∧
      ∀ x, eval (Floor.Approx.pt p x) Q = Floor.Approx.bit p ((W x).getD i false) := by
    by_cases hi : i < U.length
    · let t := U[i]
      obtain ⟨z,hz⟩ := literals t
      obtain ⟨Q,degree,values⟩ := literalSeed (p:=p) z
      refine ⟨Q,degree,?_⟩
      intro x
      have read : (W x).getD i false = decide (t∈G x) := by
        rw [List.getD_eq_getElem _ _ (by simpa [W] using hi)]
        exact List.getElem_map ..
      rw [read,values]
      by_cases h : t∈G x
      · rw [(hz x).mp h,decide_eq_true h]
      · have h0 : z.eval (extend x) = false := by
          cases he : z.eval (extend x)
          · rfl
          · exact False.elim (h ((hz x).mpr he))
        rw [h0,decide_eq_false h]
    · refine ⟨0,by simp,?_⟩
      intro x
      have bound : (W x).length  ≤  i := by simpa [W] using Nat.le_of_not_gt hi
      rw [List.getD_eq_default (W x) false bound]
      simp [Floor.Approx.bit]
  have parity (x : Fin n → Bool) :
      C.eval (W x) = (decide ((List.ofFn x).count true % 2 = 1) != true) := by
    obtain ⟨mem,high,graph⟩ := good x
    have hc := correct (G x) mem
    have hold : C.eval (W x) = true ↔ clan (G x) n := by
      apply hc
      rintro ⟨t,ht,m,c,y,coord,orth,cap⟩
      exact high ⟨t,ht,m,c,y,coord,fun i j hij hr => orth i j hij hr.2,cap⟩
    have eq := hold.trans graph
    have opposite : ∀ a b : Bool, (a = true ↔ b = false) → a = (b != true) := by decide
    exact opposite _ _ eq
  have basis : ∀ g ∈ C.gates,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod p} : Set GateOp) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops g hg
  have hfloor := Floor.wordFloor p l (d+1) n C true hp hp2 hl bounds basis N W length seed
      (show C.depth N  ≤  d+1 from dep.trans (by omega)) parity
  exact hfloor.trans (Nat.mul_le_mul_left 4 (Nat.le_add_left _ _))
