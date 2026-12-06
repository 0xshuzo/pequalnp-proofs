import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_clb_731


def xOf (n : ℕ) (adj : ℕ → ℕ → Bool) : List Bool :=
  (List.range (n * n)).map (fun i => adj (i / n) (i % n))

def W (l : List ℕ) (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ :=
  l.countP (fun i => decide (i < n * n) && adj (i / n) (i % n))

def circ (n : ℕ) (l : List ℕ) : Circuit :=
  { gates := [{ op := GateOp.maj, inputs := l }], output := n * n }

theorem eval_eq (n : ℕ) (l : List ℕ) (x : List Bool) (hx : x.length = n * n) :
    (circ n l).eval x =
      decide (l.length ≤ 2 * (l.map fun i => x.getD i false).count true) := by
  simp [circ, Circuit.eval, Circuit.wires, GateOp.eval, List.getD_eq_getElem?_getD, hx]

theorem getD_xOf (n : ℕ) (adj : ℕ → ℕ → Bool) (i : ℕ) :
    (xOf n adj).getD i false = (decide (i < n * n) && adj (i / n) (i % n)) := by
  by_cases h : i < n * n
  · simp [xOf, List.getD_eq_getElem?_getD, h]
  · simp [xOf, List.getD_eq_getElem?_getD, h]

theorem count_xOf (n : ℕ) (l : List ℕ) (adj : ℕ → ℕ → Bool) :
    (l.map fun i => (xOf n adj).getD i false).count true = W l n adj := by
  induction l with
  | nil => simp [W]
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, W, List.countP_cons] at ih ⊢
    rw [ih, getD_xOf]
    cases (decide (a < n * n) && adj (a / n) (a % n)) <;> simp

theorem xOf_edge (n : ℕ) (adj : ℕ → ℕ → Bool) (u v : Fin n) :
    (xOf n adj).getD (u.val * n + v.val) false = adj u.val v.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact u.elim0)
  have h1 : u.val * n + v.val < n * n := by
    have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    have hv := v.isLt
    nlinarith
  have h2 : (u.val * n + v.val) / n = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have h3 : (u.val * n + v.val) % n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  rw [getD_xOf, h2, h3]
  simp [h1]

theorem key (n k : ℕ) (l : List ℕ)
    (h : (circ n l).Decides
        ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
          x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n))
    (adj : ℕ → ℕ → Bool) :
    l.length ≤ 2 * W l n adj ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true := by
  have hx : (xOf n adj).length = n * n := by simp [xOf]
  have := h (xOf n adj) hx
  rw [eval_eq n l _ hx, count_xOf] at this
  change _ ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
    (xOf n adj).getD (u.val * n + v.val) false = true) at this
  simp only [decide_eq_true_eq, xOf_edge] at this
  exact this

theorem tn (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem countP_add4 (l : List ℕ) (f1 f2 g1 g2 : ℕ → Bool)
    (h : ∀ i, (f1 i).toNat + (f2 i).toNat = (g1 i).toNat + (g2 i).toNat) :
    l.countP f1 + l.countP f2 = l.countP g1 + l.countP g2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a
    simp only [List.countP_cons]
    cases h1 : f1 a <;> cases h2 : f2 a <;> cases h3 : g1 a <;> cases h4 : g2 a <;>
      simp [h1, h2, h3, h4] at this ⊢ <;> omega

theorem countP_le3 (l : List ℕ) (f1 f2 f3 : ℕ → Bool)
    (h : ∀ i, (f1 i).toNat + (f2 i).toNat + (f3 i).toNat ≤ 1) :
    l.countP f1 + l.countP f2 + l.countP f3 ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a
    simp only [List.countP_cons, List.length_cons]
    cases h1 : f1 a <;> cases h2 : f2 a <;> cases h3 : f3 a <;>
      simp [h1, h2, h3] at this ⊢ <;> omega

def K1 (k p q : ℕ) : Bool := decide (p < q ∧ q < k)
def K2 (k p q : ℕ) : Bool := decide (p < q ∧ (q < k - 1 ∨ (q = k ∧ p < k - 1)))
def Y1 (k p q : ℕ) : Bool :=
  decide (p < q ∧ (q < k - 1 ∨ (q = k - 1 ∧ p ≠ 0) ∨ (q = k ∧ p = 0)))
def Y2 (k p q : ℕ) : Bool :=
  decide (p < q ∧ (q < k - 1 ∨ (q = k - 1 ∧ p = 0) ∨ (q = k ∧ p ≠ 0 ∧ p < k - 1)))
def E (a b p q : ℕ) : Bool := decide (p = a ∧ q = b)

theorem pt (k : ℕ) (hk : 3 ≤ k) (p q : ℕ) :
    (K1 k p q).toNat + (K2 k p q).toNat = (Y1 k p q).toNat + (Y2 k p q).toNat := by
  simp only [K1, K2, Y1, Y2, tn]
  split_ifs <;> omega

theorem W_eq (l : List ℕ) (n k : ℕ) (hk : 3 ≤ k) :
    W l n (K1 k) + W l n (K2 k) = W l n (Y1 k) + W l n (Y2 k) := by
  apply countP_add4
  intro i
  by_cases hi : i < n * n
  · simpa [hi] using pt k hk (i / n) (i % n)
  · simp [hi]

theorem W_le (l : List ℕ) (n : ℕ) :
    W l n (E 0 1) + W l n (E 0 2) + W l n (E 1 2) ≤ l.length := by
  apply countP_le3
  intro i
  by_cases hi : i < n * n
  · simp only [hi, decide_true, Bool.true_and, E, tn]
    split_ifs <;> omega
  · simp [hi]

theorem W_empty (l : List ℕ) (n : ℕ) : W l n (fun _ _ => false) = 0 := by
  simp [W]

theorem clique_of (n k : ℕ) (adj : ℕ → ℕ → Bool) (g : ℕ → ℕ)
    (hlt : ∀ i, i < k → g i < n)
    (hinj : ∀ i, i < k → ∀ j, j < k → g i = g j → i = j)
    (hadj : ∀ i, i < k → ∀ j, j < k → g i < g j → adj (g i) (g j) = true) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true := by
  refine ⟨Finset.univ.image (fun i : Fin k => (⟨g i.val, hlt i.val i.isLt⟩ : Fin n)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (hinj _ i.isLt _ j.isLt (Fin.mk.inj hij))
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact hadj _ i.isLt _ j.isLt huv

theorem toNatSet (n k : ℕ) (adj : ℕ → ℕ → Bool)
    (h : ∃ S : Finset (Fin n), S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → adj u.val v.val = true) :
    ∃ T : Finset ℕ, T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, a < b → adj a b = true := by
  obtain ⟨S, hc, hS⟩ := h
  refine ⟨S.image Fin.val, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.val_injective, hc]
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hS u hu v hv hab

theorem noY1 (k : ℕ) (hk : 3 ≤ k) (T : Finset ℕ) (hc : T.card = k)
    (h : ∀ a ∈ T, ∀ b ∈ T, a < b → Y1 k a b = true) : False := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hm := T.max'_mem hne
  have hmax : ∀ a ∈ T, a ≤ T.max' hne := fun a ha => T.le_max' a ha
  generalize T.max' hne = m at hm hmax
  have hkey : ∀ a ∈ T, a = m ∨
      (a < m ∧ (m < k - 1 ∨ (m = k - 1 ∧ a ≠ 0) ∨ (m = k ∧ a = 0))) := by
    intro a ha
    by_cases e : a = m
    · exact Or.inl e
    · have hlt : a < m := lt_of_le_of_ne (hmax a ha) e
      have := h a ha m hm hlt
      simp only [Y1, decide_eq_true_eq] at this
      exact Or.inr ⟨hlt, this.2⟩
  by_cases h1 : m < k - 1
  · have hsub : T ⊆ Finset.range (k - 1) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  by_cases h2 : m = k - 1
  · have hsub : T ⊆ Finset.Ico 1 k := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_Ico]
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at this
    omega
  by_cases h3 : m = k
  · have hsub : T ⊆ {0, k} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · have hsub : T ⊆ {m} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega

theorem noY2 (k : ℕ) (hk : 3 ≤ k) (T : Finset ℕ) (hc : T.card = k)
    (h : ∀ a ∈ T, ∀ b ∈ T, a < b → Y2 k a b = true) : False := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hm := T.max'_mem hne
  have hmax : ∀ a ∈ T, a ≤ T.max' hne := fun a ha => T.le_max' a ha
  generalize T.max' hne = m at hm hmax
  have hkey : ∀ a ∈ T, a = m ∨
      (a < m ∧ (m < k - 1 ∨ (m = k - 1 ∧ a = 0) ∨ (m = k ∧ a ≠ 0 ∧ a < k - 1))) := by
    intro a ha
    by_cases e : a = m
    · exact Or.inl e
    · have hlt : a < m := lt_of_le_of_ne (hmax a ha) e
      have := h a ha m hm hlt
      simp only [Y2, decide_eq_true_eq] at this
      exact Or.inr ⟨hlt, this.2⟩
  by_cases h1 : m < k - 1
  · have hsub : T ⊆ Finset.range (k - 1) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  by_cases h2 : m = k - 1
  · have hsub : T ⊆ {0, k - 1} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  by_cases h3 : m = k
  · have hsub : T ⊆ insert k (Finset.Ico 1 (k - 1)) := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp only [Nat.card_Ico] at this
    omega
  · have hsub : T ⊆ {m} := by
      intro a ha
      have := hkey a ha
      simp only [Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega

theorem forward (n k : ℕ) (l : List ℕ)
    (h : (circ n l).Decides
        ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
          x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n)) :
    k ≤ 1 ∨ n ≤ k := by
  by_contra hc
  have hk : 2 ≤ k := by omega
  have hn : k < n := by omega
  have hkey := key n k l h
  by_cases h3 : 3 ≤ k
  · have a1 : l.length ≤ 2 * W l n (K1 k) := by
      rw [hkey]
      apply clique_of n k (K1 k) (fun i => i)
      · intro i hi; omega
      · intro i _ j _ hij; exact hij
      · intro i hi j hj hij
        simp only [K1, decide_eq_true_eq]
        omega
    have a2 : l.length ≤ 2 * W l n (K2 k) := by
      rw [hkey]
      apply clique_of n k (K2 k) (fun i => if i < k - 1 then i else k)
      · intro i hi
        show (if i < k - 1 then i else k) < n
        split_ifs <;> omega
      · intro i hi j hj hij
        have hij' : (if i < k - 1 then i else k) = (if j < k - 1 then j else k) := hij
        split_ifs at hij' <;> omega
      · intro i hi j hj hij
        simp only [K2, decide_eq_true_eq] at hij ⊢
        split_ifs at hij ⊢ <;> omega
    have b1 : ¬ l.length ≤ 2 * W l n (Y1 k) := by
      rw [hkey]
      intro hS
      obtain ⟨T, hc, hT⟩ := toNatSet n k (Y1 k) hS
      exact noY1 k h3 T hc hT
    have b2 : ¬ l.length ≤ 2 * W l n (Y2 k) := by
      rw [hkey]
      intro hS
      obtain ⟨T, hc, hT⟩ := toNatSet n k (Y2 k) hS
      exact noY2 k h3 T hc hT
    have := W_eq l n k h3
    omega
  · have hk2 : k = 2 := by omega
    subst hk2
    have edge : ∀ a b : ℕ, a < b → b < n → l.length ≤ 2 * W l n (E a b) := by
      intro a b hab hb
      rw [hkey]
      apply clique_of n 2 (E a b) (fun i => if i = 0 then a else b)
      · intro i hi
        show (if i = 0 then a else b) < n
        split_ifs <;> omega
      · intro i hi j hj hij
        have hij' : (if i = 0 then a else b) = (if j = 0 then a else b) := hij
        split_ifs at hij' <;> omega
      · intro i hi j hj hij
        simp only [E, decide_eq_true_eq] at hij ⊢
        split_ifs at hij ⊢ <;> omega
    have e1 := edge 0 1 (by omega) (by omega)
    have e2 := edge 0 2 (by omega) (by omega)
    have e3 := edge 1 2 (by omega) (by omega)
    have b0 : ¬ l.length ≤ 2 * W l n (fun _ _ => false) := by
      rw [hkey]
      intro hS
      obtain ⟨T, hc, hT⟩ := toNatSet n 2 (fun _ _ => false) hS
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · exact Bool.false_ne_true (hT a ha b hb hlt)
      · exact Bool.false_ne_true (hT b hb a ha hlt)
    rw [W_empty] at b0
    have := W_le l n
    omega

theorem backward (n k : ℕ) (h : k ≤ 1 ∨ n ≤ k) :
    ∃ l : List ℕ, (circ n l).Decides
        ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
          x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) := by
  by_cases hnk : n < k
  · refine ⟨[n * n], ?_⟩
    intro x hx
    rw [eval_eq n _ x hx]
    change _ ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true)
    have hf : x[n * n]? = none := by simp [hx]
    constructor
    · intro hh
      simp [hf] at hh
    · rintro ⟨S, hc, -⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega
  by_cases hk1 : k ≤ 1
  · refine ⟨[], ?_⟩
    intro x hx
    rw [eval_eq n _ x hx]
    change _ ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true)
    constructor
    · intro _
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
      refine ⟨S, hS, ?_⟩
      intro u hu v hv huv
      have := Finset.card_le_one.mp (by omega : S.card ≤ 1) u hu v hv
      exact absurd this (ne_of_lt huv)
    · intro _
      simp
  · have hnk' : n = k := by omega
    subst hnk'
    let Lu : List ℕ :=
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).toList.map
        (fun p => p.1.val * n + p.2.val)
    refine ⟨Lu ++ List.replicate Lu.length (n * n), ?_⟩
    intro x hx
    rw [eval_eq n _ x hx]
    change _ ↔ (∃ S : Finset (Fin n), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true)
    have hf : x[n * n]? = none := by simp [hx]
    have hcount : ((Lu ++ List.replicate Lu.length (n * n)).map
        (fun i => x.getD i false)).count true = (Lu.map (fun i => x.getD i false)).count true := by
      simp [hf, List.count_replicate]
    have hlen : (Lu ++ List.replicate Lu.length (n * n)).length = 2 * Lu.length := by
      simp; omega
    rw [hcount, hlen, decide_eq_true_eq]
    have hle : (Lu.map (fun i => x.getD i false)).count true ≤ Lu.length := by
      have := List.count_le_length (a := true) (l := Lu.map (fun i => x.getD i false))
      simpa using this
    have hall : (Lu.map (fun i => x.getD i false)).count true = Lu.length ↔
        ∀ u v : Fin n, u < v → x.getD (u.val * n + v.val) false = true := by
      have h0 : (Lu.map (fun i => x.getD i false)).count true = Lu.length ↔
          (Lu.map (fun i => x.getD i false)).count true =
            (Lu.map (fun i => x.getD i false)).length := by simp
      rw [h0, List.count_eq_length]
      constructor
      · intro hh u v huv
        have hmem : u.val * n + v.val ∈ Lu := by
          apply List.mem_map.mpr
          exact ⟨(u, v), by simp [huv], rfl⟩
        exact (hh _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)).symm
      · intro hh b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        have hp' : p.1 < p.2 := by simpa using hp
        exact (hh p.1 p.2 hp').symm
    constructor
    · intro hh
      have hall' := hall.mp (by omega)
      exact ⟨Finset.univ, by simp, fun u _ v _ huv => hall' u v huv⟩
    · rintro ⟨S, hc, hS⟩
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hc])
      subst hSu
      have := hall.mpr (fun u v huv => hS u (Finset.mem_univ _) v (Finset.mem_univ _) huv)
      omega

end PEqualNP.Outside.L_clb_731

theorem PEqualNP.Outside.L_clb_731 : (
  ∀ n k : ℕ,
    (∃ l : List ℕ,
      ({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.maj, inputs := l }], output := n * n } : PEqualNP.CircuitLowerBounds.Circuit).Decides
        ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
          x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n)) ↔
      (k ≤ 1 ∨ n ≤ k)
  ) := by
  intro n k
  constructor
  · rintro ⟨l, hl⟩
    exact PEqualNP.Outside.L_clb_731.forward n k l hl
  · intro h
    exact PEqualNP.Outside.L_clb_731.backward n k h
