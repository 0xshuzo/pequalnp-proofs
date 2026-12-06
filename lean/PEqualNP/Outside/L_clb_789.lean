import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_789_aux

open PEqualNP.CircuitLowerBounds

/-! ## Wire values -/

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stp w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [stp]; omega

lemma foldl_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stp w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [stp]; omega)]
    simp only [stp]
    exact List.getD_append _ _ _ _ hi

lemma foldl_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stp x).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i =>
        if i < x.length + j then (gs.foldl stp x).getD i false else false) := by
  have hwl : ((gs.take j).foldl stp x).length = x.length + j := by
    rw [foldl_len]; simp; omega
  have key : gs.foldl stp x =
      (gs.drop (j+1)).foldl stp (stp ((gs.take j).foldl stp x) gs[j]) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.foldl_append, List.drop_eq_getElem_cons hj, List.foldl_cons]
  rw [key, foldl_keep (gs.drop (j+1)) (stp ((gs.take j).foldl stp x) gs[j]) (x.length + j)
    (by simp only [stp, List.length_append, List.length_singleton, hwl]; omega)]
  have h1 : (stp ((gs.take j).foldl stp x) gs[j]).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => ((gs.take j).foldl stp x).getD i false) := by
    rw [← hwl]; simp [stp, List.getD_eq_getElem?_getD]
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with h
  · rw [foldl_keep (gs.drop (j+1)) (stp ((gs.take j).foldl stp x) gs[j]) i
      (by simp only [stp, List.length_append, List.length_singleton, hwl]; omega)]
    simp only [stp]
    exact (List.getD_append _ _ _ _ (by omega)).symm
  · exact List.getD_eq_default _ _ (by omega)

def val (C : Circuit) (y : List Bool) (i : ℕ) : Bool := (C.wires y).getD i false

lemma val_input (C : Circuit) (y : List Bool) (i : ℕ) (hi : i < y.length) :
    val C y i = y.getD i false :=
  foldl_keep _ _ _ hi

lemma val_gate (C : Circuit) (y : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    val C y (y.length + j) = C.gates[j].op.eval (C.gates[j].inputs.map fun i =>
      if i < y.length + j then val C y i else false) :=
  foldl_gate _ _ _ hj

/-! ## Descent to a gate reading the critical literal -/

theorem descent (C : Circuit) (G H : List Bool) (L : ℕ) (hGl : G.length = L)
    (hHl : H.length = L) (q : ℕ)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (lit : ∀ i < L, G.getD i false = true → H.getD i false = false → i = q) :
    ∀ j (hj : j < C.gates.length), val C G (L + j) = true → val C H (L + j) = false →
      ∃ j' < C.gates.length, ∃ g, C.gates[j']? = some g ∧ q ∈ g.inputs ∧
        ((g.op = .or ∧ val C H (L + j') = false) ∨
          (g.op = .and ∧ val C G (L + j') = true)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hG hH
  have eG := val_gate C G j hj
  have eH := val_gate C H j hj
  rw [hGl] at eG
  rw [hHl] at eH
  have child : ∀ i ∈ C.gates[j].inputs, (if i < L + j then val C G i else false) = true →
      (if i < L + j then val C H i else false) = false →
      (i = q) ∨ ∃ j' < C.gates.length, ∃ g, C.gates[j']? = some g ∧ q ∈ g.inputs ∧
        ((g.op = .or ∧ val C H (L + j') = false) ∨
          (g.op = .and ∧ val C G (L + j') = true)) := by
    intro i _ h1 h2
    by_cases hlt : i < L + j
    · rw [if_pos hlt] at h1 h2
      by_cases hL : i < L
      · left
        apply lit i hL
        · rw [← val_input C G i (by omega)]; exact h1
        · rw [← val_input C H i (by omega)]; exact h2
      · right
        obtain ⟨j0, rfl⟩ : ∃ j0, i = L + j0 := ⟨i - L, by omega⟩
        exact ih j0 (by omega) (by omega) h1 h2
    · rw [if_neg hlt] at h1; exact absurd h1 (by simp)
  have hG0 := hG
  have hH0 := hH
  rcases ops _ (List.getElem_mem hj) with ha | ho
  · rw [eG, ha] at hG
    rw [eH, ha] at hH
    simp only [GateOp.eval] at hG hH
    obtain ⟨i, hi, hfi⟩ : ∃ i ∈ C.gates[j].inputs,
        (if i < L + j then val C H i else false) = false := by
      by_contra hc
      push_neg at hc
      have : (C.gates[j].inputs.map fun i => if i < L + j then val C H i else false).all id
          = true :=
        List.all_eq_true.mpr (by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          simpa using hc i hi)
      rw [this] at hH; exact absurd hH (by simp)
    have hgi := List.all_eq_true.mp hG _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    rcases child i hi hgi hfi with rfl | h
    · exact ⟨j, hj, C.gates[j], by simp [hj], hi, Or.inr ⟨ha, hG0⟩⟩
    · exact h
  · rw [eG, ho] at hG
    rw [eH, ho] at hH
    simp only [GateOp.eval] at hG hH
    obtain ⟨x, hx, hxt⟩ := List.any_eq_true.mp hG
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hfi : (if i < L + j then val C H i else false) = false := by
      by_contra hc
      have : (C.gates[j].inputs.map fun i => if i < L + j then val C H i else false).any id
          = true :=
        List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, by simpa using hc⟩
      rw [this] at hH; exact absurd hH (by simp)
    rcases child i hi hxt hfi with rfl | h
    · exact ⟨j, hj, C.gates[j], by simp [hj], hi, Or.inl ⟨ho, hH0⟩⟩
    · exact h

/-! ## Edges, colourings and test graphs -/

def idx {n : ℕ} (a b : Fin n) : ℕ := b.val.choose 2 + a.val

lemma row_lt {a b c : ℕ} (h : a < b) (h' : b < c) :
    b.choose 2 + a < c.choose 2 := by
  calc
    _ < b.choose 2 + b := by omega
    _ = (b+1).choose 2 := by simp [Nat.choose_succ_succ, Nat.add_comm]
    _ ≤ _ := Nat.choose_le_choose 2 h'

lemma idx_inj {n} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : idx a b = idx c d) : a = c ∧ b = d := by
  unfold idx at h
  have hbd : b.val = d.val := by
    rcases lt_trichotomy b.val d.val with hl | he | hg
    · have := row_lt hab hl; omega
    · exact he
    · have := row_lt hcd hg; omega
  exact ⟨Fin.ext (by rw [hbd] at h; omega), Fin.ext hbd⟩

lemma idx_lt {n} {a b : Fin n} (h : a < b) : idx a b < n.choose 2 := row_lt h b.isLt

def hb {n : ℕ} (χ : Fin n → Fin 3) (p : ℕ) : Bool :=
  decide (∃ a b : Fin n, a < b ∧ idx a b = p ∧ χ a ≠ χ b)

def gb {n : ℕ} (χ : Fin n → Fin 3) (q p : ℕ) : Bool := hb χ p || decide (p = q)

def bitsOf (N : ℕ) (E : ℕ → Bool) : List Bool := List.ofFn (fun p : Fin N => E p.val)

def inp (N : ℕ) (E : ℕ → Bool) : List Bool := bitsOf N E ++ (bitsOf N E).map (fun b => !b)

lemma bits_len (N : ℕ) (E : ℕ → Bool) : (bitsOf N E).length = N := by simp [bitsOf]

lemma bits_get (N : ℕ) (E : ℕ → Bool) {p : ℕ} (hp : p < N) :
    (bitsOf N E).getD p false = E p := by
  simp [bitsOf, List.getD_eq_getElem?_getD, hp]

lemma inp_len (N : ℕ) (E : ℕ → Bool) : (inp N E).length = 2 * N := by
  simp [inp, bits_len]; omega

lemma inp_lo (N : ℕ) (E : ℕ → Bool) {i : ℕ} (hi : i < N) : (inp N E).getD i false = E i := by
  rw [inp, List.getD_append _ _ _ _ (by rw [bits_len]; exact hi), bits_get _ _ hi]

lemma inp_hi (N : ℕ) (E : ℕ → Bool) {i : ℕ} (hi : N ≤ i) (hi' : i < 2 * N) :
    (inp N E).getD i false = !E (i - N) := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [bits_len]; exact hi), bits_len]
  simp [List.getD_eq_getElem?_getD, bitsOf, show i - N < N by omega]

lemma hb_mono {n : ℕ} (χ : Fin n → Fin 3) {a b : Fin n} (hab : a < b) (h : χ a = χ b) :
    hb χ (idx a b) = false := by
  simp only [hb, decide_eq_false_iff_not]
  rintro ⟨c, d, hcd, he, hne⟩
  obtain ⟨rfl, rfl⟩ := idx_inj hcd hab he
  exact hne h

lemma hb_true {n : ℕ} (χ : Fin n → Fin 3) {a b : Fin n} (hab : a < b) (h : hb χ (idx a b) = false) :
    χ a = χ b := by
  by_contra hne
  simp only [hb, decide_eq_false_iff_not] at h
  exact h ⟨a, b, hab, rfl, hne⟩

lemma lit_crit {n : ℕ} (χ : Fin n → Fin 3) (q : ℕ) :
    ∀ i < 2 * n.choose 2, (inp (n.choose 2) (gb χ q)).getD i false = true →
      (inp (n.choose 2) (hb χ)).getD i false = false → i = q := by
  intro i hi h1 h2
  by_cases hlo : i < n.choose 2
  · rw [inp_lo _ _ hlo] at h1 h2
    simp only [gb, h2, Bool.false_or, decide_eq_true_eq] at h1
    exact h1
  · rw [inp_hi _ _ (by omega) hi] at h1 h2
    simp only [gb, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [h1.1] at h2
    simp at h2

lemma clique_index {i j : ℕ} : j * (j - 1) / 2 + i = j.choose 2 + i := by
  rw [Nat.choose_two_right]

lemma no_clique_H {n : ℕ} (χ : Fin n → Fin 3) :
    ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (bitsOf (n.choose 2) (hb χ)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  rintro ⟨S, hS, hall⟩
  obtain ⟨x, hx, y, hy, hxy, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := (Finset.univ : Finset (Fin 3))) (f := χ) (by simp [hS]) (by intro a _; simp)
  rcases lt_or_gt_of_ne hxy with hl | hl
  · have := hall x hx y hy hl
    rw [clique_index, show (y : ℕ).choose 2 + (x : ℕ) = idx x y from rfl,
      bits_get _ _ (idx_lt hl), hb_mono χ hl hc] at this
    exact absurd this (by simp)
  · have := hall y hy x hx hl
    rw [clique_index, show (x : ℕ).choose 2 + (y : ℕ) = idx y x from rfl,
      bits_get _ _ (idx_lt hl), hb_mono χ hl hc.symm] at this
    exact absurd this (by simp)

lemma clique_G {n : ℕ} (χ : Fin n → Fin 3) {u v b c : Fin n} (huv : u < v)
    (hbu : b ≠ u) (hbv : b ≠ v) (hcu : c ≠ u) (hcv : c ≠ v) (hbc' : b ≠ c)
    (h1 : χ u = χ v) (h2 : χ b ≠ χ u) (h3 : χ c ≠ χ u) (h4 : χ b ≠ χ c) :
    ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (bitsOf (n.choose 2) (gb χ (idx u v))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ))
          false = true := by
  have huv' : u ≠ v := ne_of_lt huv
  refine ⟨{u, v, b, c}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc']
    · simp [hbc', hbv, hcv, hbu, hcu, Ne.symm hbv, Ne.symm hcv]
    · simp [huv', Ne.symm hbu, Ne.symm hcu]
  · intro i hi j hj hij
    have hij' : i < j := hij
    rw [clique_index, show (j : ℕ).choose 2 + (i : ℕ) = idx i j from rfl,
      bits_get _ _ (idx_lt hij')]
    simp only [gb, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hc : χ i = χ j
    · right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd hij' (lt_irrefl _)
        | exact absurd hij' (lt_asymm huv)
        | exact absurd hc (by rw [h1] at *; first | exact h2 | exact h3 | exact h4 | exact Ne.symm h2 | exact Ne.symm h3 | exact Ne.symm h4)
        | simp_all
    · left
      simp only [hb, decide_eq_true_eq]
      exact ⟨i, j, hij', rfl, hc⟩

/-! ## Counting colourings -/

lemma recolor {n : ℕ} (Z : Finset (Fin n)) (α : Fin n → Fin n) (hα : ∀ z ∈ Z, α z ∉ Z)
    (Q : (Fin n → Fin 3) → Prop) [DecidablePred Q]
    (hQ : ∀ χ, Q χ → ∀ z ∈ Z, χ z = χ (α z)) :
    (Finset.univ.filter Q).card * 3 ^ Z.card ≤ 3 ^ n := by
  classical
  let Φ : {χ // Q χ} × (Z → Fin 3) → (Fin n → Fin 3) := fun p x =>
    if h : x ∈ Z then p.1.1 x + p.2 ⟨x, h⟩ else p.1.1 x
  have inj : Function.Injective Φ := by
    rintro ⟨⟨χ, hχ⟩, δ⟩ ⟨⟨χ', hχ'⟩, δ'⟩ he
    have off : ∀ x, x ∉ Z → χ x = χ' x := by
      intro x hx
      have := congrFun he x
      simpa [Φ, hx] using this
    have hcc : χ = χ' := by
      funext x
      by_cases hx : x ∈ Z
      · rw [hQ χ hχ x hx, hQ χ' hχ' x hx]; exact off _ (hα x hx)
      · exact off x hx
    subst hcc
    have hdd : δ = δ' := by
      funext ⟨x, hx⟩
      have := congrFun he x
      simp only [Φ, dif_pos hx] at this
      exact add_left_cancel this
    subst hdd
    rfl
  have := Fintype.card_le_of_injective Φ inj
  have e1 : Fintype.card {χ // Q χ} = (Finset.univ.filter Q).card := Fintype.card_subtype Q
  have e2 : Fintype.card (Z → Fin 3) = 3 ^ Z.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have e3 : Fintype.card (Fin n → Fin 3) = 3 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_prod, e1, e2, e3] at this
  exact this

lemma sq_le_pow (t : ℕ) : t * t ≤ 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp
    · rw [pow_succ]; nlinarith

lemma or_bound {n : ℕ} (P : Finset (Fin n × Fin n)) (hP : ∀ p ∈ P, p.1 < p.2) :
    P.card * (Finset.univ.filter (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2)).card
      ≤ 2 * 3 ^ n := by
  classical
  set F := (Finset.univ.filter (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2)).card with hF
  let Mt := P.powerset.filter (fun M : Finset (Fin n × Fin n) =>
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image Mt Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hMP, hMm⟩ := Finset.mem_filter.mp hM
  have hMP' : M ⊆ P := Finset.mem_powerset.mp hMP
  -- every edge of P meets the matching
  have cover : ∀ f ∈ P, ∃ e ∈ M, f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2 := by
    intro f hf
    by_contra hc
    push_neg at hc
    have hfM : f ∉ M := fun h => (hc f h).1 rfl
    have hin : insert f M ∈ Mt := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hf hMP'), ?_⟩
      intro e he g hg hne
      rw [Finset.mem_insert] at he hg
      rcases he with rfl | he <;> rcases hg with rfl | hg
      · exact absurd rfl hne
      · exact hc g hg
      · obtain ⟨a1, a2, a3, a4⟩ := hc e he
        exact ⟨Ne.symm a1, Ne.symm a3, Ne.symm a2, Ne.symm a4⟩
      · exact hMm e he g hg hne
    have := hmax _ hin
    rw [Finset.card_insert_of_notMem hfM] at this
    omega
  let V := M.image Prod.fst ∪ M.image Prod.snd
  have hV : V.card ≤ 2 * M.card := by
    calc V.card ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ M.card + M.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * M.card := by ring
  let star : Fin n → Finset (Fin n × Fin n) := fun x => P.filter (fun f => f.1 = x ∨ f.2 = x)
  have hPV : P ⊆ V.biUnion star := by
    intro f hf
    obtain ⟨e, he, h⟩ := cover f hf
    rw [Finset.mem_biUnion]
    rcases h with h | h | h | h
    · exact ⟨e.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
        Finset.mem_filter.mpr ⟨hf, Or.inl h⟩⟩
    · exact ⟨e.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
        Finset.mem_filter.mpr ⟨hf, Or.inl h⟩⟩
    · exact ⟨e.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
        Finset.mem_filter.mpr ⟨hf, Or.inr h⟩⟩
    · exact ⟨e.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
        Finset.mem_filter.mpr ⟨hf, Or.inr h⟩⟩
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · have : P.card = 0 := by
      have := Finset.card_le_card hPV
      rw [hVe, Finset.biUnion_empty, Finset.card_empty] at this
      omega
    rw [this]; simp
  obtain ⟨xs, hxs, hxmax⟩ := Finset.exists_max_image V (fun x => (star x).card) hVne
  have hPcard : P.card ≤ 2 * M.card * (star xs).card := by
    calc P.card ≤ (V.biUnion star).card := Finset.card_le_card hPV
      _ ≤ ∑ x ∈ V, (star x).card := Finset.card_biUnion_le
      _ ≤ V.card * (star xs).card := by
          have := Finset.sum_le_card_nsmul V (fun x => (star x).card) _ hxmax
          simpa using this
      _ ≤ 2 * M.card * (star xs).card := Nat.mul_le_mul_right _ hV
  -- matching recolouring
  have hmatch : F * 3 ^ M.card ≤ 3 ^ n := by
    let α : Fin n → Fin n := fun x =>
      if h : ∃ e ∈ M, e.1 = x then (Classical.choose h).2 else x
    have hα1 : ∀ z ∈ M.image Prod.fst, (z, α z) ∈ M := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      have h : ∃ e' ∈ M, e'.1 = e.1 := ⟨e, he, rfl⟩
      have hs := Classical.choose_spec h
      have : (e.1, α e.1) = Classical.choose h := by
        simp only [α, dif_pos h]
        exact Prod.ext hs.2.symm rfl
      rw [this]; exact hs.1
    have hfst : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
      intro e he f hf hef
      by_contra hne
      exact (hMm e he f hf hne).1 hef
    have hcard : (M.image Prod.fst).card = M.card := Finset.card_image_of_injOn hfst
    have := recolor (M.image Prod.fst) α (by
        intro z hz hz'
        have h1 := hα1 z hz
        obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hz'
        have hlt := hP _ (hMP' h1)
        have hne : (z, α z) ≠ e' := by
          intro h
          have h2 : z = α z := by rw [← h] at hee; exact hee
          exact (ne_of_lt (show z < α z from hlt)) h2
        exact (hMm _ h1 e' he' hne).2.2.1 hee.symm)
      (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2)
      (fun χ hχ z hz => hχ _ (hMP' (hα1 z hz)))
    rw [hcard] at this
    exact this
  -- star recolouring
  have hstar : F * 3 ^ (star xs).card ≤ 3 ^ n := by
    let oth : Fin n × Fin n → Fin n := fun f => if f.1 = xs then f.2 else f.1
    have hinj : Set.InjOn oth (star xs : Set (Fin n × Fin n)) := by
      intro f hf g hg hfg
      have hf' := Finset.mem_filter.mp hf
      have hg' := Finset.mem_filter.mp hg
      have lf := hP f hf'.1
      have lg := hP g hg'.1
      simp only [oth] at hfg
      by_cases h1 : f.1 = xs <;> by_cases h2 : g.1 = xs <;> simp only [h1, h2, if_true, if_false] at hfg
      · exact Prod.ext (h1.trans h2.symm) hfg
      · have h2' : g.2 = xs := hg'.2.resolve_left h2
        exfalso
        have : f.1 < f.2 := lf
        rw [h1, hfg] at this
        have : g.1 < g.2 := lg
        rw [h2'] at this
        exact lt_asymm ‹xs < g.1› this
      · have h1' : f.2 = xs := hf'.2.resolve_left h1
        exfalso
        have : g.1 < g.2 := lg
        rw [h2, ← hfg] at this
        have : f.1 < f.2 := lf
        rw [h1'] at this
        exact lt_asymm ‹xs < f.1› this
      · have h1' : f.2 = xs := hf'.2.resolve_left h1
        have h2' : g.2 = xs := hg'.2.resolve_left h2
        exact Prod.ext hfg (h1'.trans h2'.symm)
    have hcard : ((star xs).image oth).card = (star xs).card := Finset.card_image_of_injOn hinj
    have := recolor ((star xs).image oth) (fun _ => xs) (by
        intro z _ hx
        obtain ⟨f, hf, hfx⟩ := Finset.mem_image.mp hx
        have hf' := Finset.mem_filter.mp hf
        have lf := hP f hf'.1
        simp only [oth] at hfx
        by_cases h1 : f.1 = xs
        · rw [if_pos h1] at hfx; rw [hfx, ← h1] at lf; exact lt_irrefl _ lf
        · rw [if_neg h1] at hfx; exact h1 hfx)
      (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2)
      (by
        intro χ hχ z hz
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
        have hf' := Finset.mem_filter.mp hf
        have hm := hχ f hf'.1
        simp only [oth]
        by_cases h1 : f.1 = xs
        · rw [if_pos h1, ← h1]; exact hm.symm
        · rw [if_neg h1, ← hf'.2.resolve_left h1]; exact hm)
    rw [hcard] at this
    exact this
  -- combine
  set a := M.card
  set d := (star xs).card
  rcases le_total a d with had | hda
  · calc P.card * F ≤ 2 * a * d * F := Nat.mul_le_mul_right _ hPcard
      _ ≤ 2 * (d * d) * F := by
          apply Nat.mul_le_mul_right; nlinarith
      _ ≤ 2 * 3 ^ d * F := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ (sq_le_pow d)
      _ = 2 * (F * 3 ^ d) := by ring
      _ ≤ 2 * 3 ^ n := Nat.mul_le_mul_left _ hstar
  · calc P.card * F ≤ 2 * a * d * F := Nat.mul_le_mul_right _ hPcard
      _ ≤ 2 * (a * a) * F := by
          apply Nat.mul_le_mul_right; nlinarith
      _ ≤ 2 * 3 ^ a * F := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ (sq_le_pow a)
      _ = 2 * (F * 3 ^ a) := by ring
      _ ≤ 2 * 3 ^ n := Nat.mul_le_mul_left _ hmatch

/-- Lower bound on the number of test colourings of one edge. -/
lemma tests_lower {n : ℕ} (u v b c : Fin n) (hbu : b ≠ u) (hbv : b ≠ v) (hcu : c ≠ u)
    (hcv : c ≠ v) (hbc : b ≠ c) (huv : u ≠ v) :
    3 ^ n ≤ 27 * (Finset.univ.filter (fun χ : Fin n → Fin 3 =>
      χ u = χ v ∧ χ b ≠ χ u ∧ χ c ≠ χ u ∧ χ b ≠ χ c)).card := by
  classical
  let T := Finset.univ.filter (fun χ : Fin n → Fin 3 =>
      χ u = χ v ∧ χ b ≠ χ u ∧ χ c ≠ χ u ∧ χ b ≠ χ c)
  let ψ : (Fin n → Fin 3) → (Fin n → Fin 3) := fun χ x =>
    if x = v then χ u else if x = b then χ u + 1 else if x = c then χ u + 2 else χ x
  have hψT : ∀ χ, ψ χ ∈ T := by
    intro χ
    have hu : ψ χ u = χ u := by simp [ψ, huv, Ne.symm hbu, Ne.symm hcu]
    have hv : ψ χ v = χ u := by simp [ψ]
    have hb' : ψ χ b = χ u + 1 := by simp [ψ, hbv]
    have hc' : ψ χ c = χ u + 2 := by simp [ψ, hcv, hbc.symm]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hu, hv, hb', hc']
    generalize χ u = k
    revert k; decide
  let Φ : (Fin n → Fin 3) → {χ // χ ∈ T} × (Fin 3 × Fin 3 × Fin 3) :=
    fun χ => (⟨ψ χ, hψT χ⟩, (χ v, χ b, χ c))
  have inj : Function.Injective Φ := by
    intro χ χ' he
    simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    funext x
    by_cases hxv : x = v
    · rw [hxv]; exact h2
    by_cases hxb : x = b
    · rw [hxb]; exact h3
    by_cases hxc : x = c
    · rw [hxc]; exact h4
    have := congrFun h1 x
    simpa [ψ, hxv, hxb, hxc] using this
  have := Fintype.card_le_of_injective Φ inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
  have h27 : (3 : ℕ) * (3 * 3) = 27 := by norm_num
  rw [h27] at this
  rw [mul_comm]; exact this


def edges (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)

lemma edges_card (n : ℕ) : (edges n).card = n.choose 2 := by
  have hset : (Finset.univ : Finset (Fin n)).powersetCard 2 =
      (edges n).image (fun p => ({p.1, p.2} : Finset (Fin n))) := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image, edges,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Finset.pair_comm _ _⟩
    · rintro ⟨p, hp, rfl⟩
      exact Finset.card_pair (ne_of_lt hp)
  have hinj : Set.InjOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
      (edges n : Set (Fin n × Fin n)) := by
    intro p hp q hq hpq0
    have hpq : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := hpq0
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by
      have : p.1 ∈ ({p.1, p.2} : Finset (Fin n)) := by simp
      rw [hpq] at this; exact this
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by
      have : p.2 ∈ ({p.1, p.2} : Finset (Fin n)) := by simp
      rw [hpq] at this; exact this
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hp'; exact absurd hp' (lt_irrefl _)
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp'; exact absurd (hp'.trans hq') (lt_irrefl _)
    · rw [h1, h2] at hp'; exact absurd hp' (lt_irrefl _)
  rw [← Finset.card_image_of_injOn hinj, ← hset, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

def Te (n : ℕ) (e : Fin n × Fin n) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun χ => χ e.1 = χ e.2 ∧ ∃ b c : Fin n, b ≠ e.1 ∧ b ≠ e.2 ∧ c ≠ e.1 ∧
    c ≠ e.2 ∧ b ≠ c ∧ χ b ≠ χ e.1 ∧ χ c ≠ χ e.1 ∧ χ b ≠ χ c)

def Ch (C : Circuit) (n : ℕ) (j : ℕ) (χ : Fin n → Fin 3) (e : Fin n × Fin n) : Prop :=
  χ e.1 = χ e.2 ∧ ∃ g, C.gates[j]? = some g ∧ idx e.1 e.2 ∈ g.inputs ∧
    ((g.op = .or ∧ val C (inp (n.choose 2) (hb χ)) (2 * n.choose 2 + j) = false) ∨
      (g.op = .and ∧ val C (inp (n.choose 2) (gb χ (idx e.1 e.2))) (2 * n.choose 2 + j) = true))

theorem main (n : ℕ) (C : Circuit) (hn : 4 ≤ n)
    (ops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hout : 2 * n.choose 2 ≤ C.output ∧
      ∃ g : Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = GateOp.or)
    (hspec : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    n.choose 2 ≤ 60 * C.size := by
  classical
  obtain ⟨hoN, g0, hg0, _⟩ := hout
  have hjo_lt : C.output - 2 * n.choose 2 < C.gates.length := by
    by_contra h
    push_neg at h
    rw [List.getElem?_eq_none h] at hg0
    cases hg0
  have hoeq : C.output = 2 * n.choose 2 + (C.output - 2 * n.choose 2) := by omega
  -- every test colouring gives a charged gate
  have claim1 : ∀ e ∈ edges n, ∀ χ ∈ Te n e, ∃ j < C.gates.length, Ch C n j χ e := by
    intro e he χ hχ
    have he' : e.1 < e.2 := (Finset.mem_filter.mp he).2
    simp only [Te, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    obtain ⟨hm, b, c, hb1, hb2, hc1, hc2, hbc, h2, h3, h4⟩ := hχ
    have accG : C.eval (inp (n.choose 2) (gb χ (idx e.1 e.2))) = true :=
      (hspec (bitsOf (n.choose 2) (gb χ (idx e.1 e.2))) (bits_len _ _)).mpr
        (clique_G χ he' hb1 hb2 hc1 hc2 hbc hm h2 h3 h4)
    have rejH : C.eval (inp (n.choose 2) (hb χ)) = false := by
      cases h : C.eval (inp (n.choose 2) (hb χ)) with
      | false => rfl
      | true =>
        exact absurd ((hspec (bitsOf (n.choose 2) (hb χ)) (bits_len _ _)).mp h) (no_clique_H χ)
    have vG : val C (inp (n.choose 2) (gb χ (idx e.1 e.2)))
        (2 * n.choose 2 + (C.output - 2 * n.choose 2)) = true := by
      rw [← hoeq]; exact accG
    have vH : val C (inp (n.choose 2) (hb χ))
        (2 * n.choose 2 + (C.output - 2 * n.choose 2)) = false := by
      rw [← hoeq]; exact rejH
    obtain ⟨j', hj', g, hg, hq, hcase⟩ := descent C (inp (n.choose 2) (gb χ (idx e.1 e.2)))
      (inp (n.choose 2) (hb χ)) (2 * n.choose 2) (inp_len _ _) (inp_len _ _)
      (idx e.1 e.2) ops (lit_crit χ _) _ hjo_lt vG vH
    exact ⟨j', hj', hm, g, hg, hq, hcase⟩
  -- many test colourings per edge
  have lower : ∀ e ∈ edges n, 3 ^ n ≤ 27 * (Te n e).card := by
    intro e he
    have he' : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hcard : 1 < ((Finset.univ : Finset (Fin n)) \ {e.1, e.2}).card := by
      rw [Finset.card_univ_diff, Fintype.card_fin]
      have : ({e.1, e.2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hb hc
    have := tests_lower e.1 e.2 b c hb.1 hb.2 hc.1 hc.2 hbc (ne_of_lt he')
    refine this.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro χ hχ
    simp only [Te, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    exact ⟨hχ.1, b, c, hb.1, hb.2, hc.1, hc.2, hbc, hχ.2.1, hχ.2.2.1, hχ.2.2.2⟩
  -- each gate absorbs few tests
  have pergate : ∀ j < C.gates.length,
      ∑ χ : Fin n → Fin 3, ((edges n).filter (fun e => Ch C n j χ e)).card ≤ 2 * 3 ^ n := by
    intro j hj
    have hgj : C.gates[j]? = some C.gates[j] := by simp [hj]
    rcases ops _ (List.getElem_mem hj) with ha | ho
    · have one : ∀ χ : Fin n → Fin 3, ((edges n).filter (fun e => Ch C n j χ e)).card ≤ 1 := by
        intro χ
        rw [Finset.card_le_one]
        intro e he e' he'
        obtain ⟨heE, hm, g, hg, hq, hc⟩ := Finset.mem_filter.mp he
        obtain ⟨heE', hm', g', hg', hq', hc'⟩ := Finset.mem_filter.mp he'
        have hgg : g = C.gates[j] := Option.some.inj (hg.symm.trans hgj)
        have hgg' : g' = C.gates[j] := Option.some.inj (hg'.symm.trans hgj)
        subst hgg hgg'
        have helt : e.1 < e.2 := (Finset.mem_filter.mp heE).2
        have he'lt : e'.1 < e'.2 := (Finset.mem_filter.mp heE').2
        have valG : val C (inp (n.choose 2) (gb χ (idx e.1 e.2))) (2 * n.choose 2 + j) = true := by
          rcases hc with ⟨h, _⟩ | ⟨_, h⟩
          · rw [ha] at h; cases h
          · exact h
        have ev := val_gate C (inp (n.choose 2) (gb χ (idx e.1 e.2))) j hj
        rw [inp_len] at ev
        rw [ev, ha] at valG
        simp only [GateOp.eval] at valG
        have hi := List.all_eq_true.mp valG _ (List.mem_map.mpr ⟨_, hq', rfl⟩)
        have hlt : idx e'.1 e'.2 < 2 * n.choose 2 + j := by
          have := idx_lt he'lt; omega
        have hi2 : (if idx e'.1 e'.2 < 2 * n.choose 2 + j then
            val C (inp (n.choose 2) (gb χ (idx e.1 e.2))) (idx e'.1 e'.2) else false) = true := hi
        rw [if_pos hlt, val_input C _ _ (by rw [inp_len]; have := idx_lt he'lt; omega),
          inp_lo _ _ (idx_lt he'lt)]
          at hi2
        simp only [gb, hb_mono χ he'lt hm', Bool.false_or, decide_eq_true_eq] at hi2
        obtain ⟨h1, h2⟩ := idx_inj he'lt helt hi2
        exact Prod.ext h1.symm h2.symm
      calc ∑ χ : Fin n → Fin 3, ((edges n).filter (fun e => Ch C n j χ e)).card
          ≤ ∑ χ : Fin n → Fin 3, 1 := Finset.sum_le_sum (fun χ _ => one χ)
        _ = 3 ^ n := by simp
        _ ≤ 2 * 3 ^ n := by omega
    · let P := (edges n).filter (fun e => idx e.1 e.2 ∈ C.gates[j].inputs)
      have hPlt : ∀ p ∈ P, p.1 < p.2 := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have each : ∀ χ : Fin n → Fin 3, ((edges n).filter (fun e => Ch C n j χ e)).card ≤
          if (∀ p ∈ P, χ p.1 = χ p.2) then P.card else 0 := by
        intro χ
        split_ifs with hmono
        · apply Finset.card_le_card
          intro e he
          obtain ⟨heE, hm, g, hg, hq, hc⟩ := Finset.mem_filter.mp he
          have hgg : g = C.gates[j] := Option.some.inj (hg.symm.trans hgj)
          subst hgg
          exact Finset.mem_filter.mpr ⟨heE, hq⟩
        · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e heE hch
          obtain ⟨hm, g, hg, hq, hc⟩ := hch
          apply hmono
          have hgg : g = C.gates[j] := Option.some.inj (hg.symm.trans hgj)
          subst hgg
          have valH : val C (inp (n.choose 2) (hb χ)) (2 * n.choose 2 + j) = false := by
            rcases hc with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · rw [ho] at h; cases h
          intro p hp
          obtain ⟨hpE, hpq⟩ := Finset.mem_filter.mp hp
          have hplt : p.1 < p.2 := (Finset.mem_filter.mp hpE).2
          have ev := val_gate C (inp (n.choose 2) (hb χ)) j hj
          rw [inp_len] at ev
          rw [ev, ho] at valH
          simp only [GateOp.eval] at valH
          have hlt : idx p.1 p.2 < 2 * n.choose 2 + j := by
            have := idx_lt hplt; omega
          have hfalse : (if idx p.1 p.2 < 2 * n.choose 2 + j then
              val C (inp (n.choose 2) (hb χ)) (idx p.1 p.2) else false) = false := by
            by_contra hc'
            have : (C.gates[j].inputs.map fun i => if i < 2 * n.choose 2 + j then
                val C (inp (n.choose 2) (hb χ)) i else false).any id = true :=
              List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hpq, rfl⟩, by simpa using hc'⟩
            rw [this] at valH; cases valH
          rw [if_pos hlt, val_input C _ _ (by rw [inp_len]; have := idx_lt hplt; omega),
            inp_lo _ _ (idx_lt hplt)]
            at hfalse
          exact hb_true χ hplt hfalse
      calc ∑ χ : Fin n → Fin 3, ((edges n).filter (fun e => Ch C n j χ e)).card
          ≤ ∑ χ : Fin n → Fin 3, (if (∀ p ∈ P, χ p.1 = χ p.2) then P.card else 0) :=
            Finset.sum_le_sum (fun χ _ => each χ)
        _ = ∑ χ ∈ Finset.univ.filter (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2),
              P.card := (Finset.sum_filter _ _).symm
        _ = P.card * (Finset.univ.filter
              (fun χ : Fin n → Fin 3 => ∀ p ∈ P, χ p.1 = χ p.2)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * 3 ^ n := or_bound P hPlt
  -- double counting
  have total : (edges n).card * 3 ^ n ≤ 27 * (2 * 3 ^ n * C.gates.length) := by
    calc (edges n).card * 3 ^ n = ∑ e ∈ edges n, 3 ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ edges n, 27 * (Te n e).card := Finset.sum_le_sum lower
      _ = 27 * ∑ e ∈ edges n, (Te n e).card := by rw [Finset.mul_sum]
      _ ≤ 27 * ∑ e ∈ edges n, ∑ j ∈ Finset.range C.gates.length,
            (Finset.univ.filter (fun χ => Ch C n j χ e)).card := by
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum
          intro e he
          calc (Te n e).card ≤ ((Finset.range C.gates.length).biUnion
                (fun j => Finset.univ.filter (fun χ => Ch C n j χ e))).card := by
                apply Finset.card_le_card
                intro χ hχ
                obtain ⟨j, hj, hch⟩ := claim1 e he χ hχ
                exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩⟩
            _ ≤ _ := Finset.card_biUnion_le
      _ = 27 * ∑ j ∈ Finset.range C.gates.length, ∑ χ : Fin n → Fin 3,
            ((edges n).filter (fun e => Ch C n j χ e)).card := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
      _ ≤ 27 * ∑ j ∈ Finset.range C.gates.length, 2 * 3 ^ n := by
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum
          intro j hj
          exact pergate j (Finset.mem_range.mp hj)
      _ = 27 * (2 * 3 ^ n * C.gates.length) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm (C.gates.length)]
  rw [edges_card] at total
  have hpos : 0 < 3 ^ n := by positivity
  have h2 : n.choose 2 * 3 ^ n ≤ (54 * C.gates.length) * 3 ^ n := by
    calc n.choose 2 * 3 ^ n ≤ 27 * (2 * 3 ^ n * C.gates.length) := total
      _ = (54 * C.gates.length) * 3 ^ n := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 hpos
  show n.choose 2 ≤ 60 * C.gates.length
  omega

end PEqualNP.Outside.L_clb_789_aux

theorem PEqualNP.Outside.L_clb_789 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 4 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n.choose 2 ≤ 60 * C.size := by
  intro n C hn ops _ hout hspec
  exact PEqualNP.Outside.L_clb_789_aux.main n C hn ops hout hspec
