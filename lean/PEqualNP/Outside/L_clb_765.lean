import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_clb_765

private lemma getD_left {α : Type} (l t : List α) (i : ℕ)
    (d : α) (h : i < l.length) :
    (l ++ t).getD i d = l.getD i d := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simpa using h)

private lemma getD_right {α : Type} (l t : List α) (i : ℕ)
    (d : α) :
    (l ++ t).getD (l.length + i) d = t.getD i d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : (a :: l).length + i = (l.length + i) + 1 := by
      simp <;> omega
    rw [h]
    exact ih

private lemma getD_outside {α : Type} (l : List α) (i : ℕ)
    (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      exact ih i (by simpa using h)

private lemma getD_map_inside {α β : Type} (l : List α)
    (f : α → β) (i : ℕ) (d : α) (e : β)
    (h : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simpa using h)

private lemma getD_element {α : Type} (l : List α) (i : ℕ)
    (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simpa using h)

private lemma lookup_some {α : Type} {l : List α}
    {j : ℕ} {a : α} (h : l[j]? = some a) :
    j < l.length ∧ a ∈ l := by
  induction l generalizing j with
  | nil => simp at h
  | cons b l ih =>
    cases j with
    | zero =>
      have he : b = a := by simpa using h
      subst a
      simp
    | succ j =>
      have ht : l[j]? = some a := by simpa using h
      obtain ⟨hj, hm⟩ := ih ht
      exact ⟨by simpa using hj, by simp [hm]⟩

private def appendFold {α β : Type} (f : List α → β → α)
    (l : List α) (gs : List β) : List α :=
  gs.foldl (fun p g => p ++ [f p g]) l

private lemma appendFold_get {α β : Type}
    (f : List α → β → α) (l : List α) (gs : List β)
    (i : ℕ) (d : α) (h : i < l.length) :
    (appendFold f l gs).getD i d = l.getD i d := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    change
      (appendFold f (l ++ [f l g]) gs).getD i d =
        l.getD i d
    calc
      _ = (l ++ [f l g]).getD i d :=
        ih _ (by simp <;> omega)
      _ = _ := getD_left l _ i d h

private lemma appendFold_at {α β : Type}
    (f : List α → β → α) (l : List α) (gs : List β)
    (j : ℕ) (g : β) (d : α) (h : gs[j]? = some g) :
    ∃ p : List α,
      p.length = l.length + j ∧
      (∀ i, i < p.length →
        (appendFold f l gs).getD i d = p.getD i d) ∧
      (appendFold f l gs).getD (l.length + j) d = f p g := by
  induction gs generalizing l j with
  | nil => simp at h
  | cons a gs ih =>
    cases j with
    | zero =>
      have he : a = g := by simpa using h
      subst g
      refine ⟨l, by simp, ?_, ?_⟩
      · intro i hi
        exact appendFold_get f l (a :: gs) i d hi
      · change
          (appendFold f (l ++ [f l a]) gs).getD
            (l.length + 0) d = f l a
        simp only [Nat.add_zero]
        calc
          _ = (l ++ [f l a]).getD l.length d :=
            appendFold_get f _ _ _ _ (by simp)
          _ = _ := by
            simpa using getD_right l [f l a] 0 d
    | succ j =>
      have ht : gs[j]? = some g := by simpa using h
      obtain ⟨p, hp, hget, hval⟩ :=
        ih (l ++ [f l a]) j ht
      have he :
          (l ++ [f l a]).length + j = l.length + j.succ := by
        simp <;> omega
      refine ⟨p, hp.trans he, ?_, ?_⟩
      · exact hget
      · change
          (appendFold f (l ++ [f l a]) gs).getD
            (l.length + j.succ) d = f p g
        rw [← he]
        exact hval

private lemma appendFold_read {α β : Type}
    (f : (ℕ → α) → β → α)
    (l : List α) (gs : List β)
    (j : ℕ) (g : β) (d : α) (h : gs[j]? = some g) :
    (appendFold (fun p a => f (fun i => p.getD i d) a)
      l gs).getD (l.length + j) d =
    f (fun i =>
      if i < l.length + j then
        (appendFold (fun p a => f (fun t => p.getD t d) a)
          l gs).getD i d
      else d) g := by
  obtain ⟨p, hp, hget, hval⟩ :=
    appendFold_at (fun p a => f (fun i => p.getD i d) a)
      l gs j g d h
  rw [hval]
  apply congrArg (fun r : ℕ → α => f r g)
  funext i
  by_cases hi : i < l.length + j
  · rw [if_pos hi]
    exact (hget i (by omega)).symm
  · rw [if_neg hi]
    exact getD_outside p i d (by omega)

private lemma all_map_true {α : Type} (l : List α)
    (f : α → Bool) :
    (l.map f).all id = true ↔
      ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons, id_eq,
      Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha, hl⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · intro h
      exact ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩

private lemma any_map_true {α : Type} (l : List α)
    (f : α → Bool) :
    (l.map f).any id = true ↔
      ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons, id_eq,
      Bool.or_eq_true, ih]
    constructor
    · rintro (ha | ⟨b, hb, ht⟩)
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp [hb], ht⟩
    · rintro ⟨b, hb, ht⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl ht
      · exact Or.inr ⟨b, hb, ht⟩

private lemma le_fold_max (l : List ℕ) (a : ℕ)
    (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    change a ≤ max b (l.foldr max 0)
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact le_trans (ih hm) (le_max_right _ _)

private def triangular (j : ℕ) : ℕ :=
  j * (j - 1) / 2

private lemma triangular_succ (j : ℕ) :
    triangular (j + 1) = triangular j + j := by
  have h :
      (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
    cases j with
    | zero => rfl
    | succ t =>
      change (t + 1 + 1) * (t + 1) =
        (t + 1) * t + 2 * (t + 1)
      ring
  unfold triangular
  rw [h]
  omega

private lemma choose_triangular (n : ℕ) :
    n.choose 2 = triangular n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1).choose 2 = triangular (n + 1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, ih,
      triangular_succ] <;> omega

private lemma triangular_mono {a b : ℕ} (h : a ≤ b) :
    triangular a ≤ triangular b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases hab : a ≤ b
    · have ht := ih hab
      change triangular a ≤ triangular (b + 1)
      rw [triangular_succ]
      omega
    · have he : a = b + 1 := by omega
      subst a
      exact le_rfl

private def edgeIndex (a b : ℕ) : ℕ :=
  triangular b + a

private lemma edgeIndex_lt {n : ℕ} {a b : Fin n}
    (h : (a : ℕ) < (b : ℕ)) :
    edgeIndex a b < n.choose 2 := by
  have hb : (b : ℕ) + 1 ≤ n := by
    have := b.isLt
    omega
  have ht := triangular_mono hb
  rw [triangular_succ] at ht
  rw [choose_triangular]
  unfold edgeIndex
  omega

private lemma edgeIndex_injective {n : ℕ}
    {a b c d : Fin n}
    (hab : (a : ℕ) < (b : ℕ))
    (hcd : (c : ℕ) < (d : ℕ))
    (he : edgeIndex a b = edgeIndex c d) :
    a = c ∧ b = d := by
  have hbd : (b : ℕ) = (d : ℕ) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hm := triangular_mono
        (show (b : ℕ) + 1 ≤ (d : ℕ) by omega)
      rw [triangular_succ] at hm
      unfold edgeIndex at he
      omega
    · have hm := triangular_mono
        (show (d : ℕ) + 1 ≤ (b : ℕ) by omega)
      rw [triangular_succ] at hm
      unfold edgeIndex at he
      omega
  have hac : (a : ℕ) = (c : ℕ) := by
    unfold edgeIndex at he
    rw [hbd] at he
    omega
  exact ⟨Fin.ext hac, Fin.ext hbd⟩

private def present {n : ℕ} (U : Finset (Fin n))
    (i : ℕ) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U,
    (a : ℕ) < (b : ℕ) ∧ edgeIndex a b = i

private lemma present_mono {n : ℕ}
    {U S : Finset (Fin n)} {i : ℕ}
    (h : U ⊆ S) (hp : present U i) :
    present S i := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := hp
  exact ⟨a, h ha, b, h hb, hab, he⟩

private noncomputable def bits {n : ℕ}
    (U : Finset (Fin n)) : List Bool := by
  classical
  exact List.ofFn
    (fun i : Fin (n.choose 2) => decide (present U i.val))

private noncomputable def rails {n : ℕ}
    (U : Finset (Fin n)) : List Bool :=
  bits U ++ (bits U).map (fun b => !b)

private def R (n : ℕ) : ℕ :=
  2 * n.choose 2

private lemma bits_length {n : ℕ} (U : Finset (Fin n)) :
    (bits U).length = n.choose 2 := by
  simp [bits]

private lemma rails_length {n : ℕ} (U : Finset (Fin n)) :
    (rails U).length = R n := by
  simp [rails, bits_length, R] <;> omega

private lemma bits_true {n : ℕ} (U : Finset (Fin n))
    {i : ℕ} (hi : i < n.choose 2) :
    (bits U).getD i false = true ↔ present U i := by
  classical
  have h : i < (bits U).length := by
    simpa only [bits_length] using hi
  rw [getD_element (bits U) i false h]
  simp [bits]

private lemma bits_edge {n : ℕ} (U : Finset (Fin n))
    {a b : Fin n} (hab : (a : ℕ) < (b : ℕ)) :
    (bits U).getD (edgeIndex a b) false = true ↔
      a ∈ U ∧ b ∈ U := by
  rw [bits_true U (edgeIndex_lt hab)]
  constructor
  · rintro ⟨c, hc, d, hd, hcd, he⟩
    obtain ⟨hca, hdb⟩ := edgeIndex_injective hcd hab he
    exact ⟨hca ▸ hc, hdb ▸ hd⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩

private lemma rails_positive {n : ℕ} (U : Finset (Fin n))
    {i : ℕ} (hi : i < n.choose 2) :
    (rails U).getD i false = (bits U).getD i false := by
  unfold rails
  exact getD_left _ _ _ _ (by simpa only [bits_length] using hi)

private lemma rails_negative {n : ℕ} (U : Finset (Fin n))
    {i : ℕ} (hi : n.choose 2 ≤ i) (hi' : i < R n) :
    (rails U).getD i false =
      !((bits U).getD (i - n.choose 2) false) := by
  have hj : i - n.choose 2 < (bits U).length := by
    rw [bits_length]
    unfold R at hi'
    omega
  have he : i = (bits U).length + (i - n.choose 2) := by
    rw [bits_length]
    omega
  have ht := getD_right (bits U) ((bits U).map (fun b => !b))
    (i - n.choose 2) false
  rw [← he] at ht
  exact ht.trans
    (getD_map_inside (bits U) (fun b => !b)
      (i - n.choose 2) false false hj)

private noncomputable def value (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) (i : ℕ) : Bool :=
  (C.wires (rails U)).getD i false

private def dep (C : Circuit) (r i : ℕ) : ℕ :=
  (C.depths r).getD i 0

private noncomputable def readWire (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) (i a : ℕ) : Bool :=
  if a < i then value C U a else false

private lemma value_input (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {i : ℕ} (hi : i < R n) :
    value C U i = (rails U).getD i false := by
  exact appendFold_get
    (fun p (g : Gate) =>
      g.op.eval (g.inputs.map (fun a => p.getD a false)))
    (rails U) C.gates i false
    (by simpa only [rails_length] using hi)

private lemma value_positive (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {i : ℕ} (hi : i < n.choose 2) :
    value C U i = true ↔ present U i := by
  have hr : i < R n := by unfold R; omega
  rw [value_input C U hr, rails_positive U hi]
  exact bits_true U hi

private lemma value_negative (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {i : ℕ}
    (hi : n.choose 2 ≤ i) (hi' : i < R n) :
    value C U i = true ↔ ¬ present U (i - n.choose 2) := by
  have hj : i - n.choose 2 < n.choose 2 := by
    unfold R at hi'
    omega
  rw [value_input C U hi', rails_negative U hi hi',
    ← bits_true U hj]
  cases (bits U).getD (i - n.choose 2) false <;> decide

private lemma value_gate (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {j : ℕ} {g : Gate}
    (hg : C.gates[j]? = some g) :
    value C U (R n + j) =
      g.op.eval (g.inputs.map (readWire C U (R n + j))) := by
  change value C U (R n + j) =
    g.op.eval (g.inputs.map
      (fun a => if a < R n + j then value C U a else false))
  have h := appendFold_read
    (fun (p : ℕ → Bool) (g : Gate) =>
      g.op.eval (g.inputs.map p))
    (rails U) C.gates j g false hg
  simpa only [rails_length, value, Circuit.wires,
    appendFold] using h

private lemma depth_gate (C : Circuit) (r : ℕ)
    {j : ℕ} {g : Gate} (hg : C.gates[j]? = some g) :
    dep C r (r + j) =
      (g.inputs.map
        (fun a => if a < r + j then dep C r a else 0)).foldr
          max 0 + 1 := by
  have h := appendFold_read
    (fun (p : ℕ → ℕ) (g : Gate) =>
      (g.inputs.map p).foldr max 0 + 1)
    (List.replicate r 0) C.gates j g 0 hg
  simpa only [List.length_replicate, dep, Circuit.depths,
    appendFold] using h

private lemma depth_predecessor (C : Circuit) (r : ℕ)
    {j a : ℕ} {g : Gate} (hg : C.gates[j]? = some g)
    (ha : a ∈ g.inputs) (hlt : a < r + j) :
    dep C r a < dep C r (r + j) := by
  rw [depth_gate C r hg]
  have hm := le_fold_max
    (g.inputs.map
      (fun a => if a < r + j then dep C r a else 0))
    (if a < r + j then dep C r a else 0)
    (List.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [if_pos hlt] at hm
  omega

private lemma gate_at (C : Circuit) (r i : ℕ)
    (hr : r ≤ i) (hi : i < r + C.size) :
    ∃ j g, i = r + j ∧ C.gates[j]? = some g := by
  let j := i - r
  have hj : j < C.gates.length := by
    unfold Circuit.size at hi
    dsimp [j]
    omega
  refine ⟨j, C.gates[j], ?_, ?_⟩
  · dsimp [j]
    omega
  · simp [hj]

private lemma depth_zero_input (C : Circuit) (r i : ℕ)
    (hi : i < r + C.size) (hd : dep C r i = 0) :
    i < r := by
  by_contra hn
  obtain ⟨j, g, he, hg⟩ :=
    gate_at C r i (by omega) hi
  rw [he, depth_gate C r hg] at hd
  omega

private lemma and_gate (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {j : ℕ} {g : Gate}
    (hg : C.gates[j]? = some g) (ho : g.op = GateOp.and) :
    value C U (R n + j) = true ↔
      ∀ a ∈ g.inputs, readWire C U (R n + j) a = true := by
  rw [value_gate C U hg, ho]
  exact all_map_true _ _

private lemma or_gate (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {j : ℕ} {g : Gate}
    (hg : C.gates[j]? = some g) (ho : g.op = GateOp.or) :
    value C U (R n + j) = true ↔
      ∃ a ∈ g.inputs, readWire C U (R n + j) a = true := by
  rw [value_gate C U hg, ho]
  exact any_map_true _ _

private def Plain (C : Circuit) (r i : ℕ) : Prop :=
  ∀ j g, i = r + j → C.gates[j]? = some g →
    g.op = GateOp.and

private lemma plain_of_and {C : Circuit} {r i j : ℕ}
    {g : Gate} (he : i = r + j)
    (hg : C.gates[j]? = some g) (ho : g.op = GateOp.and) :
    Plain C r i := by
  intro t h ht hh
  have hj : t = j := by omega
  subst t
  rw [hg] at hh
  have heq : g = h := Option.some.inj hh
  simpa only [← heq] using ho

private def Block {α : Type} (U : Finset α)
    (P : Finset α → Prop) (q : ℕ) : Prop :=
  ∃ B : Finset α,
    B.card ≤ q ∧
    (∀ a ∈ B, a ∉ U) ∧
    ∀ S, U ⊆ S → P S → ∃ a ∈ B, a ∈ S

private lemma block_empty {α : Type} {U : Finset α}
    {P : Finset α → Prop} {q : ℕ}
    (h : ∀ S, U ⊆ S → ¬ P S) :
    Block U P q := by
  refine ⟨∅, by simp, by simp, ?_⟩
  intro S hs hp
  exact (h S hs hp).elim

private lemma block_imp {α : Type} {U : Finset α}
    {P Q : Finset α → Prop} {a b : ℕ}
    (h : Block U P a) (hab : a ≤ b)
    (hp : ∀ S, Q S → P S) :
    Block U Q b := by
  obtain ⟨B, hc, hu, hs⟩ := h
  exact ⟨B, le_trans hc hab, hu,
    fun S hUS hQ => hs S hUS (hp S hQ)⟩

private lemma block_list {α : Type} (U : Finset α)
    (l : List ℕ) (P : ℕ → Finset α → Prop) (q : ℕ)
    (h : ∀ a ∈ l, Block U (P a) q) :
    Block U (fun S => ∃ a ∈ l, P a S) (l.length * q) := by
  classical
  induction l with
  | nil =>
    apply block_empty
    simp
  | cons a l ih =>
    obtain ⟨A, hA, hAU, hAP⟩ := h a (by simp)
    obtain ⟨B, hB, hBU, hBP⟩ :=
      ih (fun b hb => h b (by simp [hb]))
    refine ⟨A ∪ B, ?_, ?_, ?_⟩
    · calc
        _ ≤ A.card + B.card := Finset.card_union_le _ _
        _ ≤ q + l.length * q := Nat.add_le_add hA hB
        _ = (a :: l).length * q := by
          simp [Nat.succ_mul, Nat.add_comm]
    · intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · exact hAU b hb
      · exact hBU b hb
    · intro S hUS hp
      obtain ⟨b, hb, hbp⟩ := hp
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨c, hc, hcs⟩ := hAP S hUS hbp
        exact ⟨c, Finset.mem_union.mpr (Or.inl hc), hcs⟩
      · obtain ⟨c, hc, hcs⟩ := hBP S hUS ⟨b, hb, hbp⟩
        exact ⟨c, Finset.mem_union.mpr (Or.inr hc), hcs⟩

private lemma input_block (C : Circuit) {n : ℕ}
    (U : Finset (Fin n)) {i : ℕ}
    (hi : i < R n) (hv : value C U i = false) :
    Block U (fun S => value C S i = true) 2 := by
  classical
  by_cases hp : i < n.choose 2
  · have hnu : ¬ present U i := by
      intro ht
      have hh := (value_positive C U hp).2 ht
      rw [hv] at hh
      contradiction
    by_cases he : ∃ a b : Fin n,
        (a : ℕ) < (b : ℕ) ∧ edgeIndex a b = i
    · obtain ⟨a, b, hab, hei⟩ := he
      have hs (S : Finset (Fin n)) (h : present S i) :
          a ∈ S ∧ b ∈ S := by
        obtain ⟨c, hc, d, hd, hcd, hed⟩ := h
        obtain ⟨hca, hdb⟩ :=
          edgeIndex_injective hcd hab (hed.trans hei.symm)
        exact ⟨hca ▸ hc, hdb ▸ hd⟩
      have hchoose : ∃ c : Fin n,
          c ∉ U ∧ ∀ S, present S i → c ∈ S := by
        by_cases ha : a ∈ U
        · have hb : b ∉ U := by
            intro hb
            exact hnu ⟨a, ha, b, hb, hab, hei⟩
          exact ⟨b, hb, fun S h => (hs S h).2⟩
        · exact ⟨a, ha, fun S h => (hs S h).1⟩
      obtain ⟨c, hcu, hcs⟩ := hchoose
      refine ⟨{c}, by simp, ?_, ?_⟩
      · intro d hd
        have hdc : d = c := Finset.mem_singleton.mp hd
        subst d
        exact hcu
      · intro S hUS ht
        exact ⟨c, by simp, hcs S ((value_positive C S hp).1 ht)⟩
    · apply block_empty
      intro S hUS ht
      obtain ⟨a, ha, b, hb, hab, hei⟩ :=
        (value_positive C S hp).1 ht
      exact he ⟨a, b, hab, hei⟩
  · have hm : n.choose 2 ≤ i := by omega
    have hpu : present U (i - n.choose 2) := by
      by_contra hn
      have ht := (value_negative C U hm hi).2 hn
      rw [hv] at ht
      contradiction
    apply block_empty
    intro S hUS ht
    exact (value_negative C S hm hi).1 ht
      (present_mono hUS hpu)

private lemma input_small (C : Circuit) {n : ℕ}
    {S : Finset (Fin n)} {i : ℕ}
    (hi : i < R n) (hv : value C S i = true) :
    ∃ U : Finset (Fin n), U.card ≤ 2 ∧ value C U i = true := by
  classical
  by_cases hp : i < n.choose 2
  · obtain ⟨a, ha, b, hb, hab, he⟩ :=
      (value_positive C S hp).1 hv
    let U : Finset (Fin n) := {a, b}
    refine ⟨U, ?_, (value_positive C U hp).2 ?_⟩
    · by_cases h : a = b
      · simp [U, h]
      · simp [U, h]
    · exact ⟨a, by simp [U], b, by simp [U], hab, he⟩
  · have hm : n.choose 2 ≤ i := by omega
    refine ⟨∅, by simp, (value_negative C ∅ hm hi).2 ?_⟩
    simp [present]

private def Allowed (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or

private def WidthCondition (C : Circuit) (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (g : Gate),
    C.gates[j]? = some g → g.op = GateOp.or →
    R n + j ≠ C.output →
    g.inputs.length ≤ w ∧
      ∀ i ∈ g.inputs, R n ≤ i → i < R n + j →
        ∀ h : Gate, C.gates[i - R n]? = some h →
          h.op = GateOp.and

set_option maxHeartbeats 6000000 in
private lemma block_gates (C : Circuit) {n w : ℕ}
    (hw : 1 ≤ w) (hops : Allowed C)
    (hwidth : WidthCondition C n w)
    (U : Finset (Fin n)) :
    ∀ i, i < C.output → i < R n + C.size →
      value C U i = false →
      (dep C (R n) i ≤ 1 → Plain C (R n) i →
        Block U (fun S => value C S i = true) 2) ∧
      (dep C (R n) i ≤ 2 →
        Block U (fun S => value C S i = true) (2 * w)) ∧
      (dep C (R n) i ≤ 3 → Plain C (R n) i →
        Block U (fun S => value C S i = true) (2 * w)) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hio hiv hv
    by_cases hir : i < R n
    · have hb := input_block C U hir hv
      have hb' : Block U (fun S => value C S i = true) (2 * w) :=
        block_imp hb (by omega) (fun _ h => h)
      exact ⟨fun _ _ => hb, fun _ => hb', fun _ _ => hb'⟩
    · obtain ⟨j, g, hei, hg⟩ :=
        gate_at C (R n) i (by omega) hiv
      have hp (a : ℕ) (ha : a ∈ g.inputs) (hlt : a < i) :
          dep C (R n) a < dep C (R n) i := by
        rw [hei]
        exact depth_predecessor C (R n)
          (j := j) (a := a) hg ha (by omega)
      rcases hops g (lookup_some hg).2 with ho | ho
      · have heval (S : Finset (Fin n)) :
            value C S i = true ↔
              ∀ a ∈ g.inputs, readWire C S i a = true := by
          rw [hei]
          exact and_gate C S hg ho
        have hf : ∃ a ∈ g.inputs, readWire C U i a = false := by
          by_contra hn
          have ht : ∀ a ∈ g.inputs, readWire C U i a = true := by
            intro a ha
            cases he : readWire C U i a with
            | false => exact (hn ⟨a, ha, he⟩).elim
            | true => rfl
          have ht' := (heval U).2 ht
          rw [hv] at ht'
          contradiction
        obtain ⟨a, ha, hfa⟩ := hf
        by_cases hlt : a < i
        · have hva : value C U a = false := by
            simpa [readWire, hlt] using hfa
          have hda := hp a ha hlt
          have hao : a < C.output := by omega
          have hav : a < R n + C.size := by omega
          have hrec := ih a hlt hao hav hva
          have himp (S : Finset (Fin n)) (ht : value C S i = true) :
              value C S a = true := by
            have hh := (heval S).1 ht a ha
            simpa [readWire, hlt] using hh
          have hb1 (hd : dep C (R n) i ≤ 1) :
              Block U (fun S => value C S i = true) 2 := by
            have hzero : dep C (R n) a = 0 := by omega
            have hain : a < R n :=
              depth_zero_input C (R n) a hav hzero
            exact block_imp (input_block C U hain hva) le_rfl himp
          have hb3 (hd : dep C (R n) i ≤ 3) :
              Block U (fun S => value C S i = true) (2 * w) := by
            exact block_imp (hrec.2.1 (by omega)) le_rfl himp
          exact ⟨fun hd _ => hb1 hd,
            fun hd => hb3 (by omega), fun hd _ => hb3 hd⟩
        · have hn (S : Finset (Fin n)) :
              ¬ value C S i = true := by
            intro ht
            have hh := (heval S).1 ht a ha
            simp [readWire, hlt] at hh
          exact ⟨fun _ _ => block_empty (fun S _ => hn S),
            fun _ => block_empty (fun S _ => hn S),
            fun _ _ => block_empty (fun S _ => hn S)⟩
      · have hnp : ¬ Plain C (R n) i := by
          intro h
          have hh := h j g hei hg
          rw [ho] at hh
          contradiction
        refine ⟨fun _ h => (hnp h).elim, ?_,
          fun _ h => (hnp h).elim⟩
        intro hd
        have heval (S : Finset (Fin n)) :
            value C S i = true ↔
              ∃ a ∈ g.inputs, readWire C S i a = true := by
          rw [hei]
          exact or_gate C S hg ho
        have hfa (a : ℕ) (ha : a ∈ g.inputs) :
            readWire C U i a = false := by
          cases he : readWire C U i a with
          | false => rfl
          | true =>
            have hh := (heval U).2 ⟨a, ha, he⟩
            rw [hv] at hh
            contradiction
        have hneq : R n + j ≠ C.output := by omega
        have hwd := hwidth j g hg ho hneq
        have hblocks : ∀ a ∈ g.inputs,
            Block U (fun S => readWire C S i a = true) 2 := by
          intro a ha
          by_cases hlt : a < i
          · have hva : value C U a = false := by
              simpa [readWire, hlt] using hfa a ha
            have hda := hp a ha hlt
            have hb : Block U (fun S => value C S a = true) 2 := by
              by_cases hain : a < R n
              · exact input_block C U hain hva
              · have har : R n ≤ a := by omega
                have haj : a < R n + j := by omega
                have hplain : Plain C (R n) a := by
                  intro t b ht hb
                  have hte : a - R n = t := by omega
                  have hlookup : C.gates[a - R n]? = some b := by
                    rw [hte]
                    exact hb
                  exact hwd.2 a ha har haj b hlookup
                have hao : a < C.output := by omega
                have hav : a < R n + C.size := by omega
                have hrec := ih a hlt hao hav hva
                exact hrec.1 (by omega) hplain
            exact block_imp hb le_rfl
              (fun S ht => by simpa [readWire, hlt] using ht)
          · apply block_empty
            intro S hUS ht
            simp [readWire, hlt] at ht
        have hb := block_list U g.inputs
          (fun a S => readWire C S i a = true) 2 hblocks
        have hlen : g.inputs.length * 2 ≤ 2 * w := by
          have := hwd.1
          omega
        exact block_imp hb hlen (fun S ht => (heval S).1 ht)

private lemma union_bound {α β : Type} [DecidableEq β]
    (B : Finset α) (F : α → Finset β) (q : ℕ)
    (h : ∀ a ∈ B, (F a).card ≤ q) :
    (B.biUnion F).card ≤ B.card * q := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have hrest := ih
      (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hfirst := h a (by simp)
    have hc : (insert a B).card = B.card + 1 := by
      simp [ha]
    rw [Finset.biUnion_insert]
    calc
      _ ≤ (F a).card + (B.biUnion F).card :=
        Finset.card_union_le _ _
      _ ≤ q + B.card * q := Nat.add_le_add hfirst hrest
      _ = (insert a B).card * q := by
        rw [hc, Nat.add_mul]
        simp [Nat.add_comm]

private noncomputable def family {α : Type} [Fintype α]
    (P : Finset α → Prop) (k : ℕ) (U : Finset α) :
    Finset (Finset α) := by
  classical
  exact ((Finset.univ : Finset α).powersetCard k).filter
    (fun S => U ⊆ S ∧ P S)

private lemma mem_family {α : Type} [Fintype α]
    (P : Finset α → Prop) (k : ℕ) (U S : Finset α) :
    S ∈ family P k U ↔ S.card = k ∧ U ⊆ S ∧ P S := by
  classical
  simp [family, Finset.mem_powersetCard]

set_option maxHeartbeats 4000000 in
private lemma family_count {α : Type} [Fintype α]
    (P : Finset α → Prop) (k q : ℕ)
    (h : ∀ U : Finset α, U.card < k → Block U P q) :
    ∀ U : Finset α, U.card ≤ k →
      (family P k U).card ≤ q ^ (k - U.card) := by
  classical
  have aux : ∀ d : ℕ, ∀ U : Finset α,
      U.card ≤ k → k - U.card = d →
      (family P k U).card ≤ q ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro U hU hd
      by_cases hz : d = 0
      · have hUk : U.card = k := by omega
        have hs : family P k U ⊆ {U} := by
          intro S hS
          obtain ⟨hc, hsub, hp⟩ := (mem_family P k U S).1 hS
          have he : U = S :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          subst S
          simp
        have hc := Finset.card_le_card hs
        simpa [hz] using hc
      · have hlt : U.card < k := by omega
        obtain ⟨B, hB, hBU, hcover⟩ := h U hlt
        let F : α → Finset (Finset α) :=
          fun b => family P k (insert b U)
        have hsub : family P k U ⊆ B.biUnion F := by
          intro S hS
          obtain ⟨hc, hUS, hPS⟩ := (mem_family P k U S).1 hS
          obtain ⟨b, hb, hbS⟩ := hcover S hUS hPS
          apply Finset.mem_biUnion.mpr
          refine ⟨b, hb, (mem_family P k (insert b U) S).2 ?_⟩
          refine ⟨hc, ?_, hPS⟩
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hbS
          · exact hUS ha
        have hF : ∀ b ∈ B, (F b).card ≤ q ^ (d - 1) := by
          intro b hb
          have hc : (insert b U).card = U.card + 1 := by
            simp [hBU b hb]
          change (family P k (insert b U)).card ≤ q ^ (d - 1)
          have hpred : d - 1 < d := by omega
          have hcard : (insert b U).card ≤ k := by omega
          have hdiff : k - (insert b U).card = d - 1 := by omega
          exact ih (d - 1) hpred (insert b U) hcard hdiff
        calc
          _ ≤ (B.biUnion F).card := Finset.card_le_card hsub
          _ ≤ B.card * q ^ (d - 1) := union_bound B F _ hF
          _ ≤ q * q ^ (d - 1) := Nat.mul_le_mul_right _ hB
          _ = q ^ d := by
            have he : d - 1 + 1 = d := by omega
            calc
              _ = q ^ (d - 1 + 1) := by rw [pow_succ']
              _ = _ := by rw [he]
  intro U hU
  exact aux (k - U.card) U hU rfl

private def Good (C : Circuit) (n : ℕ)
    (j : Fin C.gates.length) : Prop :=
  R n + j.val < C.output ∧
  dep C (R n) (R n + j.val) ≤ 3 ∧
  Plain C (R n) (R n + j.val) ∧
  ∀ U : Finset (Fin n), value C U (R n + j.val) = true →
    value C U C.output = true

set_option maxHeartbeats 5000000 in
private lemma select_gate (C : Circuit) {n w : ℕ}
    (hops : Allowed C) (hwidth : WidthCondition C n w)
    (hd : dep C (R n) C.output ≤ 4)
    (hout : R n ≤ C.output)
    (gout : Gate)
    (hgout : C.gates[C.output - R n]? = some gout)
    (hop : gout.op = GateOp.or)
    (hsmall : ∀ U : Finset (Fin n), U.card ≤ 2 →
      value C U C.output = false)
    (S : Finset (Fin n)) (hs : value C S C.output = true) :
    ∃ j : Fin C.gates.length, Good C n j ∧
      value C S (R n + j.val) = true := by
  let j := C.output - R n
  have hidx : C.output = R n + j := by
    dsimp [j]
    omega
  have hjout : C.gates[j]? = some gout := hgout
  have hvalid : C.output < R n + C.size := by
    have hj : j < C.gates.length := (lookup_some hjout).1
    unfold Circuit.size
    omega
  have heval (U : Finset (Fin n)) :
      value C U C.output = true ↔
        ∃ a ∈ gout.inputs, readWire C U C.output a = true := by
    rw [hidx]
    exact or_gate C U hjout hop
  obtain ⟨a, ha, hat⟩ := (heval S).1 hs
  have hao : a < C.output := by
    by_contra hn
    simp [readWire, hn] at hat
  have hva : value C S a = true := by
    simpa [readWire, hao] using hat
  have hda : dep C (R n) a < dep C (R n) C.output := by
    rw [hidx]
    exact depth_predecessor C (R n)
      (j := j) (a := a) hjout ha (by omega)
  have hsa (U : Finset (Fin n)) (hu : value C U a = true) :
      value C U C.output = true :=
    (heval U).2 ⟨a, ha, by simp [readWire, hao, hu]⟩
  have no_input (b : ℕ) (hb : b < R n)
      (hv : value C S b = true)
      (hS : ∀ U : Finset (Fin n), value C U b = true →
        value C U C.output = true) : False := by
    obtain ⟨U, hU, hvU⟩ := input_small C hb hv
    have ht := hS U hvU
    rw [hsmall U hU] at ht
    contradiction
  have pack (b : ℕ) (hbo : b < C.output)
      (hbd : dep C (R n) b ≤ 3)
      (hbr : R n ≤ b) (hbp : Plain C (R n) b)
      (hv : value C S b = true)
      (hS : ∀ U : Finset (Fin n), value C U b = true →
        value C U C.output = true) :
      ∃ t : Fin C.gates.length, Good C n t ∧
        value C S (R n + t.val) = true := by
    have hbvalid : b < R n + C.size := by omega
    obtain ⟨t, g, he, hg⟩ :=
      gate_at C (R n) b hbr hbvalid
    let t' : Fin C.gates.length := ⟨t, (lookup_some hg).1⟩
    refine ⟨t', ?_, ?_⟩
    · change R n + t < C.output ∧
        dep C (R n) (R n + t) ≤ 3 ∧
        Plain C (R n) (R n + t) ∧
        ∀ U : Finset (Fin n), value C U (R n + t) = true →
          value C U C.output = true
      rw [← he]
      exact ⟨hbo, hbd, hbp, hS⟩
    · change value C S (R n + t) = true
      rw [← he]
      exact hv
  by_cases har : a < R n
  · exact (no_input a har hva hsa).elim
  · have har' : R n ≤ a := by omega
    have havalid : a < R n + C.size := by omega
    obtain ⟨t, g, hea, hg⟩ :=
      gate_at C (R n) a har' havalid
    rcases hops g (lookup_some hg).2 with ho | ho
    · have hplain : Plain C (R n) a :=
        plain_of_and (r := R n) (i := a) (j := t) hea hg ho
      exact pack a hao (by omega) har' hplain hva hsa
    · have heval' (U : Finset (Fin n)) :
          value C U a = true ↔
            ∃ b ∈ g.inputs, readWire C U a b = true := by
        rw [hea]
        exact or_gate C U hg ho
      obtain ⟨b, hb, hbt⟩ := (heval' S).1 hva
      have hba : b < a := by
        by_contra hn
        simp [readWire, hn] at hbt
      have hvb : value C S b = true := by
        simpa [readWire, hba] using hbt
      have hdb : dep C (R n) b < dep C (R n) a := by
        rw [hea]
        exact depth_predecessor C (R n)
          (j := t) (a := b) hg hb (by omega)
      have hsb (U : Finset (Fin n)) (hu : value C U b = true) :
          value C U C.output = true :=
        hsa U ((heval' U).2
          ⟨b, hb, by simp [readWire, hba, hu]⟩)
      by_cases hbr : b < R n
      · exact (no_input b hbr hvb hsb).elim
      · have hneq : R n + t ≠ C.output := by omega
        have hbr' : R n ≤ b := by omega
        have hbt' : b < R n + t := by omega
        have hwg := (hwidth t g hg ho hneq).2
        have hbp : Plain C (R n) b := by
          intro t' g' ht' hg'
          have he : b - R n = t' := by omega
          have hh : C.gates[b - R n]? = some g' := by
            rw [he]
            exact hg'
          exact hwg b hb hbr' hbt' g' hh
        exact pack b (by omega) (by omega) hbr'
          hbp hvb hsb

set_option maxHeartbeats 6000000 in
private lemma main_bound (n k w : ℕ) (C : Circuit)
    (hw : 1 ≤ w) (hk : 3 ≤ k) (_hkn : k ≤ n)
    (hops : Allowed C)
    (hdepth : C.depth (R n) ≤ 4)
    (hout : R n ≤ C.output ∧
      ∃ g : Gate, C.gates[C.output - R n]? = some g ∧
        g.op = GateOp.or)
    (hwidth : WidthCondition C n w)
    (hcorrect : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧
          ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            x.getD (j.val * (j.val - 1) / 2 + i.val) false = true)) :
    n.choose k ≤ C.size * (2 * w) ^ k := by
  classical
  have hcanon (U : Finset (Fin n)) :
      value C U C.output = true ↔
        ∃ T : Finset (Fin n), T.card = k ∧
          ∀ a ∈ T, ∀ b ∈ T, (a : ℕ) < (b : ℕ) →
            (bits U).getD (edgeIndex a b) false = true :=
    hcorrect (bits U) (bits_length U)
  have hno (U : Finset (Fin n)) (hU : U.card < k) :
      value C U C.output = false := by
    cases hv : value C U C.output with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨T, hT, hclique⟩ := (hcanon U).1 hv
      have hTU : T ⊆ U := by
        intro a ha
        have hex : ∃ b ∈ T, b ≠ a := by
          by_contra hn
          have ht : T ⊆ {a} := by
            intro b hb
            by_cases hba : b = a
            · simp [hba]
            · exact (hn ⟨b, hb, hba⟩).elim
          have hc := Finset.card_le_card ht
          simp at hc
          omega
        obtain ⟨b, hb, hba⟩ := hex
        have hne : (a : ℕ) ≠ (b : ℕ) := by
          intro he
          exact hba (Fin.ext he.symm)
        rcases lt_or_gt_of_ne hne with hab | hba'
        · exact ((bits_edge U hab).1
            (hclique a ha b hb hab)).1
        · exact ((bits_edge U hba').1
            (hclique b hb a ha hba')).2
      have hc := Finset.card_le_card hTU
      omega
  have hyes (S : Finset (Fin n)) (hc : S.card = k) :
      value C S C.output = true := by
    apply (hcanon S).2
    refine ⟨S, hc, ?_⟩
    intro a ha b hb hab
    exact (bits_edge S hab).2 ⟨ha, hb⟩
  obtain ⟨ho, g, hg, hop⟩ := hout
  have hd : dep C (R n) C.output ≤ 4 := hdepth
  have hsmall (U : Finset (Fin n)) (hc : U.card ≤ 2) :
      value C U C.output = false :=
    hno U (by omega)
  let J : Finset (Fin C.gates.length) :=
    Finset.univ.filter (Good C n)
  let F : Fin C.gates.length → Finset (Finset (Fin n)) :=
    fun j => family
      (fun S => value C S (R n + j.val) = true) k ∅
  have hF : ∀ j ∈ J, (F j).card ≤ (2 * w) ^ k := by
    intro j hj
    have hjg : Good C n j := (Finset.mem_filter.mp hj).2
    obtain ⟨hjo, hjd, hjp, hjs⟩ := hjg
    have hblocks : ∀ U : Finset (Fin n), U.card < k →
        Block U (fun S => value C S (R n + j.val) = true)
          (2 * w) := by
      intro U hU
      have hv : value C U (R n + j.val) = false := by
        cases hh : value C U (R n + j.val) with
        | false => rfl
        | true =>
          have ht := hjs U hh
          rw [hno U hU] at ht
          contradiction
      have hjvalid : R n + j.val < R n + C.size := by
        unfold Circuit.size
        exact Nat.add_lt_add_left j.isLt _
      exact (block_gates C hw hops hwidth U
        (R n + j.val) hjo hjvalid hv).2.2 hjd hjp
    have hc := family_count
      (fun S : Finset (Fin n) => value C S (R n + j.val) = true)
      k (2 * w) hblocks (∅ : Finset (Fin n)) (by simp)
    simpa [F] using hc
  have hcover :
      (Finset.univ : Finset (Fin n)).powersetCard k ⊆
        J.biUnion F := by
    intro S hS
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨j, hjg, hjv⟩ :=
      select_gate C hops hwidth hd ho g hg hop hsmall S (hyes S hc)
    have hj : j ∈ J := by simp [J, hjg]
    apply Finset.mem_biUnion.mpr
    refine ⟨j, hj, ?_⟩
    exact (mem_family _ k ∅ S).2
      ⟨hc, Finset.empty_subset _, hjv⟩
  have hJ : J.card ≤ C.size := by
    have hh := Finset.card_le_card
      (show J ⊆ Finset.univ from Finset.subset_univ _)
    simpa [Circuit.size] using hh
  calc
    n.choose k =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      simp [Finset.card_powersetCard]
    _ ≤ (J.biUnion F).card := Finset.card_le_card hcover
    _ ≤ J.card * (2 * w) ^ k := union_bound J F _ hF
    _ ≤ C.size * (2 * w) ^ k := Nat.mul_le_mul_right _ hJ

end PEqualNP.Outside.L_clb_765

open PEqualNP.Outside.L_clb_765

theorem PEqualNP.Outside.L_clb_765 : (
  ∀ (n k w : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ w → 3 ≤ k → k ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ 4 →
    (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.or →
      2 * n.choose 2 + j ≠ C.output →
      g.inputs.length ≤ w ∧
        ∀ i ∈ g.inputs, 2 * n.choose 2 ≤ i → i < 2 * n.choose 2 + j →
          ∀ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - 2 * n.choose 2]? = some h → h.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    n.choose k ≤ C.size * (2 * w) ^ k
  ) := by
  intro n k w C hw hk hkn hops hd hout hwidth hcorrect
  exact main_bound n k w C hw hk hkn hops hd hout hwidth hcorrect
