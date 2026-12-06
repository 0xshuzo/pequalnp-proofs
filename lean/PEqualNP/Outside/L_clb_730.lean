import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_730_aux

private lemma pow_two_bound (a h : ℕ) : h ^ (2 * a) + 1 ≤ 2 ^ (2 * a * h + 1) := by
  have h1 : h ≤ 2 ^ h := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : h ^ (2 * a) ≤ (2 ^ h) ^ (2 * a) := Nat.pow_le_pow_left h1 (2 * a)
  rw [← Nat.pow_mul, Nat.mul_comm h (2 * a)] at h2
  have h3 : 1 ≤ 2 ^ (2 * a * h) := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ, Nat.mul_two]
  omega

private abbrev Vec (a h : ℕ) := Fin a → Fin h

private inductive Node (a h j : ℕ) : Type
  | apex
  | A (r : Fin a) (d : Fin h)
  | B (r : Fin a) (d : Fin h)
  | U (p : Vec a h)
  | V (q : Vec a h)
  | J (t : Fin j)
  deriving DecidableEq

private def nodeToSum (a h j : ℕ) :
    Node a h j ≃ Unit ⊕ (Fin a × Fin h) ⊕ (Fin a × Fin h) ⊕ Vec a h ⊕ Vec a h ⊕ Fin j where
  toFun
    | .apex => Sum.inl ()
    | .A r d => Sum.inr (Sum.inl (r, d))
    | .B r d => Sum.inr (Sum.inr (Sum.inl (r, d)))
    | .U p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | .V q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | .J t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))
  invFun
    | Sum.inl () => .apex
    | Sum.inr (Sum.inl (r, d)) => .A r d
    | Sum.inr (Sum.inr (Sum.inl (r, d))) => .B r d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => .U p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .V q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) => .J t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨r, d⟩ | ⟨r, d⟩ | p | q | t <;> rfl

private noncomputable def fintypeNode (a h j : ℕ) : Fintype (Node a h j) :=
  Fintype.ofEquiv _ (nodeToSum a h j).symm

private lemma card_node (a h j : ℕ) :
    @Fintype.card (Node a h j) (fintypeNode a h j) = 1 + 2 * a * h + 2 * h ^ a + j := by
  letI : Fintype (Node a h j) := fintypeNode a h j
  rw [Fintype.card_congr (nodeToSum a h j)]
  simp [Vec]
  ring

private noncomputable def nodeEquiv (a h j : ℕ) :
    Node a h j ≃ Fin (1 + 2 * a * h + 2 * h ^ a + j) :=
  @Fintype.equivFinOfCardEq (Node a h j) (fintypeNode a h j) _ (card_node a h j)

private def adjNode {a h j : ℕ} (H : Vec a h × Vec a h → Bool) (p q : Vec a h) :
    Node a h j → Node a h j → Bool
  | .apex, .apex => false
  | .apex, .A r d => decide (p r = d)
  | .apex, .B r d => decide (q r = d)
  | .apex, .U _ => true
  | .apex, .V _ => true
  | .apex, .J _ => true
  | .A r d, .apex => decide (p r = d)
  | .A r1 _, .A r2 _ => decide (r1 ≠ r2)
  | .A _ _, .B _ _ => true
  | .A r d, .U p' => decide (p' r = d)
  | .A _ _, .V _ => true
  | .A _ _, .J _ => true
  | .B r d, .apex => decide (q r = d)
  | .B _ _, .A _ _ => true
  | .B r1 _, .B r2 _ => decide (r1 ≠ r2)
  | .B _ _, .U _ => true
  | .B r d, .V q' => decide (q' r = d)
  | .B _ _, .J _ => true
  | .U _, .apex => true
  | .U p', .A r d => decide (p' r = d)
  | .U _, .B _ _ => true
  | .U _, .U _ => false
  | .U p', .V q' => H (p', q')
  | .U _, .J _ => true
  | .V _, .apex => true
  | .V _, .A _ _ => true
  | .V q', .B r d => decide (q' r = d)
  | .V q', .U p' => H (p', q')
  | .V _, .V _ => false
  | .V _, .J _ => true
  | .J _, .apex => true
  | .J _, .A _ _ => true
  | .J _, .B _ _ => true
  | .J _, .U _ => true
  | .J _, .V _ => true
  | .J t1, .J t2 => decide (t1 ≠ t2)

private lemma adjNode_symm {a h j : ℕ} (H : Vec a h × Vec a h → Bool) (p q : Vec a h)
    (x y : Node a h j) : adjNode H p q x y = adjNode H p q y x := by
  cases x <;> cases y <;> simp [adjNode, ne_comm]

private def isPQPair {a h j : ℕ} : Node a h j → Node a h j → Bool
  | .apex, .A _ _ => true
  | .apex, .B _ _ => true
  | .A _ _, .apex => true
  | .B _ _, .apex => true
  | _, _ => false

private lemma adjNode_eq_of_isPQ {a h j : ℕ} (H1 H2 : Vec a h × Vec a h → Bool) (p q : Vec a h)
    (x y : Node a h j) (hxy : isPQPair x y = true) :
    adjNode H1 p q x y = adjNode H2 p q x y := by
  cases x <;> cases y <;> simp_all [isPQPair, adjNode]

private lemma adjNode_eq_of_not_isPQ {a h j : ℕ} (H : Vec a h × Vec a h → Bool)
    (p1 q1 p2 q2 : Vec a h) (x y : Node a h j) (hxy : isPQPair x y = false) :
    adjNode H p1 q1 x y = adjNode H p2 q2 x y := by
  cases x <;> cases y <;> simp_all [isPQPair, adjNode]

private def nodeColor {a h j : ℕ} : Node a h j → Fin (2 * a + 3 + j)
  | .apex => ⟨0, by omega⟩
  | .A r _ => ⟨1 + r.val, by omega⟩
  | .B r _ => ⟨1 + a + r.val, by omega⟩
  | .U _ => ⟨1 + 2 * a, by omega⟩
  | .V _ => ⟨2 + 2 * a, by omega⟩
  | .J t => ⟨3 + 2 * a + t.val, by omega⟩

private lemma adjNode_false_of_same_color {a h j : ℕ} (H : Vec a h × Vec a h → Bool)
    (p q : Vec a h) (x y : Node a h j) (hc : nodeColor x = nodeColor y) :
    adjNode H p q x y = false := by
  cases x <;> cases y <;> simp [nodeColor, adjNode] at hc ⊢
  all_goals omega

private noncomputable def graphVec (a h j n : ℕ)
    (H : Vec a h × Vec a h → Bool) (p q : Vec a h) (i : Fin (n * n)) : Bool :=
  let N := 1 + 2 * a * h + 2 * h ^ a + j
  let u := i.val / n
  let v := i.val % n
  if hu : u < N then
    if hv : v < N then
      if u < v then adjNode H p q ((nodeEquiv a h j).symm ⟨u, hu⟩) ((nodeEquiv a h j).symm ⟨v, hv⟩)
      else false
    else false
  else false

private noncomputable def isPQIdx (a h j n : ℕ) (i : Fin (n * n)) : Bool :=
  let N := 1 + 2 * a * h + 2 * h ^ a + j
  let u := i.val / n
  let v := i.val % n
  if hu : u < N then
    if hv : v < N then
      if u < v then isPQPair ((nodeEquiv a h j).symm ⟨u, hu⟩) ((nodeEquiv a h j).symm ⟨v, hv⟩)
      else false
    else false
  else false

private lemma graphVec_getD (a h j n : ℕ) (H : Vec a h × Vec a h → Bool)
    (p q : Vec a h) (u v : Fin n) (huv : u < v) :
    (List.ofFn (graphVec a h j n H p q)).getD (u.val * n + v.val) false =
      if hu : u.val < 1 + 2 * a * h + 2 * h ^ a + j then
        if hv : v.val < 1 + 2 * a * h + 2 * h ^ a + j then
          adjNode H p q ((nodeEquiv a h j).symm ⟨u.val, hu⟩) ((nodeEquiv a h j).symm ⟨v.val, hv⟩)
        else false
      else false := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hidx : u.val * n + v.val < n * n := by
    calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt)
  rw [List.getD_eq_getElem _ _ (by simp [hidx])]
  simp only [List.getElem_ofFn, graphVec]
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hdiv, hmod]
  have hlt : u.val < v.val := huv
  simp [hlt]

private lemma clique_iff_H (a h j n : ℕ) (hn : 1 + 2 * a * h + 2 * h ^ a + j ≤ n)
    (H : Vec a h × Vec a h → Bool) (p q : Vec a h) :
    (∃ S : Finset (Fin n), S.card = 2 * a + 3 + j ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      (List.ofFn (graphVec a h j n H p q)).getD (u.val * n + v.val) false = true) ↔
    H (p, q) = true := by
  let N := 1 + 2 * a * h + 2 * h ^ a + j
  constructor
  · rintro ⟨S, hcard, hclq⟩
    have hltN : ∀ u ∈ S, u.val < N := by
      intro u hu
      by_contra hge
      have hcard2 : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp hcard2 with ⟨x, hx, y, hy, hxy⟩
      have hother : ∃ w ∈ S, w ≠ u := by
        by_cases hxu : x = u
        · exact ⟨y, hy, by rw [← hxu]; exact hxy.symm⟩
        · exact ⟨x, hx, hxu⟩
      rcases hother with ⟨w, hw, hwu⟩
      rcases lt_or_gt_of_ne hwu with hlt | hlt
      · have he := hclq w hw u hu hlt
        rw [graphVec_getD a h j n H p q w u hlt] at he
        simp [N, hge] at he
      · have he := hclq u hu w hw hlt
        rw [graphVec_getD a h j n H p q u w hlt] at he
        simp [N, hge] at he
    let toNode : (u : Fin n) → u.val < N → Node a h j :=
      fun u hu => (nodeEquiv a h j).symm ⟨u.val, hu⟩
    let T : Finset (Node a h j) := S.attach.image (fun x => toNode x.1 (hltN x.1 x.2))
    have hT_card : T.card = 2 * a + 3 + j := by
      rw [Finset.card_image_of_injective]
      · simpa using hcard
      · intro x y hxy
        have h1 : (⟨x.1.val, hltN x.1 x.2⟩ : Fin N) = ⟨y.1.val, hltN y.1 y.2⟩ :=
          (nodeEquiv a h j).symm.injective hxy
        exact Subtype.ext (Fin.ext (by simpa using congrArg (fun z : Fin N => z.val) h1))
    have hT_adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → adjNode H p q x y = true := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨⟨u, hu⟩, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨⟨v, hv⟩, _, rfl⟩
      have huv_ne : u ≠ v := by
        intro heq; subst heq; exact hxy rfl
      rcases lt_or_gt_of_ne huv_ne with hlt | hlt
      · have he := hclq u hu v hv hlt
        rw [graphVec_getD a h j n H p q u v hlt] at he
        simpa [toNode, N, hltN u hu, hltN v hv] using he
      · have he := hclq v hv u hu hlt
        rw [graphVec_getD a h j n H p q v u hlt] at he
        have he' : adjNode H p q (toNode v (hltN v hv)) (toNode u (hltN u hu)) = true := by
          simpa [toNode, N, hltN u hu, hltN v hv] using he
        rwa [adjNode_symm] at he'
    have hcol_inj : Set.InjOn (nodeColor (a := a) (h := h) (j := j)) T := by
      intro x hx y hy hcol
      by_contra hne
      have h1 := hT_adj x hx y hy hne
      have h2 := adjNode_false_of_same_color H p q x y hcol
      rw [h2] at h1
      exact Bool.false_ne_true h1
    have himg_card : (T.image nodeColor).card = 2 * a + 3 + j := by
      rw [Finset.card_image_of_injOn hcol_inj, hT_card]
    have himg_univ : T.image nodeColor = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using himg_card)
    have hex_col : ∀ c : Fin (2 * a + 3 + j), ∃ x ∈ T, nodeColor x = c := by
      intro c
      have hc : c ∈ T.image nodeColor := by rw [himg_univ]; exact Finset.mem_univ c
      exact Finset.mem_image.mp hc

    rcases hex_col ⟨0, by omega⟩ with ⟨x0, hx0T, hx0c⟩
    have hx0 : x0 = .apex := by
      cases x0 <;> simp [nodeColor] at hx0c
      all_goals try rfl
      all_goals omega
    subst hx0

    rcases hex_col ⟨1 + 2 * a, by omega⟩ with ⟨xU, hxUT, hxUc⟩
    have hxU : ∃ p', xU = .U p' := by
      cases xU with
      | U p' => exact ⟨p', rfl⟩
      | apex => simp [nodeColor] at hxUc
      | A r _ => simp [nodeColor] at hxUc; omega
      | B r _ => simp [nodeColor] at hxUc; omega
      | V _ => simp [nodeColor] at hxUc
      | J t => simp [nodeColor] at hxUc; omega
    rcases hxU with ⟨p', rfl⟩

    rcases hex_col ⟨2 + 2 * a, by omega⟩ with ⟨xV, hxVT, hxVc⟩
    have hxV : ∃ q', xV = .V q' := by
      cases xV with
      | V q' => exact ⟨q', rfl⟩
      | apex => simp [nodeColor] at hxVc
      | A r _ => simp [nodeColor] at hxVc; omega
      | B r _ => simp [nodeColor] at hxVc; omega
      | U _ => simp [nodeColor] at hxVc
      | J t => simp [nodeColor] at hxVc; omega
    rcases hxV with ⟨q', rfl⟩
    have hp_eq : p' = p := by
      funext r
      rcases hex_col ⟨1 + r.val, by omega⟩ with ⟨xA, hxAT, hxAc⟩
      have hxA : ∃ d, xA = .A r d := by
        cases xA with
        | A r' d =>
          simp [nodeColor] at hxAc
          have hr' : r' = r := Fin.ext hxAc
          exact ⟨d, by rw [hr']⟩
        | apex => simp [nodeColor] at hxAc
        | B r' _ => simp [nodeColor] at hxAc; omega
        | U _ => simp [nodeColor] at hxAc; omega
        | V _ => simp [nodeColor] at hxAc; omega
        | J t => simp [nodeColor] at hxAc; omega
      rcases hxA with ⟨d, rfl⟩
      have h1 := hT_adj .apex hx0T (.A r d) hxAT (by simp)
      have h2 := hT_adj (.A r d) hxAT (.U p') hxUT (by simp)
      simp [adjNode] at h1 h2
      exact h2.trans h1.symm
    have hq_eq : q' = q := by
      funext r
      rcases hex_col ⟨1 + a + r.val, by omega⟩ with ⟨xB, hxBT, hxBc⟩
      have hxB : ∃ d, xB = .B r d := by
        cases xB with
        | B r' d =>
          simp [nodeColor] at hxBc
          have hr' : r' = r := Fin.ext hxBc
          exact ⟨d, by rw [hr']⟩
        | apex => simp [nodeColor] at hxBc
        | A r' _ => simp [nodeColor] at hxBc; omega
        | U _ => simp [nodeColor] at hxBc; omega
        | V _ => simp [nodeColor] at hxBc; omega
        | J t => simp [nodeColor] at hxBc; omega
      rcases hxB with ⟨d, rfl⟩
      have h1 := hT_adj .apex hx0T (.B r d) hxBT (by simp)
      have h2 := hT_adj (.B r d) hxBT (.V q') hxVT (by simp)
      simp [adjNode] at h1 h2
      exact h2.trans h1.symm
    have hUV := hT_adj (.U p') hxUT (.V q') hxVT (by simp)
    simp only [adjNode] at hUV
    rwa [hp_eq, hq_eq] at hUV
  · intro hH
    let pickNode : Fin (2 * a + 3 + j) → Node a h j := fun c =>
      if h0 : c.val = 0 then .apex
      else if h1 : c.val < 1 + a then .A ⟨c.val - 1, by omega⟩ (p ⟨c.val - 1, by omega⟩)
      else if h2 : c.val < 1 + 2 * a then .B ⟨c.val - (1 + a), by omega⟩ (q ⟨c.val - (1 + a), by omega⟩)
      else if h3 : c.val = 1 + 2 * a then .U p
      else if h4 : c.val = 2 + 2 * a then .V q
      else .J ⟨c.val - (3 + 2 * a), by omega⟩
    have hpick_col : ∀ c, nodeColor (pickNode c) = c := by
      intro c
      dsimp only [pickNode]
      split_ifs <;> apply Fin.ext <;> simp [nodeColor] <;> omega
    have hpick_inj : Function.Injective pickNode := by
      intro c1 c2 h12
      have := congrArg nodeColor h12
      rwa [hpick_col c1, hpick_col c2] at this
    have hpick_adj : ∀ c1 c2, c1 ≠ c2 → adjNode H p q (pickNode c1) (pickNode c2) = true := by
      intro c1 c2 hne
      dsimp only [pickNode]
      split_ifs <;> simp [adjNode, hH]
      all_goals
        first
        | (exfalso; apply hne; apply Fin.ext; omega)
        | (intro h; apply hne; apply Fin.ext; omega)
    let emb : Fin (2 * a + 3 + j) → Fin n := fun c =>
      ⟨(nodeEquiv a h j (pickNode c)).val, Nat.lt_of_lt_of_le (nodeEquiv a h j (pickNode c)).isLt hn⟩
    have hemb_inj : Function.Injective emb := by
      intro c1 c2 h12
      have h1 : nodeEquiv a h j (pickNode c1) = nodeEquiv a h j (pickNode c2) :=
        Fin.ext (by simpa [emb] using congrArg (fun z : Fin n => z.val) h12)
      exact hpick_inj ((nodeEquiv a h j).injective h1)
    refine ⟨Finset.univ.image emb, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hemb_inj]
      simp
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨c1, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨c2, _, rfl⟩
      have hcne : c1 ≠ c2 := by
        intro heq; subst heq; exact lt_irrefl _ huv
      rw [graphVec_getD a h j n H p q (emb c1) (emb c2) huv]
      have h1lt : (emb c1).val < 1 + 2 * a * h + 2 * h ^ a + j := (nodeEquiv a h j (pickNode c1)).isLt
      have h2lt : (emb c2).val < 1 + 2 * a * h + 2 * h ^ a + j := (nodeEquiv a h j (pickNode c2)).isLt
      simp only [h1lt, h2lt, ↓reduceDIte]
      have he1 : (⟨(emb c1).val, h1lt⟩ : Fin (1 + 2 * a * h + 2 * h ^ a + j)) = nodeEquiv a h j (pickNode c1) := Fin.ext rfl
      have he2 : (⟨(emb c2).val, h2lt⟩ : Fin (1 + 2 * a * h + 2 * h ^ a + j)) = nodeEquiv a h j (pickNode c2) := Fin.ext rfl
      rw [he1, he2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hpick_adj c1 c2 hcne

theorem main : ∀ (a h j n s : ℕ) (w : Fin s → Fin (n * n) → ℤ) (t : Fin s → ℤ) (top : Fin s → ℤ) (t0 : ℤ),
  1 + 2 * a * h + 2 * h ^ a + j ≤ n →
  (∀ x : Fin (n * n) → Bool,
    ((∃ S : Finset (Fin n), S.card = 2 * a + 3 + j ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      t0 ≤ ∑ l : Fin s, top l *
        (if t l ≤ ∑ i : Fin (n * n), w l i * (if x i = true then 1 else 0) then 1 else 0))) →
  h ^ (2 * a) ≤ s * (2 * a * h + 1) := by
  intro a h j n s w t top t0 hn hdec
  by_cases hh : h = 0 ∧ 0 < a
  · rcases hh with ⟨rfl, ha⟩
    rw [zero_pow (by omega : 2 * a ≠ 0)]
    exact Nat.zero_le _
  · have hne_vec : Nonempty (Vec a h) := by
      by_cases ha0 : a = 0
      · subst ha0; exact ⟨fun i => Fin.elim0 i⟩
      · have hhpos : 0 < h := by omega
        exact ⟨fun _ => ⟨0, hhpos⟩⟩
    obtain ⟨p0⟩ := hne_vec
    let H0 : Vec a h × Vec a h → Bool := fun _ => false
    let Cval : Fin s → (Vec a h × Vec a h → Bool) → ℤ := fun l H =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n * n) => isPQIdx a h j n i = false),
        w l i * (if graphVec a h j n H p0 p0 i = true then 1 else 0)
    let Dval : Fin s → Vec a h × Vec a h → ℤ := fun l pq =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n * n) => isPQIdx a h j n i = true),
        w l i * (if graphVec a h j n H0 pq.1 pq.2 i = true then 1 else 0)
    have hsplit : ∀ (l : Fin s) (H : Vec a h × Vec a h → Bool) (pq : Vec a h × Vec a h),
        (∑ i : Fin (n * n), w l i * (if graphVec a h j n H pq.1 pq.2 i = true then 1 else 0)) =
        Cval l H + Dval l pq := by
      intro l H pq
      have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (n * n))))
        (p := fun i => isPQIdx a h j n i = true)
        (f := fun i => w l i * (if graphVec a h j n H pq.1 pq.2 i = true then 1 else 0))).symm
      rw [hpart, add_comm]
      congr 1
      · refine Finset.sum_congr ?_ ?_
        · ext i; simp
        · intro i hi
          have hnot : isPQIdx a h j n i = false := by
            have := (Finset.mem_filter.mp hi).2
            simpa using this
          have hgv : graphVec a h j n H pq.1 pq.2 i = graphVec a h j n H p0 p0 i := by
            unfold graphVec
            unfold isPQIdx at hnot
            dsimp only at hnot ⊢
            split_ifs at hnot ⊢
            · exact adjNode_eq_of_not_isPQ H pq.1 pq.2 p0 p0 _ _ hnot
            all_goals rfl
          rw [hgv]
      · refine Finset.sum_congr rfl ?_
        intro i hi
        have hcond : isPQIdx a h j n i = true := (Finset.mem_filter.mp hi).2
        have hgv : graphVec a h j n H pq.1 pq.2 i = graphVec a h j n H0 pq.1 pq.2 i := by
          unfold graphVec
          unfold isPQIdx at hcond
          dsimp only at hcond ⊢
          split_ifs at hcond ⊢
          · exact adjNode_eq_of_isPQ H H0 pq.1 pq.2 _ _ hcond
          all_goals rfl
        rw [hgv]
    let Fset : Fin s → (Vec a h × Vec a h → Bool) → Finset (Vec a h × Vec a h) := fun l H =>
      Finset.univ.filter (fun pq => t l ≤ Cval l H + Dval l pq)
    let sig : (Vec a h × Vec a h → Bool) → (Fin s → Fin (Fintype.card (Vec a h × Vec a h) + 1)) :=
      fun H l => ⟨(Fset l H).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    have hinj : Function.Injective sig := by
      intro H1 H2 hsig
      have hF : ∀ l : Fin s, Fset l H1 = Fset l H2 := by
        intro l
        have hcard : (Fset l H1).card = (Fset l H2).card := by
          have := congrArg (fun g => (g l).val) hsig
          simpa [sig] using this
        rcases le_total (Cval l H1) (Cval l H2) with hle | hle
        · have hsub : Fset l H1 ⊆ Fset l H2 := by
            intro pq hpq
            simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
            omega
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · have hsub : Fset l H2 ⊆ Fset l H1 := by
            intro pq hpq
            simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
            omega
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      funext pq
      have hiff1 := (clique_iff_H a h j n hn H1 pq.1 pq.2).symm.trans (hdec (graphVec a h j n H1 pq.1 pq.2))
      have hiff2 := (clique_iff_H a h j n hn H2 pq.1 pq.2).symm.trans (hdec (graphVec a h j n H2 pq.1 pq.2))
      have hsum_eq :
          (∑ l : Fin s, top l * (if t l ≤ ∑ i : Fin (n * n), w l i * (if graphVec a h j n H1 pq.1 pq.2 i = true then 1 else 0) then 1 else 0)) =
          (∑ l : Fin s, top l * (if t l ≤ ∑ i : Fin (n * n), w l i * (if graphVec a h j n H2 pq.1 pq.2 i = true then 1 else 0) then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [hsplit l H1 pq, hsplit l H2 pq]
        have hmem : (pq ∈ Fset l H1) ↔ (pq ∈ Fset l H2) := by rw [hF l]
        simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simp [hmem]
      have hbeq : (H1 pq = true) ↔ (H2 pq = true) := by
        rw [hiff1, hsum_eq, ← hiff2]
      cases h1 : H1 pq <;> cases h2 : H2 pq <;> simp_all
    have hcard_le := Fintype.card_le_of_injective sig hinj
    have hcard_P : Fintype.card (Vec a h × Vec a h) = h ^ (2 * a) := by
      simp [Vec, two_mul, pow_add]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_P] at hcard_le
    have hpow := pow_two_bound a h
    have hle1 : (h ^ (2 * a) + 1) ^ s ≤ (2 ^ (2 * a * h + 1)) ^ s := Nat.pow_le_pow_left hpow s
    have hle2 : 2 ^ (h ^ (2 * a)) ≤ 2 ^ (s * (2 * a * h + 1)) := by
      calc 2 ^ (h ^ (2 * a)) ≤ (h ^ (2 * a) + 1) ^ s := hcard_le
        _ ≤ (2 ^ (2 * a * h + 1)) ^ s := hle1
        _ = 2 ^ ((2 * a * h + 1) * s) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (s * (2 * a * h + 1)) := by rw [Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle2

end PEqualNP.Outside.L_clb_730_aux

theorem PEqualNP.Outside.L_clb_730 : ∀ (a h j n s : ℕ) (w : Fin s → Fin (n * n) → ℤ) (t : Fin s → ℤ) (top : Fin s → ℤ) (t0 : ℤ),
  1 + 2 * a * h + 2 * h ^ a + j ≤ n →
  (∀ x : Fin (n * n) → Bool,
    ((∃ S : Finset (Fin n), S.card = 2 * a + 3 + j ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (List.ofFn x).getD (u.val * n + v.val) false = true) ↔
      t0 ≤ ∑ l : Fin s, top l *
        (if t l ≤ ∑ i : Fin (n * n), w l i * (if x i = true then 1 else 0) then 1 else 0))) →
  h ^ (2 * a) ≤ s * (2 * a * h + 1) := by
  exact PEqualNP.Outside.L_clb_730_aux.main
