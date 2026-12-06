import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_25495 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ w : Nat, 0 < w → ∀ p q : Equiv.Perm (Fin w),
    let I := Bool × Fin w
    let J := Bool × Option (Fin w)
    let ord := fun s : Bool => if s then p else q
    let B := fun (j : J) (v : I) =>
      j.2.elim (if v.1 then some true else none) (fun i =>
        if !v.1 then some true else if v.2 = i then some false
        else if ord j.1 v.2 < ord j.1 i then some true else none)
    let fits := fun (j : J) (x : I → Bool) => ∀ v, B j v = none ∨ B j v = some (x v)
    let pins := fun j : J => ((Finset.univ : Finset I).filter (fun v => B j v ≠ none)).card
    let E := (Finset.univ : Finset (J × J)).filter (fun e =>
      e.1 ≠ e.2 ∧ ∃ x, fits e.1 x ∧ fits e.2 x)
    let sub := fun i j : J => ∀ x, fits i x → fits j x
    let K := E.filter (fun e => sub e.1 e.2 ∨ sub e.2 e.1)
    let pred := fun (o : Equiv.Perm (Fin w)) (i : Fin w) =>
      (Finset.univ : Finset (Fin w)).filter (fun j => o j < o i)
    let inv := ((Finset.univ : Finset (Fin w × Fin w)).filter (fun z =>
      p z.1 < p z.2 ∧ q z.2 < q z.1)).card
    let middle := (Finset.univ : Finset (Fin w)).filter (fun i =>
      ¬ (pred p i ⊆ pred q i) ∧ ¬ (pred q i ⊆ pred p i))
    let price := w*w+3*w+1+Nat.choose w 2 + 2*inv +
      ∑ i ∈ middle, (w+1+(pred p i ∩ pred q i).card)
    2*(∑ j, pins j) + E.card = 2*price + ∑ e ∈ K, min (pins e.1) (pins e.2) := by
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro w hw p q I J ord B fits pins E sub K pred inv middle price

  have hot : ord true = p := if_pos rfl
  have hof : ord false = q := if_neg (by simp)
  have Bnt : ∀ s k, B (s, none) (true, k) = some true := fun s k => if_pos rfl
  have Bnf : ∀ s k, B (s, none) (false, k) = none := fun s k => if_neg (by simp)
  have Bsf : ∀ s i k, B (s, some i) (false, k) = some true := fun s i k => if_pos rfl
  have Bsi : ∀ s i, B (s, some i) (true, i) = some false := by
    intro s i
    show (if (!true) = true then some true else if i = i then some false else
      if ord s i < ord s i then some true else none) = some false
    rw [if_neg (by simp), if_pos rfl]
  have Bsk : ∀ s i k, k ≠ i → B (s, some i) (true, k) =
      if ord s k < ord s i then some true else none := by
    intro s i k hk
    show (if (!true) = true then some true else if k = i then some false else
      if ord s k < ord s i then some true else none) = _
    rw [if_neg (by simp), if_neg hk]

  have compat : ∀ a b : J, (∃ x, fits a x ∧ fits b x) ↔
      ∀ v c d, B a v = some c → B b v = some d → c = d := by
    intro a b
    constructor
    · rintro ⟨x, hf, hg⟩ v c d hc hd
      rcases hf v with h | h <;> rcases hg v with h' | h' <;> simp_all
    · intro h
      refine ⟨fun v => (B a v).getD ((B b v).getD true), fun v => ?_, fun v => ?_⟩
      · cases hfv : B a v <;> simp [hfv]
      · cases hgv : B b v with
        | none => simp
        | some d =>
          cases hfv : B a v with
          | none => simp [hgv, hfv]
          | some c => simp [hgv, hfv, h v c d hfv hgv]
  have subg : ∀ a b : J, sub a b ↔ ∀ v c, B b v = some c → B a v = some c := by
    intro a b
    constructor
    · intro h v c hb
      by_contra hne
      let x : I → Bool := fun u => if u = v then !c else (B a u).getD true
      have hx : fits a x := by
        intro u
        by_cases hu : u = v
        · subst hu
          cases ha : B a u with
          | none => simp
          | some d =>
            right
            have : d ≠ c := fun h => hne (by rw [ha, h])
            simp only [x, if_pos rfl]
            cases d <;> cases c <;> simp_all
        · cases ha : B a u with
          | none => simp
          | some d => right; simp only [x, if_neg hu, ha, Option.getD_some]
      rcases h x hx v with h1 | h1
      · rw [hb] at h1; exact absurd h1 (by simp)
      · rw [hb] at h1; simp only [x, if_pos rfl] at h1; cases c <;> simp at h1
    · intro h x hx v
      cases hb : B b v with
      | none => left; rfl
      | some c =>
        right
        rcases hx v with h1 | h1
        · rw [h v c hb] at h1; exact absurd h1 (by simp)
        · rw [h v c hb] at h1; exact h1
  have memE : ∀ a b : J, (a, b) ∈ E ↔ a ≠ b ∧ ∀ v c d, B a v = some c → B b v = some d → c = d := by
    intro a b
    rw [← compat]
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  have Enn : ∀ s s', ((s, none), (s', none)) ∈ E ↔ s ≠ s' := by
    intro s s'
    rw [memE]
    constructor
    · rintro ⟨h, -⟩ hs; exact h (by rw [hs])
    · intro hs
      refine ⟨fun h => hs (congrArg Prod.fst h), ?_⟩
      intro v c d hc hd
      have hBB : B (s', none) v = B (s, none) v := rfl
      rw [hBB, hc] at hd
      exact Option.some_inj.mp hd
  have Ens : ∀ s s' i, ((s, none), (s', some i)) ∉ E := by
    intro s s' i h
    have := ((memE _ _).mp h).2 (true, i) true false (Bnt s i) (Bsi s' i)
    exact absurd this (by simp)
  have Esn : ∀ s s' i, ((s, some i), (s', none)) ∉ E := by
    intro s s' i h
    have := ((memE _ _).mp h).2 (true, i) false true (Bsi s i) (Bnt s' i)
    exact absurd this (by simp)
  have Ess : ∀ s s' i i', ((s, some i), (s', some i')) ∈ E ↔
      s ≠ s' ∧ (i = i' ∨ (ord s i < ord s i' ∧ ord s' i' < ord s' i)) := by
    intro s s' i i'
    rw [memE]
    constructor
    · rintro ⟨hne, h⟩
      by_cases hii : i = i'
      · subst hii
        refine ⟨fun hs => hne (by rw [hs]), Or.inl rfl⟩
      ·
        have h1 : ¬ ord s' i < ord s' i' := by
          intro hlt
          have := h (true, i) false true (Bsi s i) (by rw [Bsk s' i' i hii, if_pos hlt])
          exact absurd this (by simp)
        have h2 : ¬ ord s i' < ord s i := by
          intro hlt
          have := h (true, i') true false (by rw [Bsk s i i' (Ne.symm hii), if_pos hlt]) (Bsi s' i')
          exact absurd this (by simp)
        have hs : s ≠ s' := by
          intro hs; subst hs
          rcases lt_or_gt_of_ne (fun e => hii ((ord s).injective e)) with h3 | h3
          · exact h1 h3
          · exact h2 h3
        refine ⟨hs, Or.inr ⟨?_, ?_⟩⟩
        · rcases lt_or_gt_of_ne (fun e => hii ((ord s).injective e)) with h3 | h3
          · exact h3
          · exact absurd h3 h2
        · rcases lt_or_gt_of_ne (fun e => hii ((ord s').injective e)) with h3 | h3
          · exact absurd h3 h1
          · exact h3
    · rintro ⟨hs, h⟩
      refine ⟨fun e => hs (congrArg Prod.fst e), ?_⟩
      rintro ⟨b, k⟩ c d hc hd
      cases b
      · rw [Bsf] at hc hd; rw [← Option.some_inj, ← hc, ← hd]
      · rcases h with h | ⟨h1, h2⟩
        · subst h
          by_cases hk : k = i
          · subst hk; rw [Bsi] at hc hd; rw [← Option.some_inj, ← hc, ← hd]
          · rw [Bsk _ _ _ hk] at hc hd
            split_ifs at hc hd <;> simp_all
        · by_cases hk : k = i
          · subst hk
            rw [Bsi] at hc
            have hk' : k ≠ i' := fun e => by subst e; exact lt_irrefl _ h1
            rw [Bsk _ _ _ hk'] at hd
            rw [if_neg (lt_asymm h2)] at hd
            exact absurd hd (by simp)
          · by_cases hk' : k = i'
            · subst hk'
              rw [Bsi] at hd
              rw [Bsk _ _ _ hk, if_neg (lt_asymm h1)] at hc
              exact absurd hc (by simp)
            · rw [Bsk _ _ _ hk] at hc
              rw [Bsk _ _ _ hk'] at hd
              split_ifs at hc hd <;> simp_all
  have pins_n : ∀ s, pins (s, none) = w := by
    intro s
    show (Finset.univ.filter (fun v : I => B (s, none) v ≠ none)).card = w
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bnt, Bnf]
    simp
  have pins_s : ∀ s i, pins (s, some i) = w + (1 + (pred (ord s) i).card) := by
    intro s i
    show (Finset.univ.filter (fun v : I => B (s, some i) v ≠ none)).card = _
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bsf]
    have : ∀ k, (if B (s, some i) (true, k) ≠ none then 1 else 0) =
        (if k = i then 1 else 0) + (if ord s k < ord s i then 1 else 0) := by
      intro k
      by_cases hk : k = i
      · subst hk; rw [Bsi, if_pos rfl, if_neg (lt_irrefl _), if_pos (by simp)]
      · rw [Bsk _ _ _ hk, if_neg hk]
        split_ifs <;> simp_all
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [pred, Finset.card_filter]
    simp [add_comm]
  have sub_nn : ∀ s s', sub (s, none) (s', none) := fun s s' x h => h
  have sub_ne : ∀ s s' i i', i ≠ i' → ¬ sub (s, some i) (s', some i') := by
    intro s s' i i' hii h
    have := (subg _ _).mp h (true, i') false (Bsi s' i')
    rw [Bsk _ _ _ (Ne.symm hii)] at this
    split_ifs at this <;> simp at this
  have sub_same : ∀ s s' i, sub (s, some i) (s', some i) ↔ pred (ord s') i ⊆ pred (ord s) i := by
    intro s s' i
    rw [subg]
    constructor
    · intro h k hk
      simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hki : k ≠ i := fun e => by subst e; exact lt_irrefl _ hk
      have := h (true, k) true (by rw [Bsk _ _ _ hki, if_pos hk])
      rw [Bsk _ _ _ hki] at this
      split_ifs at this with h2
      exact h2
    · intro hsub v c hv
      rcases v with ⟨b, k⟩
      cases b
      · rw [Bsf] at hv ⊢; exact hv
      · by_cases hk : k = i
        · subst hk; rw [Bsi] at hv ⊢; exact hv
        · rw [Bsk _ _ _ hk] at hv ⊢
          split_ifs at hv with h1
          · have h2 := hsub (by simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1)
            simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at h2
            rw [if_pos h2]; exact hv
  have hrank : ∀ (o : Equiv.Perm (Fin w)) i, (pred o i).card = (o i : ℕ) := by
    intro o i
    have h1 : (pred o i).card = (Finset.univ.filter (fun k : Fin w => k < o i)).card := by
      simp only [pred, Finset.card_filter]
      exact Equiv.sum_comp o (fun k => if k < o i then 1 else 0)
    rw [h1, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hC : ∀ o : Equiv.Perm (Fin w), ∑ i, (pred o i).card = w.choose 2 := by
    intro o
    simp only [hrank]
    rw [Equiv.sum_comp o (fun k : Fin w => (k : ℕ)), Fin.sum_univ_eq_sum_range (fun i => i) w,
      Finset.sum_range_id, Nat.choose_two_right]
  have hinv : inv = ∑ a, ∑ b, if p a < p b ∧ q b < q a then 1 else 0 := by
    simp only [inv, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hinv' : inv = ∑ a, ∑ b, if p b < p a ∧ q a < q b then 1 else 0 := by
    rw [hinv, Finset.sum_comm]
  have hI : ∑ i, (pred p i ∩ pred q i).card + inv = w.choose 2 := by
    rw [← hC p, hinv', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pred]
    rw [← Finset.filter_and, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p j < p i
    · have hji : j ≠ i := fun e => by subst e; exact lt_irrefl _ h
      rcases lt_or_gt_of_ne (fun e => hji (q.injective e)) with h3 | h3
      · rw [if_pos h, if_pos (And.intro h h3),
          if_neg (fun hh : p j < p i ∧ q i < q j => lt_asymm h3 hh.2)]
      · rw [if_pos h, if_pos (And.intro h h3),
          if_neg (fun hh : p j < p i ∧ q j < q i => lt_asymm h3 hh.2)]
    · rw [if_neg (fun hh => h hh.1), if_neg (fun hh => h hh.1), if_neg h]
  have ETT : ∀ i i', (if ((true, some i), (true, some i')) ∈ E then 1 else 0) = 0 :=
    fun i i' => if_neg (fun h => ((Ess _ _ _ _).1 h).1 rfl)
  have EFF : ∀ i i', (if ((false, some i), (false, some i')) ∈ E then 1 else 0) = 0 :=
    fun i i' => if_neg (fun h => ((Ess _ _ _ _).1 h).1 rfl)
  have ETF : ∀ i i', (if ((true, some i), (false, some i')) ∈ E then 1 else 0) =
      (if i = i' then 1 else 0) + (if p i < p i' ∧ q i' < q i then 1 else 0) := by
    intro i i'
    by_cases hii : i = i'
    · subst hii
      rw [if_pos ((Ess _ _ _ _).2 ⟨by simp, Or.inl rfl⟩), if_pos rfl,
        if_neg (fun h : p i < p i ∧ q i < q i => lt_irrefl _ h.1)]
    · rw [if_neg hii, zero_add]
      by_cases hc : p i < p i' ∧ q i' < q i
      · rw [if_pos hc, if_pos ((Ess _ _ _ _).2 ⟨by simp, Or.inr (by rw [hot, hof]; exact hc)⟩)]
      · rw [if_neg hc, if_neg]
        intro h
        rcases ((Ess _ _ _ _).1 h).2 with h' | h'
        · exact hii h'
        · rw [hot, hof] at h'; exact hc h'
  have EFT : ∀ i i', (if ((false, some i), (true, some i')) ∈ E then 1 else 0) =
      (if i = i' then 1 else 0) + (if p i' < p i ∧ q i < q i' then 1 else 0) := by
    intro i i'
    by_cases hii : i = i'
    · subst hii
      rw [if_pos ((Ess _ _ _ _).2 ⟨by simp, Or.inl rfl⟩), if_pos rfl,
        if_neg (fun h : p i < p i ∧ q i < q i => lt_irrefl _ h.1)]
    · rw [if_neg hii, zero_add]
      by_cases hc : p i' < p i ∧ q i < q i'
      · rw [if_pos hc, if_pos ((Ess _ _ _ _).2 ⟨by simp, Or.inr (by rw [hot, hof]; exact ⟨hc.2, hc.1⟩)⟩)]
      · rw [if_neg hc, if_neg]
        intro h
        rcases ((Ess _ _ _ _).1 h).2 with h' | h'
        · exact hii h'
        · rw [hot, hof] at h'; exact hc ⟨h'.2, h'.1⟩
  have NTT : (if ((true, none), (true, none)) ∈ E then 1 else 0) = 0 :=
    if_neg (fun h => (Enn _ _).1 h rfl)
  have NFF : (if ((false, none), (false, none)) ∈ E then 1 else 0) = 0 :=
    if_neg (fun h => (Enn _ _).1 h rfl)
  have NTF : (if ((true, none), (false, none)) ∈ E then 1 else 0) = 1 :=
    if_pos ((Enn _ _).2 (by simp))
  have NFT : (if ((false, none), (true, none)) ∈ E then 1 else 0) = 1 :=
    if_pos ((Enn _ _).2 (by simp))
  have hEc : E.card = ∑ e : J × J, if e ∈ E then 1 else 0 := by
    rw [Finset.sum_boole]; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hJ : ∀ f : J → ℕ, ∑ a : J, f a =
      f (true, none) + ∑ i, f (true, some i) + (f (false, none) + ∑ i, f (false, some i)) := by
    intro f
    show ∑ a : Bool × Option (Fin w), f a = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, Fintype.sum_option]
  have hEcard : E.card = 2 + 2 * w + 2 * inv := by
    rw [hEc, Fintype.sum_prod_type, hJ]
    simp only [hJ]
    simp only [Ens, Esn, if_false, Finset.sum_const_zero, add_zero, zero_add]
    simp only [NTT, NFF, NTF, NFT, ETT, EFF, ETF, EFT, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← hinv, ← hinv']
    linarith
  have hpins : ∑ j, pins j = 2 * w + ∑ i, (w + (1 + (pred p i).card)) +
      ∑ i, (w + (1 + (pred q i).card)) := by
    rw [hJ]
    simp only [pins_n, pins_s, hot, hof]
    linarith
  have hg : ∀ i, (if pred q i ⊆ pred p i ∨ pred p i ⊆ pred q i then
      min (w + (1 + (pred p i).card)) (w + (1 + (pred q i).card)) else 0) =
      if i ∈ middle then 0 else w + 1 + (pred p i ∩ pred q i).card := by
    intro i
    have hm : i ∈ middle ↔ ¬ pred p i ⊆ pred q i ∧ ¬ pred q i ⊆ pred p i := by
      simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : pred p i ⊆ pred q i
    · rw [if_pos (Or.inr h1), if_neg (fun h => (hm.1 h).1 h1), Finset.inter_eq_left.2 h1]
      have := Finset.card_le_card h1
      rw [min_eq_left (by linarith)]; ring
    · by_cases h2 : pred q i ⊆ pred p i
      · rw [if_pos (Or.inl h2), if_neg (fun h => (hm.1 h).2 h2), Finset.inter_eq_right.2 h2]
        have := Finset.card_le_card h2
        rw [min_eq_right (by linarith)]; ring
      · rw [if_neg (by tauto), if_pos (hm.2 ⟨h1, h2⟩)]
  have KN : ∀ s s', (if ((s, none), (s', none)) ∈ E then
      (if sub (s, none) (s', none) ∨ sub (s', none) (s, none) then
        min (pins (s, none)) (pins (s', none)) else 0) else 0) = if s = s' then 0 else w := by
    intro s s'
    by_cases hs : s = s'
    · subst hs; rw [if_pos rfl, if_neg (fun h => (Enn _ _).1 h rfl)]
    · rw [if_neg hs, if_pos ((Enn _ _).2 hs), if_pos (Or.inl (sub_nn _ _)), pins_n, pins_n,
        min_self]
  have KS : ∀ s s' i i', (if ((s, some i), (s', some i')) ∈ E then
      (if sub (s, some i) (s', some i') ∨ sub (s', some i') (s, some i) then
        min (pins (s, some i)) (pins (s', some i')) else 0) else 0) =
      if s = s' then 0 else
        (if i = i' then (if i ∈ middle then 0 else w + 1 + (pred p i ∩ pred q i).card) else 0) := by
    intro s s' i i'
    by_cases hs : s = s'
    · subst hs; rw [if_pos rfl, if_neg (fun h => ((Ess _ _ _ _).1 h).1 rfl)]
    · rw [if_neg hs]
      by_cases hii : i = i'
      · subst hii
        rw [if_pos rfl, if_pos ((Ess _ _ _ _).2 ⟨hs, Or.inl rfl⟩), sub_same, sub_same, pins_s,
          pins_s]
        cases s <;> cases s'
        · exact absurd rfl hs
        · rw [hot, hof, or_comm, min_comm]; exact hg i
        · rw [hot, hof]; exact hg i
        · exact absurd rfl hs
      · rw [if_neg hii]
        split_ifs with h1 h2 <;> first | rfl | (exfalso; rcases h2 with h2 | h2 <;> [exact sub_ne _ _ _ _ hii h2; exact sub_ne _ _ _ _ (Ne.symm hii) h2])
  have hfE : Finset.univ.filter (fun e => e ∈ E) = E := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hKs : ∑ e ∈ K, min (pins e.1) (pins e.2) = ∑ e : J × J, if e ∈ E then
      (if sub e.1 e.2 ∨ sub e.2 e.1 then min (pins e.1) (pins e.2) else 0) else 0 := by
    rw [← Finset.sum_filter (fun e => e ∈ E), hfE]
    exact Finset.sum_filter _ _
  have hKsum : ∑ e ∈ K, min (pins e.1) (pins e.2) = 2 * w +
      2 * ∑ i, (if i ∈ middle then 0 else w + 1 + (pred p i ∩ pred q i).card) := by
    rw [hKs, Fintype.sum_prod_type, hJ]
    simp only [hJ]
    simp only [Ens, Esn, if_false, Finset.sum_const_zero, add_zero, zero_add]
    simp only [KN, KS, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false,
      Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ]
    linarith
  have hmid : ∑ i, (if i ∈ middle then 0 else w + 1 + (pred p i ∩ pred q i).card) +
      ∑ i ∈ middle, (w + 1 + (pred p i ∩ pred q i).card) =
      ∑ i, (w + 1 + (pred p i ∩ pred q i).card) := by
    have : ∑ i ∈ middle, (w + 1 + (pred p i ∩ pred q i).card) =
        ∑ i, (if i ∈ middle then w + 1 + (pred p i ∩ pred q i).card else 0) := by
      rw [← Finset.sum_filter (fun i => i ∈ middle)]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hs1 : ∀ x : Fin w → ℕ, ∑ i, (w + (1 + x i)) = w * w + w + ∑ i, x i := by
    intro x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring
  have hs2 : ∀ x : Fin w → ℕ, ∑ i, (w + 1 + x i) = w * w + w + ∑ i, x i := by
    intro x
    rw [← hs1]
    apply Finset.sum_congr rfl
    intro i _; ring
  show 2 * (∑ j, pins j) + E.card = 2 * (w * w + 3 * w + 1 + Nat.choose w 2 + 2 * inv +
      ∑ i ∈ middle, (w + 1 + (pred p i ∩ pred q i).card)) + ∑ e ∈ K, min (pins e.1) (pins e.2)
  rw [hpins, hEcard, hKsum, hs1, hs1]
  have h3 := hs2 (fun i => (pred p i ∩ pred q i).card)
  have h4 := hC p
  have h5 := hC q
  linarith
