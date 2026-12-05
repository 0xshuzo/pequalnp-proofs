import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24729_aux

def CW {n : ℕ} (D : Fin n → Fin n → Bool) (h : Fin n) (w : ℕ → Fin n) (p : ℕ) : Prop :=
  (∀ i < p, D (w i) (w (i+1)) = true) ∧ w p = w 0 ∧ ∀ i ≤ p, w i ≠ h

def Good {n : ℕ} (E : ℕ → Fin n → Fin n → Bool) (i : ℕ) : Prop :=
  (∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → E i (f x) (f y) = true) ∨
  (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, E i a b = false ∧ E i b c = false ∧
    E i a c = true ∧
    E i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else E i u v) ∧
    E i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else E i u v))

theorem good_congr {n : ℕ} (E E' : ℕ → Fin n → Fin n → Bool) (i : ℕ)
    (hE : ∀ k ≤ i, E' k = E k) (hg : Good E i) : Good E' i := by
  unfold Good at *
  rw [hE i le_rfl]
  rcases hg with hg | ⟨i1, i2, h1, h2, rest⟩
  · exact Or.inl hg
  · refine Or.inr ⟨i1, i2, h1, h2, ?_⟩
    rw [hE i1 h1.le, hE i2 h2.le]
    exact rest

theorem k4 {n : ℕ} (D : Fin n → Fin n → Bool) (h a b c : Fin n)
    (hsym : ∀ u v, D u v = D v u) (hhub : ∀ v, v ≠ h → D h v = true)
    (ha : a ≠ h) (hb : b ≠ h) (hc : c ≠ h) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (eab : D a b = true) (ebc : D b c = true) (eac : D a c = true) :
    ∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → D (f x) (f y) = true := by
  have e1 := hhub a ha
  have e2 := hhub b hb
  have e3 := hhub c hc
  refine ⟨![h, a, b, c], ?_, ?_⟩
  · have ha' := Ne.symm ha
    have hb' := Ne.symm hb
    have hc' := Ne.symm hc
    have hab' := Ne.symm hab
    have hbc' := Ne.symm hbc
    have hac' := Ne.symm hac
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [ha, hb, hc, hab, hbc, hac, ha', hb', hc', hab', hbc', hac'] at hxy ⊢
  · have e1' : D a h = true := by rw [hsym]; exact e1
    have e2' : D b h = true := by rw [hsym]; exact e2
    have e3' : D c h = true := by rw [hsym]; exact e3
    have eba : D b a = true := by rw [hsym]; exact eab
    have ecb : D c b = true := by rw [hsym]; exact ebc
    have eca : D c a = true := by rw [hsym]; exact eac
    clear hsym hhub
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all

theorem core {n : ℕ} (h : Fin n) : ∀ p : ℕ, ∀ (D : Fin n → Fin n → Bool) (w : ℕ → Fin n),
    (∀ u v, D u v = D v u) → (∀ u, D u u = false) → (∀ v, v ≠ h → D h v = true) →
    Odd p → 3 ≤ p → CW D h w p →
    ∃ (len : ℕ) (E : ℕ → Fin n → Fin n → Bool), 1 ≤ len ∧ len + 2 ≤ p ∧
      E (len - 1) = D ∧ ∀ i < len, Good E i := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro D w hsym hloop hhub hodd h3 ⟨hed, hcl, hav⟩
  have hne : ∀ u v, D u v = true → u ≠ v := by
    intro u v huv e; subst e; rw [hloop] at huv; exact absurd huv (by decide)
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨1, fun _ => D, le_rfl, le_rfl, rfl, ?_⟩
    intro i hi
    left
    have e01 := hed 0 (by omega)
    have e12 := hed 1 (by omega)
    have e23 := hed 2 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd] at e01 e12 e23
    rw [hcl] at e23
    exact k4 D h (w 0) (w 1) (w 2) hsym hhub (hav 0 (by omega)) (hav 1 (by omega))
      (hav 2 (by omega)) (hne _ _ e01) (hne _ _ e12) (hne _ _ (hsym _ _ ▸ e23)) e01 e12
      (hsym _ _ ▸ e23)
  have hp5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hodd; omega
  have hoddm : Odd (p - 2) := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩

  let w' : ℕ → Fin n := fun i => if i = 0 then w 0 else w (i + 2)
  have hw'av : ∀ i ≤ p - 2, w' i ≠ h := by
    intro i hi; simp only [w']; split_ifs
    · exact hav 0 (by omega)
    · exact hav _ (by omega)
  have hw'cl : w' (p - 2) = w' 0 := by
    simp only [w']; rw [if_neg (by omega), show p - 2 + 2 = p by omega, hcl]; simp
  have hw'ed : ∀ (D' : Fin n → Fin n → Bool), D' (w 0) (w 3) = true →
      (∀ u v, D u v = true → D' u v = true) → ∀ i < p - 2, D' (w' i) (w' (i+1)) = true := by
    intro D' h03 hmono i hi
    simp only [w']
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using h03
    · rw [if_neg (by omega), if_neg (by omega)]
      exact hmono _ _ (by have := hed (i + 2) (by omega); rwa [show i + 2 + 1 = i + 1 + 2 by omega] at this)

  let w'' : ℕ → Fin n := fun i => if i = 3 then w 1 else w (i + 1)
  have e01 := hed 0 (by omega)
  have e12 := hed 1 (by omega)
  have e23 := hed 2 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at e01 e12 e23
  by_cases hA : D (w 0) (w 3) = true ∨ w 1 = w 3
  · have hmono : D (w 0) (w 3) = true := by
      rcases hA with hA | hA
      · exact hA
      · rw [← hA]; exact e01
    obtain ⟨len, E, h1, h2, h3, h4⟩ := ih (p - 2) (by omega) D w' hsym hloop hhub hoddm
      (by omega) ⟨hw'ed D hmono (fun _ _ x => x), hw'cl, hw'av⟩
    exact ⟨len, E, h1, by omega, h3, h4⟩
  by_cases hB : D (w 1) (w 3) = true ∨ w 0 = w 3
  · have e31 : D (w 3) (w 1) = true := by
      rcases hB with hB | hB
      · rw [hsym]; exact hB
      · rw [← hB]; exact e01
    have s1 : ∀ i < 3, D (w'' i) (w'' (i+1)) = true := by
      intro i hi
      interval_cases i <;> simp [w'', e12, e23, e31]
    have s2 : ∀ i ≤ 3, w'' i ≠ h := by
      intro i hi
      simp only [w'']; split_ifs
      · exact hav 1 (by omega)
      · exact hav _ (by omega)
    obtain ⟨len, E, h1, h2, h3, h4⟩ := ih 3 (by omega) D w'' hsym hloop hhub ⟨1, rfl⟩
      le_rfl ⟨s1, by simp [w''], s2⟩
    exact ⟨len, E, h1, by omega, h3, h4⟩
  push_neg at hA hB
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  simp only [ne_eq, Bool.not_eq_true] at hA1 hB1
  let a := w 0
  let b := w 3
  let c := w 1
  let D1 : Fin n → Fin n → Bool := fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v
  let D2 : Fin n → Fin n → Bool := fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D u v
  have hD1sym : ∀ u v, D1 u v = D1 v u := by
    intro u v; simp only [D1]
    by_cases h1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · rw [if_pos h1, if_pos (by tauto)]
    · rw [if_neg h1, if_neg (by tauto), hsym]
  have hD1loop : ∀ u, D1 u u = false := by
    intro u; simp only [D1]
    rw [if_neg, hloop]
    rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
    · exact hB2 h2
    · exact hB2 h2.symm
  have hD1hub : ∀ v, v ≠ h → D1 h v = true := by
    intro v hv; simp only [D1]; split_ifs
    · rfl
    · exact hhub v hv
  obtain ⟨len, E, h1, h2, h3, h4⟩ := ih (p - 2) (by omega) D1 w' hD1sym hD1loop hD1hub hoddm
    (by omega) ⟨hw'ed D1 (by simp [D1, a, b]) (by
      intro u v huv; simp only [D1]; split_ifs
      · rfl
      · exact huv), hw'cl, hw'av⟩
  refine ⟨len + 2, fun j => if j < len then E j else if j = len then D2 else D,
    by omega, by omega, by simp, ?_⟩
  intro j hj
  rcases lt_trichotomy j len with hjl | rfl | hjg
  · refine good_congr E _ j ?_ (h4 j hjl)
    intro k hk; simp [show k < len by omega]
  · left
    simp only [lt_irrefl, if_false, if_true]
    have hD2 : ∀ u v, D u v = true → D2 u v = true := by
      intro u v huv; simp only [D2]; split_ifs
      · rfl
      · exact huv
    have hD2sym : ∀ u v, D2 u v = D2 v u := by
      intro u v; simp only [D2]
      by_cases h1 : (u = b ∧ v = c) ∨ (u = c ∧ v = b)
      · rw [if_pos h1, if_pos (by tauto)]
      · rw [if_neg h1, if_neg (by tauto), hsym]
    have hD2hub : ∀ v, v ≠ h → D2 h v = true := fun v hv => hD2 _ _ (hhub v hv)
    exact k4 D2 h (w 1) (w 2) (w 3) hD2sym hD2hub (hav 1 (by omega)) (hav 2 (by omega))
      (hav 3 (by omega)) (hne _ _ e12) (hne _ _ e23) hA2 (hD2 _ _ e12) (hD2 _ _ e23)
      (by simp [D2, b, c])
  · have hj' : j = len + 1 := by omega
    subst hj'
    right
    refine ⟨len - 1, len, by omega, by omega, a, b, c, ?_⟩
    simp only [show ¬ (len + 1 < len) by omega, show len + 1 ≠ len by omega, if_false,
      show len - 1 < len by omega, if_true, lt_irrefl]
    refine ⟨hA1, by rw [hsym]; exact hB1, e01, h3, rfl⟩

end PEqualNP.Outside.L_lib_24729_aux

open PEqualNP.Outside.L_lib_24729_aux in
theorem PEqualNP.Outside.L_lib_24729 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → (∀ v, v ≠ h → adj h v = true) →
    (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
    ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool), len ≤ n ∧ (∃ i, i < len ∧ D i = adj) ∧
      ∀ i, i < len →
        ((∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a b = false ∧ D i b c = false ∧ D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))
  ) := by
  intro n adj h hsym hloop hhub hn3
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => adj u v = true ∧ u ≠ h ∧ v ≠ h
      symm := ⟨fun u v ⟨e, hu, hv⟩ => ⟨by rw [hsym]; exact e, hv, hu⟩⟩
      loopless := ⟨fun u ⟨e, _, _⟩ => by rw [hloop] at e; exact absurd e (by decide)⟩ }
  have hnb : ¬ G'.IsBipartite := by
    rintro ⟨c⟩
    apply hn3
    refine ⟨fun v => if v = h then 2 else (c v).castSucc, ?_⟩
    intro u v huv
    by_cases hu : u = h <;> by_cases hv : v = h
    · subst hu; subst hv; rw [hloop] at huv; exact absurd huv (by decide)
    · simp only [hu, hv, if_true, if_false]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · simp only [hu, hv, if_true, if_false]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · simp only [hu, hv, if_false]
      intro e
      exact c.valid (show G'.Adj u v from ⟨huv, hu, hv⟩) (Fin.castSucc_injective _ e)
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hnb
  push_neg at hnb
  obtain ⟨v0, pw, hpw⟩ := hnb
  have hex : ∃ q, Odd q ∧ ∃ w, CW adj h w q := by
    refine ⟨pw.length, hpw, fun i => pw.getVert i, ?_, ?_, ?_⟩
    · intro i hi; exact (pw.adj_getVert_succ hi).1
    · simp
    · have hpos : 0 < pw.length := hpw.pos
      intro i hi
      rcases Nat.lt_or_ge i pw.length with hlt | hge
      · exact (pw.adj_getVert_succ hlt).2.1
      · have : i = pw.length := by omega
        subst this
        dsimp only
        rw [SimpleGraph.Walk.getVert_length]
        have := (pw.adj_getVert_succ hpos).2.1
        rwa [SimpleGraph.Walk.getVert_zero] at this
  classical
  let q := Nat.find hex
  obtain ⟨hqodd, w, hed, hcl, hav⟩ := Nat.find_spec hex
  have hmin : ∀ r < q, ¬ (Odd r ∧ ∃ w, CW adj h w r) := fun r hr => Nat.find_min hex hr
  have hne : ∀ u v, adj u v = true → u ≠ v := by
    intro u v huv e; subst e; rw [hloop] at huv; exact absurd huv (by decide)
  have hq3 : 3 ≤ q := by
    obtain ⟨k, hk⟩ := hqodd
    by_contra hlt
    have hq1 : q = 1 := by omega
    have e := hed 0 (by omega)
    have : w (0+1) = w 0 := by rw [show 0 + 1 = q by omega]; exact hcl
    rw [this] at e
    exact hne _ _ e rfl
  have hqn : q < n := by
    by_contra hge
    push_neg at hge
    have hcard : (Finset.univ.erase h).card < (Finset.range q).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_range]; omega
    obtain ⟨x, hx, y, hy, hxy, hwxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := w) (by
        intro i hi
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        exact hav i (by omega))
    simp only [Finset.mem_range] at hx hy

    have key : ∀ x y, x < y → y < q → w x = w y → False := by
      intro x y hxy hy hwxy
      rcases Nat.even_or_odd (y - x) with hev | hod
      ·
        have hodd2 : Odd (q - (y - x)) := by
          obtain ⟨k, hk⟩ := hev; obtain ⟨m, hm⟩ := hqodd; exact ⟨m - k, by omega⟩
        apply hmin (q - (y - x)) (by omega)
        refine ⟨hodd2, fun k => if k ≤ x then w k else w (k + (y - x)), ?_, ?_, ?_⟩
        · intro k hk
          dsimp only
          by_cases hkx : k < x
          · rw [if_pos (by omega), if_pos (by omega)]; exact hed k (by omega)
          · by_cases hkx' : k = x
            · subst hkx'
              rw [if_pos le_rfl, if_neg (by omega), hwxy,
                show k + 1 + (y - k) = y + 1 by omega]
              exact hed y hy
            · rw [if_neg (by omega), if_neg (by omega), show k + 1 + (y - x) = k + (y - x) + 1 by omega]
              exact hed _ (by omega)
        · simp only
          rw [if_neg (by omega), if_pos (by omega), show q - (y - x) + (y - x) = q by omega, hcl]
        · intro k hk
          simp only; split_ifs
          · exact hav k (by omega)
          · exact hav _ (by omega)
      · apply hmin (y - x) (by omega)
        refine ⟨hod, fun k => w (x + k), ?_, ?_, ?_⟩
        · intro k hk; exact hed (x + k) (by omega)
        · simp only; rw [show x + (y - x) = y by omega, Nat.add_zero, hwxy]
        · intro k hk; exact hav _ (by omega)
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact key x y hlt hy hwxy
    · exact key y x hlt hx hwxy.symm
  obtain ⟨len, E, h1, h2, h3, h4⟩ := core h q adj w hsym hloop hhub hqodd hq3 ⟨hed, hcl, hav⟩
  exact ⟨len, E, by omega, ⟨len - 1, by omega, h3⟩, fun i hi => h4 i hi⟩
