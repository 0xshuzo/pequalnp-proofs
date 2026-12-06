import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28875

theorem heck_yeah : True := trivial

theorem two_of_three (x y z s t : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ¬((x = s ∨ y = s ∨ z = s) ∧ (x = t ∨ y = t ∨ z = t))) :
    ∃ a b, (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ a ≠ b ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t := by
  by_cases hx : x ≠ s ∧ x ≠ t
  · by_cases hy : y ≠ s ∧ y ≠ t
    · exact ⟨x, y, by omega, by omega, hxy, hx.1, hx.2, hy.1, hy.2⟩
    · have hz : z ≠ s ∧ z ≠ t := by omega
      exact ⟨x, z, by omega, by omega, hxz, hx.1, hx.2, hz.1, hz.2⟩
  · have hy : y ≠ s ∧ y ≠ t := by omega
    have hz : z ≠ s ∧ z ≠ t := by omega
    exact ⟨y, z, by omega, by omega, hyz, hy.1, hy.2, hz.1, hz.2⟩

abbrev Two (N : List (List ℕ)) (s t v : ℕ) : Prop :=
  ∃ a b, a ∈ N.getD v [] ∧ b ∈ N.getD v [] ∧ a ≠ b ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t

theorem two_of (N : List (List ℕ)) (s t v x y z : ℕ) (hx : x ∈ N.getD v []) (hy : y ∈ N.getD v [])
    (hz : z ∈ N.getD v []) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ¬((x = s ∨ y = s ∨ z = s) ∧ (x = t ∨ y = t ∨ z = t))) : Two N s t v := by
  obtain ⟨a, b, ha, hb, hab, h1, h2, h3, h4⟩ := two_of_three x y z s t hxy hxz hyz h
  refine ⟨a, b, ?_, ?_, hab, h1, h2, h3, h4⟩
  · rcases ha with rfl | rfl | rfl <;> assumption
  · rcases hb with rfl | rfl | rfl <;> assumption

abbrev Good (N : List (List ℕ)) (s t : ℕ) (Aset : Finset ℕ) (x : ℕ) (f : ℕ → ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ f 0 = x ∧ (∀ i, i < m → f (i + 1) ∈ N.getD (f i) []) ∧
  (∀ i, 0 < i → i < m → f i ∈ Aset) ∧ f m ∉ Aset ∧ f m ≠ s ∧ f m ≠ t

abbrev Disj (f : ℕ → ℕ) (m : ℕ) (g : ℕ → ℕ) (m' : ℕ) : Prop :=
  ∀ i, i ≤ m → ∀ j, j ≤ m' → f i ≠ g j

theorem lift {N : List (List ℕ)} {s t : ℕ} {Aset : Finset ℕ} {v x : ℕ} {f : ℕ → ℕ} {m : ℕ}
    (h : Good N s t (Aset.erase v) x f m) (hv : f m ≠ v) : Good N s t Aset x f m := by
  obtain ⟨h1, h0, hE, hI, hT, hTs, hTt⟩ := h
  exact ⟨h1, h0, hE, fun i a b => (Finset.mem_erase.1 (hI i a b)).2,
    fun hA => hT (Finset.mem_erase.2 ⟨hv, hA⟩), hTs, hTt⟩

theorem extend (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ) (Aset : Finset ℕ) (v : ℕ) (hv : v ∈ Aset)
    (hmax : ∀ y ∈ Aset, rk y ≤ rk v)
    (hrk : ∀ w ∈ Aset, ∀ y ∈ Aset, y ∈ N.getD w [] → rk w < rk y)
    (hTwo : Two N s t v) (x x' : ℕ) (hx' : x' = s ∨ x' = t)
    (f g : ℕ → ℕ) (m m' : ℕ)
    (hf : Good N s t (Aset.erase v) x f m) (hfv : f m = v)
    (hg : Good N s t (Aset.erase v) x' g m') (hd : Disj f m g m') :
    ∃ f' : ℕ → ℕ, Good N s t Aset x f' (m + 1) ∧ Disj f' (m + 1) g m' ∧ Good N s t Aset x' g m' := by
  obtain ⟨a, b, ha, hb, hab, has, hat, hbs, hbt⟩ := hTwo
  have notA : ∀ y, y ∈ N.getD v [] → y ∉ Aset := by
    intro y hy hyA
    have h1 := hrk v hv y hyA hy
    have h2 := hmax y hyA
    omega
  obtain ⟨y, hyN, hys, hyt, hyg⟩ : ∃ y, y ∈ N.getD v [] ∧ y ≠ s ∧ y ≠ t ∧ y ≠ g m' := by
    by_cases e : a = g m'
    · exact ⟨b, hb, hbs, hbt, fun e2 => hab (e.trans e2.symm)⟩
    · exact ⟨a, ha, has, hat, e⟩
  obtain ⟨g1, g0, gE, gI, gT, gTs, gTt⟩ := hg
  obtain ⟨f1, f0, fE, fI, fT, fTs, fTt⟩ := hf
  have hgv : g m' ≠ v := fun e => hd m le_rfl m' le_rfl (hfv.trans e.symm)
  have hyAll : ∀ j, j ≤ m' → y ≠ g j := by
    intro j hj e
    rcases Nat.eq_zero_or_pos j with h0 | hj0
    · subst h0
      rw [g0] at e
      rcases hx' with h | h
      · exact hys (e.trans h)
      · exact hyt (e.trans h)
    · rcases Nat.lt_or_ge j m' with hjm | hjm
      · have hm := gI j hj0 hjm
        rw [Finset.mem_erase] at hm
        exact notA y hyN (e ▸ hm.2)
      · have hjj : j = m' := le_antisymm hj hjm
        subst hjj
        exact hyg e
  refine ⟨fun i => if i ≤ m then f i else y, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨g1, g0, gE, fun i a b => (Finset.mem_erase.1 (gI i a b)).2,
      fun hA => gT (Finset.mem_erase.2 ⟨hgv, hA⟩), gTs, gTt⟩⟩
  · show (if 0 ≤ m then f 0 else y) = x
    rw [if_pos (Nat.zero_le m)]
    exact f0
  · intro i hi
    show (if i + 1 ≤ m then f (i + 1) else y) ∈ N.getD (if i ≤ m then f i else y) []
    rw [if_pos (show i ≤ m by omega)]
    by_cases hi' : i < m
    · rw [if_pos (show i + 1 ≤ m by omega)]
      exact fE i hi'
    · rw [if_neg (show ¬ (i + 1 ≤ m) by omega)]
      have : i = m := by omega
      subst this
      rw [hfv]
      exact hyN
  · intro i h0 hi
    show (if i ≤ m then f i else y) ∈ Aset
    rw [if_pos (show i ≤ m by omega)]
    by_cases hi' : i < m
    · exact (Finset.mem_erase.1 (fI i h0 hi')).2
    · have : i = m := by omega
      subst this
      rw [hfv]
      exact hv
  · show (if m + 1 ≤ m then f (m + 1) else y) ∉ Aset
    rw [if_neg (by omega)]
    exact notA y hyN
  · show (if m + 1 ≤ m then f (m + 1) else y) ≠ s
    rw [if_neg (by omega)]
    exact hys
  · show (if m + 1 ≤ m then f (m + 1) else y) ≠ t
    rw [if_neg (by omega)]
    exact hyt
  · intro i hi j hj
    show (if i ≤ m then f i else y) ≠ g j
    by_cases hi' : i ≤ m
    · rw [if_pos hi']
      exact hd i hi' j hj
    · rw [if_neg hi']
      exact hyAll j hj

theorem gen (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ) (hst : s ≠ t)
    (hs2 : Two N s t s) (ht2 : Two N s t t) :
    ∀ (k : ℕ) (Aset : Finset ℕ), Aset.card = k →
      (∀ v ∈ Aset, v ≠ s ∧ v ≠ t ∧ Two N s t v) →
      (∀ w ∈ Aset, ∀ y ∈ Aset, y ∈ N.getD w [] → rk w < rk y) →
      ∃ (f : ℕ → ℕ) (m : ℕ) (g : ℕ → ℕ) (m' : ℕ),
        Good N s t Aset s f m ∧ Good N s t Aset t g m' ∧ Disj f m g m' := by
  intro k
  induction k with
  | zero =>
    intro Aset hk _ _
    have hE : Aset = ∅ := Finset.card_eq_zero.1 hk
    subst hE
    obtain ⟨a, b, ha, hb, hab, has, hat, hbs, hbt⟩ := hs2
    obtain ⟨c, d, hc, hd, hcd, hcs, hct, hds, hdt⟩ := ht2
    obtain ⟨z, hz, hzs, hzt, hza⟩ : ∃ z, z ∈ N.getD t [] ∧ z ≠ s ∧ z ≠ t ∧ z ≠ a := by
      by_cases e : c = a
      · exact ⟨d, hd, hds, hdt, fun e2 => hcd (e.trans e2.symm)⟩
      · exact ⟨c, hc, hcs, hct, e⟩
    refine ⟨fun i => if i = 0 then s else a, 1, fun i => if i = 0 then t else z, 1,
      ⟨le_rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨le_rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      simpa using ha
    · intro i h0 hi; omega
    · simp
    · simpa using has
    · simpa using hat
    · intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hz
    · intro i h0 hi; omega
    · simp
    · simpa using hzs
    · simpa using hzt
    · intro i hi j hj
      rcases Nat.lt_or_ge i 1 with hi1 | hi1 <;> rcases Nat.lt_or_ge j 1 with hj1 | hj1
      · have h1 : i = 0 := by omega
        have h2 : j = 0 := by omega
        subst h1; subst h2; simpa using hst
      · have h1 : i = 0 := by omega
        have h2 : j = 1 := by omega
        subst h1; subst h2; simpa using hzs.symm
      · have h1 : i = 1 := by omega
        have h2 : j = 0 := by omega
        subst h1; subst h2; simpa using hat
      · have h1 : i = 1 := by omega
        have h2 : j = 1 := by omega
        subst h1; subst h2; simpa using hza.symm
  | succ k ih =>
    intro Aset hk hA hrk
    have hne : Aset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image Aset rk hne
    have hk' : (Aset.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨f, m, g, m', hf, hg, hd⟩ := ih (Aset.erase v) hk'
      (fun w hw => hA w (Finset.mem_of_mem_erase hw))
      (fun w hw y hy => hrk w (Finset.mem_of_mem_erase hw) y (Finset.mem_of_mem_erase hy))
    obtain ⟨_, _, hv2⟩ := hA v hv
    by_cases hfv : f m = v
    · obtain ⟨f', hf', hd', hg'⟩ := extend N s t rk Aset v hv hmax hrk hv2 s t (Or.inr rfl)
        f g m m' hf hfv hg hd
      exact ⟨f', m + 1, g, m', hf', hg', hd'⟩
    · by_cases hgv : g m' = v
      · obtain ⟨g', hg', hd', hf'⟩ := extend N s t rk Aset v hv hmax hrk hv2 t s (Or.inl rfl)
          g f m' m hg hgv hf (fun i hi j hj e => hd j hj i hi e.symm)
        exact ⟨f, m, g', m' + 1, hf', hg', fun i hi j hj e => hd' j hj i hi e.symm⟩
      · exact ⟨f, m, g, m', lift hf hfv, lift hg hgv, hd⟩

end PEqualNP.Outside.L_lib_28875

theorem PEqualNP.Outside.L_lib_28875 : (
  ∀ (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ),
    (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
    s < N.length → t < N.length → s ≠ t →
    (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
       x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
    (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → y ≠ s → y ≠ t →
       ¬ (s ∈ N.getD w [] ∧ t ∈ N.getD w []) → ¬ (s ∈ N.getD y [] ∧ t ∈ N.getD y []) → rk w < rk y) →
    ∃ (p q : ℕ → ℕ) (a b : ℕ), p 0 = s ∧ q 0 = t ∧ 0 < a ∧ 0 < b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i : ℕ, (p (i + a) = p i ∧ q (i + b) = q i)) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N s t rk hcl hs ht hst hdeg hrk
  have two_s : PEqualNP.Outside.L_lib_28875.Two N s t s := by
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxw, hyw, hzw⟩ := hdeg s hs
    exact PEqualNP.Outside.L_lib_28875.two_of N s t s x y z hx hy hz hxy hxz hyz (by omega)
  have two_t : PEqualNP.Outside.L_lib_28875.Two N s t t := by
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxw, hyw, hzw⟩ := hdeg t ht
    exact PEqualNP.Outside.L_lib_28875.two_of N s t t x y z hx hy hz hxy hxz hyz (by omega)
  set A := (Finset.range N.length).filter
    (fun w => w ≠ s ∧ w ≠ t ∧ ¬ (s ∈ N.getD w [] ∧ t ∈ N.getD w [])) with hAdef
  have hA : ∀ v ∈ A, v ≠ s ∧ v ≠ t ∧ PEqualNP.Outside.L_lib_28875.Two N s t v := by
    intro v hv
    rw [hAdef, Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvn, hvs, hvt, hvD⟩ := hv
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, -, -, -⟩ := hdeg v hvn
    refine ⟨hvs, hvt, PEqualNP.Outside.L_lib_28875.two_of N s t v x y z hx hy hz hxy hxz hyz ?_⟩
    rintro ⟨h1, h2⟩
    apply hvD
    constructor
    · rcases h1 with e | e | e
      · rw [← e]; exact hx
      · rw [← e]; exact hy
      · rw [← e]; exact hz
    · rcases h2 with e | e | e
      · rw [← e]; exact hx
      · rw [← e]; exact hy
      · rw [← e]; exact hz
  have hrkA : ∀ w ∈ A, ∀ y ∈ A, y ∈ N.getD w [] → rk w < rk y := by
    intro w hw y hy hwy
    rw [hAdef, Finset.mem_filter] at hw hy
    exact hrk w y hwy hw.2.1 hw.2.2.1 hy.2.1 hy.2.2.1 hw.2.2.2 hy.2.2.2
  obtain ⟨f, m, g, m', hf, hg, hd⟩ := PEqualNP.Outside.L_lib_28875.gen N s t rk hst two_s two_t A.card A rfl hA hrkA
  have ltp : ∀ (h : ℕ → ℕ) (k x : ℕ), PEqualNP.Outside.L_lib_28875.Good N s t A x h k → x < N.length →
      ∀ i, i ≤ k → h i < N.length := by
    intro h k x hg hx i
    induction i with
    | zero => intro _; rw [hg.2.1]; exact hx
    | succ i ih => intro hi; exact hcl (h i) (ih (by omega)) _ (hg.2.2.1 i (by omega))
  have endD : ∀ (h : ℕ → ℕ) (k x : ℕ), PEqualNP.Outside.L_lib_28875.Good N s t A x h k → h k < N.length →
      s ∈ N.getD (h k) [] ∧ t ∈ N.getD (h k) [] := by
    intro h k x hg hlt
    obtain ⟨-, -, -, -, hT, hTs, hTt⟩ := hg
    by_contra hc
    apply hT
    rw [hAdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, hTs, hTt, hc⟩
  have hfD := endD f m s hf (ltp f m s hf hs m le_rfl)
  have hgD := endD g m' t hg (ltp g m' t hg ht m' le_rfl)
  have per : ∀ (h : ℕ → ℕ) (k x : ℕ), PEqualNP.Outside.L_lib_28875.Good N s t A x h k → x ∈ N.getD (h k) [] →
      ∀ i, h ((i + 1) % (k + 1)) ∈ N.getD (h (i % (k + 1))) [] := by
    intro h k x hg hx i
    obtain ⟨hk1, h0, hE, -⟩ := hg
    have hr : i % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    rcases Nat.lt_or_ge (i % (k + 1)) k with hlt | hge
    · have e : (i + 1) % (k + 1) = i % (k + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e]
      exact hE _ hlt
    · have he : i % (k + 1) = k := by omega
      have e : (i + 1) % (k + 1) = 0 := by
        rw [Nat.add_mod, he, Nat.mod_eq_of_lt (show 1 < k + 1 by omega), Nat.mod_self]
      rw [e, he, h0]
      exact hx
  refine ⟨fun i => f (i % (m + 1)), fun i => g (i % (m' + 1)), m + 1, m' + 1, ?_, ?_,
    by omega, by omega, ?_, ?_, ?_⟩
  · show f (0 % (m + 1)) = s
    rw [Nat.zero_mod]
    exact hf.2.1
  · show g (0 % (m' + 1)) = t
    rw [Nat.zero_mod]
    exact hg.2.1
  · intro i
    exact ⟨per f m s hf hfD.1 i, per g m' t hg hgD.2 i⟩
  · intro i
    constructor
    · show f ((i + (m + 1)) % (m + 1)) = f (i % (m + 1))
      rw [Nat.add_mod_right]
    · show g ((i + (m' + 1)) % (m' + 1)) = g (i % (m' + 1))
      rw [Nat.add_mod_right]
  · intro i j
    have h1 := Nat.mod_lt i (show 0 < m + 1 by omega)
    have h2 := Nat.mod_lt j (show 0 < m' + 1 by omega)
    exact hd _ (by omega) _ (by omega)
