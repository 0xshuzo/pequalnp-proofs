import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24591

variable {V : Type}

def IsWalk (adj : V → V → Prop) (P : V → Prop) (s t : V) (m : ℕ) (p : ℕ → V) : Prop :=
  p 0 = s ∧ p m = t ∧ (∀ i, 0 < i → i < m → P (p i)) ∧ ∀ i, i < m → adj (p i) (p (i + 1))

lemma walk_shortcut (adj : V → V → Prop) (P : V → Prop) (s t : V) (m : ℕ) (p : ℕ → V)
    (h : IsWalk adj P s t m p) (i j : ℕ) (hij : i + 1 < j) (hj : j ≤ m)
    (ha : adj (p i) (p j)) : ∃ m' p', m' < m ∧ IsWalk adj P s t m' p' := by
  refine ⟨m - (j - i - 1), fun k => if k ≤ i then p k else p (k + (j - i - 1)), by omega,
    ?_, ?_, ?_, ?_⟩
  · simp [h.1]
  · have h1 : ¬ (m - (j - i - 1) ≤ i) := by omega
    simp only [h1, ite_false]
    rw [show m - (j - i - 1) + (j - i - 1) = m by omega]
    exact h.2.1
  · intro k hk0 hkm
    by_cases hki : k ≤ i
    · simp only [hki, ite_true]
      exact h.2.2.1 k hk0 (by omega)
    · simp only [hki, ite_false]
      exact h.2.2.1 _ (by omega) (by omega)
  · intro k hkm
    by_cases hki : k < i
    · have h1 : k ≤ i := by omega
      have h2 : k + 1 ≤ i := by omega
      simp only [h1, h2, ite_true]
      exact h.2.2.2 k (by omega)
    · by_cases hke : k = i
      · subst hke
        have h2 : ¬ (k + 1 ≤ k) := by omega
        simp only [le_refl, h2, ite_true, ite_false]
        rw [show k + 1 + (j - k - 1) = j by omega]
        exact ha
      · have h1 : ¬ k ≤ i := by omega
        have h2 : ¬ k + 1 ≤ i := by omega
        simp only [h1, h2, ite_false]
        rw [show k + 1 + (j - i - 1) = k + (j - i - 1) + 1 by omega]
        exact h.2.2.2 _ (by omega)

lemma exists_induced (adj : V → V → Prop) (P : V → Prop) (s t : V)
    (h : ∃ m p, IsWalk adj P s t m p) :
    ∃ m p, IsWalk adj P s t m p ∧ (∀ i j, i + 1 < j → j ≤ m → ¬ adj (p i) (p j)) ∧
      (∀ i j, i < j → j ≤ m → p i ≠ p j) := by
  classical
  obtain ⟨p, hp⟩ := Nat.find_spec h
  have hmin : ∀ m' p', m' < Nat.find h → ¬ IsWalk adj P s t m' p' :=
    fun m' p' hlt hw => Nat.find_min h hlt ⟨p', hw⟩
  have hch : ∀ i j, i + 1 < j → j ≤ Nat.find h → ¬ adj (p i) (p j) := by
    intro i j hij hj ha
    obtain ⟨m', p', hlt, hw⟩ := walk_shortcut adj P s t _ p hp i j hij hj ha
    exact hmin m' p' hlt hw
  refine ⟨_, p, hp, hch, ?_⟩
  intro i j hij hj he
  by_cases hjm : j < Nat.find h
  · exact hch i (j + 1) (by omega) (by omega) (he ▸ hp.2.2.2 j hjm)
  · have hje : j = Nat.find h := by omega
    refine hmin i p (by omega) ⟨hp.1, ?_, fun k hk0 hki => hp.2.2.1 k hk0 (by omega),
      fun k hk => hp.2.2.2 k (by omega)⟩
    rw [he, hje]
    exact hp.2.1

def R (adj : V → V → Prop) (T : Finset V) (x y : V) : Prop := adj x y ∧ x ∈ T ∧ y ∈ T

lemma R_symm (adj : V → V → Prop) (hs : ∀ u v, adj u v → adj v u) (T : Finset V) (x y : V)
    (h : Relation.ReflTransGen (R adj T) x y) : Relation.ReflTransGen (R adj T) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hs _ _ hbc.1, hbc.2.2, hbc.2.1⟩ ih

lemma rtg_mem (adj : V → V → Prop) (T : Finset V) (a x : V) (ha : a ∈ T)
    (h : Relation.ReflTransGen (R adj T) a x) : x ∈ T := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.2

lemma rtg_walk (adj : V → V → Prop) (T : Finset V) (x y : V)
    (h : Relation.ReflTransGen (R adj T) x y) :
    ∃ (m : ℕ) (p : ℕ → V), p 0 = x ∧ p m = y ∧ (∀ i, i ≤ m → Relation.ReflTransGen (R adj T) x (p i)) ∧
      ∀ i, i < m → adj (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => Relation.ReflTransGen.refl, by omega⟩
  | @tail b c hab hbc ih =>
    obtain ⟨m, p, h0, hm, hr, ha⟩ := ih
    refine ⟨m + 1, fun k => if k ≤ m then p k else c, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases him : i ≤ m
      · simp only [him, ite_true]
        exact hr i him
      · simp only [him, ite_false]
        exact hab.tail hbc
    · intro i hi
      by_cases him : i < m
      · have h1 : i ≤ m := by omega
        have h2 : i + 1 ≤ m := by omega
        simp only [h1, h2, ite_true]
        exact ha i him
      · have h1 : i = m := by omega
        subst h1
        have h2 : ¬ (i + 1 ≤ i) := by omega
        simp only [le_refl, h2, ite_true, ite_false]
        rw [hm]
        exact hbc.1

lemma conn_walk (adj : V → V → Prop) (hs : ∀ u v, adj u v → adj v u) (T : Finset V)
    (P : V → Prop) (s t y1 y2 : V) (h : Relation.ReflTransGen (R adj T) y1 y2)
    (h1 : adj y1 s) (h2 : adj y2 t)
    (hP : ∀ z, Relation.ReflTransGen (R adj T) y1 z → P z) :
    ∃ m p, IsWalk adj P s t m p := by
  obtain ⟨m, p, h0, hm, hr, ha⟩ := rtg_walk adj T y1 y2 h
  refine ⟨m + 2, fun k => if k = 0 then s else if k ≤ m + 1 then p (k - 1) else t,
    ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro i hi0 him
    have h3 : i ≠ 0 := by omega
    have h4 : i ≤ m + 1 := by omega
    simp only [h3, h4, ite_true, ite_false]
    exact hP _ (hr _ (by omega))
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.sub_self]
      have h4 : 1 ≤ m + 1 := by omega
      simp only [h4, ite_true]
      rw [h0]
      exact hs _ _ h1
    · by_cases him : i ≤ m
      · have h3 : i + 1 ≠ 0 := by omega
        have h4 : i ≤ m + 1 := by omega
        have h5 : i + 1 ≤ m + 1 := by omega
        simp only [hi0, h3, h4, h5, ite_true, ite_false]
        rw [show i + 1 - 1 = i - 1 + 1 by omega]
        exact ha _ (by omega)
      · have h3 : i + 1 ≠ 0 := by omega
        have h4 : i ≤ m + 1 := by omega
        have h5 : ¬ (i + 1 ≤ m + 1) := by omega
        simp only [hi0, h3, h4, h5, ite_true, ite_false]
        rw [show i - 1 = m by omega, hm]
        exact h2

lemma no_cycle (adj : V → V → Prop) (_hirr : ∀ u, ¬ adj u u) (hs : ∀ u v, adj u v → adj v u)
    (hch : ∀ (k : ℕ) (c : ℕ → V), 4 ≤ k →
      (∀ i j : ℕ, i < k → j < k → c i = c j → i = j) →
      (∀ i : ℕ, i < k → adj (c i) (c ((i + 1) % k))) →
      ∃ i j : ℕ, i + 1 < j ∧ j < k ∧ ¬ (i = 0 ∧ j + 1 = k) ∧ adj (c i) (c j))
    (PA PB : V → Prop) (s t : V) (hne : s ≠ t) (hst : ¬ adj s t)
    (hAB : ∀ x y, PA x → PB y → ¬ adj x y) (hdisj : ∀ x, PA x → ¬ PB x)
    (hsB : ¬ PB s) (htB : ¬ PB t)
    (hA : ∃ m p, IsWalk adj PA s t m p) (hB : ∃ m p, IsWalk adj PB s t m p) : False := by
  obtain ⟨m, p, hp, hpc, hpi⟩ := exists_induced adj PA s t hA
  obtain ⟨l, q, hq, hqc, hqi⟩ := exists_induced adj PB s t hB
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · exfalso
      have : m = 0 ∨ m = 1 := by omega
      rcases this with h0 | h1
      · subst h0
        exact hne (hp.1.symm.trans hp.2.1)
      · subst h1
        have := hp.2.2.2 0 (by omega)
        rw [hp.1, hp.2.1] at this
        exact hst this
    · exact h
  have hl2 : 2 ≤ l := by
    rcases Nat.lt_or_ge l 2 with h | h
    · exfalso
      have : l = 0 ∨ l = 1 := by omega
      rcases this with h0 | h1
      · subst h0
        exact hne (hq.1.symm.trans hq.2.1)
      · subst h1
        have := hq.2.2.2 0 (by omega)
        rw [hq.1, hq.2.1] at this
        exact hst this
    · exact h
  have hpB : ∀ i, i ≤ m → ¬ PB (p i) := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0, hp.1]
      exact hsB
    · by_cases him : i = m
      · rw [him, hp.2.1]
        exact htB
      · exact hdisj _ (hp.2.2.1 i (by omega) (by omega))
  have hcdef : ∀ i, (fun i => if i ≤ m then p i else q (m + l - i)) i =
      if i ≤ m then p i else q (m + l - i) := fun _ => rfl
  have hinj : ∀ i j, i < j → j < m + l →
      (fun i => if i ≤ m then p i else q (m + l - i)) i ≠
      (fun i => if i ≤ m then p i else q (m + l - i)) j := by
    intro i j hij hj
    rw [hcdef, hcdef]
    by_cases hjm : j ≤ m
    · have him : i ≤ m := by omega
      simp only [him, hjm, ite_true]
      exact hpi i j hij hjm
    · by_cases him : i ≤ m
      · simp only [him, hjm, ite_true, ite_false]
        intro he
        apply hpB i him
        rw [he]
        exact hq.2.2.1 _ (by omega) (by omega)
      · simp only [him, hjm, ite_false]
        exact fun he => hqi (m + l - j) (m + l - i) (by omega) (by omega) he.symm
  obtain ⟨i, j, hij, hjk, hnot, hadj⟩ := hch (m + l)
    (fun i => if i ≤ m then p i else q (m + l - i)) (by omega)
    (by
      intro i j hi hj he
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact hinj i j h hj he
      · exact hinj j i h hi he.symm)
    (by
      intro i hi
      by_cases him : i < m
      · have h1 : i ≤ m := by omega
        have h2 : (i + 1) % (m + l) ≤ m := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [h1, h2, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]
        exact hp.2.2.2 i him
      · by_cases hie : i = m
        · subst hie
          have h2 : ¬ ((i + 1) % (i + l) ≤ i) := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          simp only [le_refl, h2, ite_true, ite_false]
          rw [Nat.mod_eq_of_lt (by omega), hp.2.1, ← hq.2.1,
            show i + l - (i + 1) = l - 1 by omega]
          have := hq.2.2.2 (l - 1) (by omega)
          rw [show l - 1 + 1 = l by omega] at this
          exact hs _ _ this
        · by_cases hil : i + 1 = m + l
          · have h1 : ¬ i ≤ m := by omega
            simp only [h1, hil, Nat.mod_self, Nat.zero_le, ite_true, ite_false]
            rw [hp.1, ← hq.1, show m + l - i = 0 + 1 by omega]
            exact hs _ _ (hq.2.2.2 0 (by omega))
          · have h1 : ¬ i ≤ m := by omega
            have h2 : ¬ ((i + 1) % (m + l) ≤ m) := by
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            simp only [h1, h2, ite_false]
            rw [Nat.mod_eq_of_lt (by omega)]
            have := hq.2.2.2 (m + l - (i + 1)) (by omega)
            rw [show m + l - (i + 1) + 1 = m + l - i by omega] at this
            exact hs _ _ this)
  by_cases hjm : j ≤ m
  · have him : i ≤ m := by omega
    simp only [him, hjm, ite_true] at hadj
    exact hpc i j hij hjm hadj
  · by_cases him : i ≤ m
    · simp only [him, hjm, ite_true, ite_false] at hadj
      by_cases hi0 : i = 0
      · rw [hi0, hp.1, ← hq.1] at hadj
        exact hqc 0 (m + l - j) (by omega) (by omega) hadj
      · by_cases hie : i = m
        · rw [hie, hp.2.1, ← hq.2.1] at hadj
          exact hqc (m + l - j) l (by omega) (by omega) (hs _ _ hadj)
        · exact hAB _ _ (hp.2.2.1 i (by omega) (by omega))
            (hq.2.2.1 (m + l - j) (by omega) (by omega)) hadj
    · simp only [him, hjm, ite_false] at hadj
      exact hqc (m + l - j) (m + l - i) (by omega) (by omega) (hs _ _ hadj)

lemma nbr [DecidableEq V] (adj : V → V → Prop) (T : Finset V) (s a b : V)
    (h : Relation.ReflTransGen (R adj (insert s T)) a b) (haT : a ∈ T)
    (hn : ¬ Relation.ReflTransGen (R adj T) a b) :
    ∃ y, Relation.ReflTransGen (R adj T) a y ∧ adj y s := by
  by_contra hno
  apply hn
  clear hn
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b' c _ hbc ih =>
    have hb' := rtg_mem adj T a b' haT ih
    rcases Finset.mem_insert.1 hbc.2.2 with hc | hc
    · exact absurd ⟨b', ih, hc ▸ hbc.1⟩ hno
    · exact ih.tail ⟨hbc.1, hb', hc⟩

def Simp (adj : V → V → Prop) (W : Finset V) (x : V) : Prop :=
  ∀ u ∈ W, ∀ w ∈ W, u ≠ w → adj x u → adj x w → adj u w

def Claim (adj : V → V → Prop) (W : Finset V) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, x ≠ y → adj x y) ∨
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ adj x y ∧ Simp adj W x ∧ Simp adj W y

lemma side [DecidableEq V] (adj : V → V → Prop) (W T : Finset V) (hTW : T ⊆ W) (a b : V)
    (haT : a ∈ T) (hbT : b ∈ T) (hsep : ¬ Relation.ReflTransGen (R adj T) a b)
    (hclq : ∀ s ∈ W, s ∉ T → ∀ t ∈ W, t ∉ T → s ≠ t → adj s t)
    (ih : ∀ W' ⊂ W, Claim adj W') :
    ∃ x ∈ T, Relation.ReflTransGen (R adj T) a x ∧ Simp adj W x := by
  classical
  have hWA : W.filter (fun x => x ∉ T ∨ Relation.ReflTransGen (R adj T) a x) ⊂ W := by
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨b, hTW hbT, ?_⟩
    intro hb
    rcases (Finset.mem_filter.1 hb).2 with h | h
    · exact h hbT
    · exact hsep h
  have hnb : ∀ x, Relation.ReflTransGen (R adj T) a x → ∀ u ∈ W, adj x u →
      u ∈ W.filter (fun x => x ∉ T ∨ Relation.ReflTransGen (R adj T) a x) := by
    intro x hx u hu hxu
    refine Finset.mem_filter.2 ⟨hu, ?_⟩
    by_cases huT : u ∈ T
    · exact Or.inr (hx.tail ⟨hxu, rtg_mem adj T a x haT hx, huT⟩)
    · exact Or.inl huT
  have hsimp : ∀ x, Relation.ReflTransGen (R adj T) a x →
      Simp adj (W.filter (fun x => x ∉ T ∨ Relation.ReflTransGen (R adj T) a x)) x →
      Simp adj W x := by
    intro x hx hsx u hu w hw huw hxu hxw
    exact hsx u (hnb x hx u hu hxu) w (hnb x hx w hw hxw) huw hxu hxw
  rcases ih _ hWA with hc | ⟨x, hx, y, hy, hxy, hnadj, hsx, hsy⟩
  · refine ⟨a, haT, Relation.ReflTransGen.refl, hsimp a Relation.ReflTransGen.refl ?_⟩
    intro u hu w hw huw _ _
    exact hc u hu w hw huw
  · by_cases hxT : x ∈ T
    · rcases (Finset.mem_filter.1 hx).2 with h | h
      · exact absurd hxT h
      · exact ⟨x, hxT, h, hsimp x h hsx⟩
    · by_cases hyT : y ∈ T
      · rcases (Finset.mem_filter.1 hy).2 with h | h
        · exact absurd hyT h
        · exact ⟨y, hyT, h, hsimp y h hsy⟩
      · exact absurd (hclq x (Finset.mem_filter.1 hx).1 hxT y (Finset.mem_filter.1 hy).1 hyT hxy)
          hnadj

lemma key [DecidableEq V] (adj : V → V → Prop) (hirr : ∀ u, ¬ adj u u)
    (hs : ∀ u v, adj u v → adj v u)
    (hch : ∀ (k : ℕ) (c : ℕ → V), 4 ≤ k →
      (∀ i j : ℕ, i < k → j < k → c i = c j → i = j) →
      (∀ i : ℕ, i < k → adj (c i) (c ((i + 1) % k))) →
      ∃ i j : ℕ, i + 1 < j ∧ j < k ∧ ¬ (i = 0 ∧ j + 1 = k) ∧ adj (c i) (c j))
    (W : Finset V) : Claim adj W := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases hcl : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → adj x y
    · exact Or.inl hcl
    · right
      push Not at hcl
      obtain ⟨a, haW, b, hbW, hab, hnab⟩ := hcl
      have hne : ((W.powerset).filter (fun T => a ∈ T ∧ b ∈ T ∧
          ¬ Relation.ReflTransGen (R adj T) a b)).Nonempty := by
        refine ⟨{a, b}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, by simp, by simp, ?_⟩⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with h | h
          · exact h ▸ haW
          · exact (Finset.mem_singleton.1 h) ▸ hbW
        · intro h
          rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hac, _⟩
          · exact hab h
          · rcases Finset.mem_insert.1 hac.2.2 with hc | hc
            · exact hirr a (hc ▸ hac.1)
            · exact hnab ((Finset.mem_singleton.1 hc) ▸ hac.1)
      obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card hne
      obtain ⟨hTW, haT, hbT, hsep⟩ := Finset.mem_filter.1 hT
      have hTW := Finset.mem_powerset.1 hTW
      have hsymm := fun {x y : V} => R_symm adj hs T x y
      have hsep' : ¬ Relation.ReflTransGen (R adj T) b a := fun h => hsep (hsymm h)
      have hext : ∀ s ∈ W, s ∉ T → Relation.ReflTransGen (R adj (insert s T)) a b := by
        intro s hsW hsT
        by_contra hno
        have hmem : insert s T ∈ (W.powerset).filter (fun T => a ∈ T ∧ b ∈ T ∧
            ¬ Relation.ReflTransGen (R adj T) a b) :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hsW hTW),
            Finset.mem_insert_of_mem haT, Finset.mem_insert_of_mem hbT, hno⟩
        have := hmax _ hmem
        rw [Finset.card_insert_of_notMem hsT] at this
        omega
      have hnA : ∀ s ∈ W, s ∉ T → ∃ y, Relation.ReflTransGen (R adj T) a y ∧ adj y s :=
        fun s hsW hsT => nbr adj T s a b (hext s hsW hsT) haT hsep
      have hnB : ∀ s ∈ W, s ∉ T → ∃ y, Relation.ReflTransGen (R adj T) b y ∧ adj y s :=
        fun s hsW hsT => nbr adj T s b a
          (R_symm adj hs (insert s T) a b (hext s hsW hsT))
          hbT hsep'
      have hclq : ∀ s ∈ W, s ∉ T → ∀ t ∈ W, t ∉ T → s ≠ t → adj s t := by
        intro s hsW hsT t htW htT hst
        by_contra hnst
        obtain ⟨ya1, hya1, hya1s⟩ := hnA s hsW hsT
        obtain ⟨ya2, hya2, hya2t⟩ := hnA t htW htT
        obtain ⟨yb1, hyb1, hyb1s⟩ := hnB s hsW hsT
        obtain ⟨yb2, hyb2, hyb2t⟩ := hnB t htW htT
        refine no_cycle adj hirr hs hch (Relation.ReflTransGen (R adj T) a)
          (Relation.ReflTransGen (R adj T) b) s t hst hnst ?_ ?_ ?_ ?_ ?_ ?_
        · intro x y hx hy hxy
          exact hsep ((hx.tail ⟨hxy, rtg_mem adj T a x haT hx, rtg_mem adj T b y hbT hy⟩).trans
            (hsymm hy))
        · intro x hx hy
          exact hsep (hx.trans (hsymm hy))
        · exact fun h => hsT (rtg_mem adj T b s hbT h)
        · exact fun h => htT (rtg_mem adj T b t hbT h)
        · exact conn_walk adj hs T _ s t ya1 ya2 ((hsymm hya1).trans hya2) hya1s hya2t
            (fun z hz => hya1.trans hz)
        · exact conn_walk adj hs T _ s t yb1 yb2 ((hsymm hyb1).trans hyb2) hyb1s hyb2t
            (fun z hz => hyb1.trans hz)
      obtain ⟨xa, hxaT, hxa, hsa⟩ := side adj W T hTW a b haT hbT hsep hclq ih
      obtain ⟨xb, hxbT, hxb, hsb⟩ := side adj W T hTW b a hbT haT hsep' hclq ih
      refine ⟨xa, hTW hxaT, xb, hTW hxbT, ?_, ?_, hsa, hsb⟩
      · intro he
        exact hsep (hxa.trans (hsymm (he ▸ hxb)))
      · intro hadj
        exact hsep ((hxa.tail ⟨hadj, hxaT, hxbT⟩).trans (hsymm hxb))

end PEqualNP.Outside.L_lib_24591

theorem PEqualNP.Outside.L_lib_24591 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool), 1 ≤ n →
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
  (∀ (k : ℕ) (c : ℕ → Fin n), 4 ≤ k →
    (∀ i j : ℕ, i < k → j < k → c i = c j → i = j) →
    (∀ i : ℕ, i < k → adj (c i) (c ((i + 1) % k)) = true) →
    ∃ i j : ℕ, i + 1 < j ∧ j < k ∧ ¬ (i = 0 ∧ j + 1 = k) ∧ adj (c i) (c j) = true) →
  ∃ v : Fin n, ∀ u w : Fin n, u ≠ w → adj v u = true → adj v w = true → adj u w = true) := by
  intro n adj hn hirr hs hch
  have hk := PEqualNP.Outside.L_lib_24591.key (fun u v => adj u v = true)
    (fun u h => by rw [hirr u] at h; exact Bool.false_ne_true h)
    (fun u v h => by rw [hs v u]; exact h) hch Finset.univ
  rcases hk with hc | ⟨x, _, y, _, _, _, hsx, _⟩
  · exact ⟨⟨0, hn⟩, fun u w huw _ _ => hc u (Finset.mem_univ u) w (Finset.mem_univ w) huw⟩
  · exact ⟨x, fun u w huw hu hw => hsx u (Finset.mem_univ u) w (Finset.mem_univ w) huw hu hw⟩
