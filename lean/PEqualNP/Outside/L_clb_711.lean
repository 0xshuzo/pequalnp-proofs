import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_711_aux

open PEqualNP.CircuitLowerBounds

def T : List Nat := [4241280204, 4205488810, 4287137928, 4177037448, 4169726088]

def mem (f : Nat) : List Nat → Bool
  | [] => false
  | h :: r => Nat.beq h f || mem f r

def missing (L : List Nat) : List Nat := T.filter (fun t => !mem t L)

def anyPair (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: r => r.any (p x) || anyPair p r

def genPair (t : Nat) (L : List Nat) : Bool :=
  anyPair (fun x y => Nat.beq (Nat.land x y) t || Nat.beq (Nat.lor x y) t) L

def findGen (L : List Nat) : List Nat → Option Nat
  | [] => none
  | t :: r => if genPair t L then some t else findGen L r

def lastok (f : Nat) (L M : List Nat) : Bool :=
  M.any (fun t => L.any (fun y => Nat.beq (Nat.land f y) t || Nat.beq (Nat.lor f y) t))

def chk (k : Nat) (L M : List Nat) (f : Nat) : Bool :=
  !mem f L && !Nat.beq f 0 && (Nat.blt M.length k || lastok f L M)

def search : Nat → List Nat → List Nat → Nat → Bool
  | 0, N, O, _ => (missing (N ++ O)).isEmpty
  | k+1, N, O, thr =>
    match missing (N ++ O) with
    | [] => true
    | m :: M =>
      match findGen (N ++ O) (m :: M) with
      | some t => search k (t :: N) O thr
      | none => Nat.ble (m :: M).length k &&
        (N.any (fun x => (N ++ O).any (fun y =>
            (chk k (N ++ O) (m :: M) (Nat.land x y) &&
              search k [Nat.land x y] (N ++ O) (Nat.land x y)) ||
            (chk k (N ++ O) (m :: M) (Nat.lor x y) &&
              search k [Nat.lor x y] (N ++ O) (Nat.lor x y)))) ||
         anyPair (fun x y =>
            (Nat.blt thr (Nat.land x y) && (chk k (N ++ O) (m :: M) (Nat.land x y) &&
              search k [Nat.land x y] (N ++ O) (Nat.land x y))) ||
            (Nat.blt thr (Nat.lor x y) && (chk k (N ++ O) (m :: M) (Nat.lor x y) &&
              search k [Nat.lor x y] (N ++ O) (Nat.lor x y)))) O)

lemma land_comm (a b : Nat) : Nat.land a b = Nat.land b a := Nat.and_comm a b
lemma lor_comm (a b : Nat) : Nat.lor a b = Nat.lor b a := Nat.or_comm a b
lemma land_self (a : Nat) : Nat.land a a = a := Nat.and_self a
lemma lor_self (a : Nat) : Nat.lor a a = a := Nat.or_self a
lemma land_zero (a : Nat) : Nat.land a 0 = 0 := Nat.and_zero a
lemma zero_land (a : Nat) : Nat.land 0 a = 0 := Nat.zero_and a
lemma lor_zero (a : Nat) : Nat.lor a 0 = a := Nat.or_zero a
lemma zero_lor (a : Nat) : Nat.lor 0 a = a := Nat.zero_or a

lemma beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

lemma mem_iff (f : Nat) (L : List Nat) : mem f L = true ↔ f ∈ L := by
  induction L with
  | nil => simp [mem]
  | cons h r ih =>
    simp only [mem, Bool.or_eq_true, beq_true_iff, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

lemma mem_missing (t : Nat) (L : List Nat) : t ∈ missing L ↔ t ∈ T ∧ t ∉ L := by
  unfold missing
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [(mem_iff t L).mpr h] at h2
    simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hm : mem t L with
    | false => rfl
    | true => exact absurd ((mem_iff t L).mp hm) h2

lemma T_nodup : T.Nodup := by decide
lemma T_ne_zero : ∀ t ∈ T, t ≠ 0 := by decide

lemma missing_nodup (L : List Nat) : (missing L).Nodup := T_nodup.filter _

lemma anyPair_exists (p : Nat → Nat → Bool) (L : List Nat) (h : anyPair p L = true) :
    ∃ a ∈ L, ∃ b ∈ L, p a b = true := by
  induction L with
  | nil => simp [anyPair] at h
  | cons x r ih =>
    simp only [anyPair, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨y, hy, hp⟩ | h
    · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ hy, hp⟩
    · obtain ⟨a, ha, b, hb, hp⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hp⟩

lemma anyPair_of (p : Nat → Nat → Bool) (hsym : ∀ x y, p x y = p y x) (L : List Nat)
    (a b : Nat) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) (hp : p a b = true) :
    anyPair p L = true := by
  induction L with
  | nil => simp at ha
  | cons x r ih =>
    simp only [anyPair, Bool.or_eq_true, List.any_eq_true]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl ⟨b, hb', hp⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inl ⟨a, ha', by rw [hsym]; exact hp⟩
      · exact Or.inr (ih ha' hb')

def Gen (L : List Nat) (t : Nat) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, t = Nat.land a b ∨ t = Nat.lor a b

lemma genPair_iff (t : Nat) (L : List Nat) (ht : t ∉ L) : genPair t L = true ↔ Gen L t := by
  unfold genPair Gen
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hp⟩ := anyPair_exists _ _ h
    simp only [Bool.or_eq_true, beq_true_iff] at hp
    exact ⟨a, ha, b, hb, hp.imp Eq.symm Eq.symm⟩
  · rintro ⟨a, ha, b, hb, hp⟩
    have hab : a ≠ b := by
      rintro rfl
      rw [land_self, lor_self] at hp
      rcases hp with rfl | rfl <;> exact ht ha
    refine anyPair_of _ ?_ L a b ha hb hab ?_
    · intro x y
      rw [land_comm x y, lor_comm x y]
    · simp only [Bool.or_eq_true, beq_true_iff]
      exact hp.imp Eq.symm Eq.symm

lemma findGen_some (L M : List Nat) (t : Nat) (h : findGen L M = some t) :
    t ∈ M ∧ genPair t L = true := by
  induction M with
  | nil => simp [findGen] at h
  | cons m r ih =>
    simp only [findGen] at h
    split at h
    · rename_i hg
      cases h
      exact ⟨List.mem_cons_self, hg⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

lemma findGen_none (L M : List Nat) (h : findGen L M = none) :
    ∀ t ∈ M, genPair t L = false := by
  induction M with
  | nil => simp
  | cons m r ih =>
    simp only [findGen] at h
    split at h
    · cases h
    · rename_i hg
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simpa using hg
      · exact ih h t ht'

lemma lastok_of (f : Nat) (L M : List Nat) (t y : Nat) (ht : t ∈ M) (hy : y ∈ L)
    (h : t = Nat.land f y ∨ t = Nat.lor f y) : lastok f L M = true := by
  unfold lastok
  simp only [List.any_eq_true, Bool.or_eq_true, beq_true_iff]
  exact ⟨t, ht, y, hy, h.imp Eq.symm Eq.symm⟩

def ops (L : List Nat) (v : Nat) : Prop :=
  ∃ a b, (a ∈ L ∨ a = 0) ∧ (b ∈ L ∨ b = 0) ∧ (v = Nat.land a b ∨ v = Nat.lor a b)

def Valid : List Nat → List Nat → Prop
  | _, [] => True
  | L, v :: r => ops L v ∧ Valid (L ++ [v]) r

lemma ops_mono {L' L : List Nat} (h : ∀ x ∈ L', x ∈ L ∨ x = 0) {v : Nat} (hv : ops L' v) :
    ops L v := by
  obtain ⟨a, b, ha, hb, hab⟩ := hv
  refine ⟨a, b, ?_, ?_, hab⟩
  · rcases ha with ha | ha
    · exact h a ha
    · exact Or.inr ha
  · rcases hb with hb | hb
    · exact h b hb
    · exact Or.inr hb

lemma valid_mono : ∀ (s : List Nat) (L' L : List Nat), (∀ x ∈ L', x ∈ L ∨ x = 0) →
    Valid L' s → Valid L s
  | [], _, _, _, _ => trivial
  | v :: r, L', L, h, hv => by
    refine ⟨ops_mono h hv.1, valid_mono r (L' ++ [v]) (L ++ [v]) ?_ hv.2⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases h x hx with h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr h1
    · exact Or.inl (List.mem_append_right _ hx)

lemma gen_of_ops {L : List Nat} {f : Nat} (h : ops L f) (hL : f ∉ L) (h0 : f ≠ 0) : Gen L f := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact ⟨a, ha, b, hb, hab⟩
    · rw [land_zero, lor_zero] at hab
      rcases hab with rfl | rfl
      · exact absurd rfl h0
      · exact absurd ha hL
  · rw [zero_land, zero_lor] at hab
    rcases hab with rfl | rfl
    · exact absurd rfl h0
    · rcases hb with hb | rfl
      · exact absurd hb hL
      · exact absurd rfl h0

lemma ops_of_gen {L : List Nat} {f : Nat} (h : Gen L f) : ops L f := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, b, Or.inl ha, Or.inl hb, hab⟩

lemma valid_filter : ∀ (s : List Nat) (L : List Nat) (f : Nat), Valid L s → ops L f →
    Valid (f :: L) (s.filter (fun x => decide (x ≠ f)))
  | [], _, _, _, _ => trivial
  | h :: r, L, f, hv, hf => by
    have ih := valid_filter r (L ++ [h]) f hv.2
      (ops_mono (fun x hx => Or.inl (List.mem_append_left _ hx)) hf)
    by_cases hh : h = f
    · subst hh
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false]
      refine valid_mono _ _ _ ?_ ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · rw [List.mem_singleton.mp hx]
          exact Or.inl List.mem_cons_self
    · simp only [List.filter_cons, ne_eq, hh, not_false_eq_true, decide_true, ite_true]
      exact ⟨ops_mono (fun x hx => Or.inl (List.mem_cons_of_mem _ hx)) hv.1, ih⟩

lemma first_new : ∀ (s : List Nat) (L : List Nat) (t : Nat), Valid L s → t ∈ s → t ∉ L → t ≠ 0 →
    ∃ f ∈ s, f ∉ L ∧ f ≠ 0 ∧ ops L f
  | [], _, _, _, ht, _, _ => by simp at ht
  | h :: r, L, t, hv, ht, htL, ht0 => by
    by_cases hnew : h ∉ L ∧ h ≠ 0
    · exact ⟨h, List.mem_cons_self, hnew.1, hnew.2, hv.1⟩
    · have hold : h ∈ L ∨ h = 0 := by
        by_cases h1 : h ∈ L
        · exact Or.inl h1
        · by_cases h2 : h = 0
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ hnew
      have hv' : Valid L r := by
        refine valid_mono r _ _ ?_ hv.2
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl hx
        · rw [List.mem_singleton.mp hx]
          exact hold
      have htr : t ∈ r := by
        rcases List.mem_cons.mp ht with rfl | ht'
        · rcases hold with h1 | h1
          · exact absurd h1 htL
          · exact absurd h1 ht0
        · exact ht'
      obtain ⟨f, hf, h1, h2, h3⟩ := first_new r L t hv' htr htL ht0
      exact ⟨f, List.mem_cons_of_mem _ hf, h1, h2, h3⟩

def Sol (k : Nat) (N O : List Nat) (thr : Nat) : Prop :=
  ∃ seq, Valid (N ++ O) seq ∧ seq.length ≤ k ∧ (∀ t ∈ T, t ∈ N ++ O ∨ t ∈ seq) ∧
    ∀ x ∈ seq, x ∉ N ++ O → x ≠ 0 → Gen O x → thr < x

lemma filter_len_lt (s : List Nat) (f : Nat) (hf : f ∈ s) :
    (s.filter (fun x => decide (x ≠ f))).length < s.length := by
  induction s with
  | nil => simp at hf
  | cons h r ih =>
    by_cases hh : h = f
    · subst hh
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false]
      have := List.length_filter_le (fun x => decide (¬x = h)) r
      simp only [List.length_cons]
      simpa using Nat.lt_succ_of_le this
    · have hf' : f ∈ r := by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact absurd rfl hh
        · exact h1
      simp only [List.filter_cons, ne_eq, hh, not_false_eq_true, decide_true, ite_true,
        List.length_cons]
      exact Nat.succ_lt_succ (ih hf')

lemma sol_target {k : Nat} {N O : List Nat} {thr t : Nat} (h : Sol (k + 1) N O thr)
    (ht : t ∈ T) (htL : t ∉ N ++ O) (hg : Gen (N ++ O) t) : Sol k (t :: N) O thr := by
  obtain ⟨seq, hv, hlen, htar, hex⟩ := h
  have hts : t ∈ seq := (htar t ht).resolve_left htL
  refine ⟨seq.filter (fun x => decide (x ≠ t)), valid_filter seq _ t hv (ops_of_gen hg), ?_, ?_, ?_⟩
  · have := filter_len_lt seq t hts
    omega
  · intro u hu
    by_cases hut : u = t
    · subst hut
      exact Or.inl List.mem_cons_self
    · rcases htar u hu with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (List.mem_filter.mpr ⟨h1, by simpa using hut⟩)
  · intro x hx hxL hx0 hgen
    exact hex x (List.mem_filter.mp hx).1 (fun hh => hxL (List.mem_cons_of_mem _ hh)) hx0 hgen

lemma sol_free {k : Nat} {N O : List Nat} {thr : Nat} (h : Sol (k + 1) N O thr)
    (hm : ∃ t ∈ T, t ∉ N ++ O) :
    ∃ f, f ∉ N ++ O ∧ f ≠ 0 ∧ Gen (N ++ O) f ∧ (Gen O f → thr < f) ∧ Sol k [f] (N ++ O) f := by
  classical
  obtain ⟨seq, hv, hlen, htar, hex⟩ := h
  obtain ⟨t, ht, htL⟩ := hm
  have hts : t ∈ seq := (htar t ht).resolve_left htL
  have hexP : ∃ f, f ∈ seq ∧ f ∉ N ++ O ∧ f ≠ 0 ∧ ops (N ++ O) f := by
    obtain ⟨f, h1, h2, h3, h4⟩ := first_new seq _ t hv hts htL (T_ne_zero t ht)
    exact ⟨f, h1, h2, h3, h4⟩
  obtain ⟨hf1, hf2, hf3, hf4⟩ := Nat.find_spec hexP
  have hmin : ∀ x, x ∈ seq → x ∉ N ++ O → x ≠ 0 → ops (N ++ O) x → Nat.find hexP ≤ x :=
    fun x a b c d => Nat.find_min' hexP ⟨a, b, c, d⟩
  generalize Nat.find hexP = f at hf1 hf2 hf3 hf4 hmin
  refine ⟨f, hf2, hf3, gen_of_ops hf4 hf2 hf3, fun hg => hex f hf1 hf2 hf3 hg, ?_⟩
  refine ⟨seq.filter (fun x => decide (x ≠ f)), valid_filter seq _ f hv hf4, ?_, ?_, ?_⟩
  · have := filter_len_lt seq f hf1
    omega
  · intro u hu
    by_cases hut : u = f
    · subst hut
      exact Or.inl List.mem_cons_self
    · rcases htar u hu with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (List.mem_filter.mpr ⟨h1, by simpa using hut⟩)
  · intro x hx hxL hx0 hgen
    have hx' := List.mem_filter.mp hx
    have hne : x ≠ f := by simpa using hx'.2
    have hle := hmin x hx'.1 (fun hh => hxL (List.mem_cons_of_mem _ hh)) hx0 (ops_of_gen hgen)
    omega

lemma sol_count {k : Nat} {L : List Nat} {f : Nat} (h : Sol k [f] L f)
    (hfM : f ∉ missing L) : (missing L).length ≤ k := by
  obtain ⟨seq, hv, hlen, htar, hex⟩ := h
  have hsub : missing L ⊆ seq := by
    intro t ht
    have ht' := (mem_missing t L).mp ht
    rcases htar t ht'.1 with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact absurd ht hfM
      · exact absurd h2 ht'.2
    · exact h1
  have := (List.subperm_of_subset (missing_nodup L) hsub).length_le
  omega

lemma sol_last {k : Nat} {L : List Nat} {f : Nat} (h : Sol k [f] L f)
    (hfM : f ∉ missing L) (hne : missing L ≠ []) (hk : k ≤ (missing L).length)
    (hnog : ∀ t ∈ missing L, ¬ Gen L t) : lastok f L (missing L) = true := by
  obtain ⟨seq, hv, hlen, htar, hex⟩ := h
  have hsub : missing L ⊆ seq := by
    intro t ht
    have ht' := (mem_missing t L).mp ht
    rcases htar t ht'.1 with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact absurd ht hfM
      · exact absurd h2 ht'.2
    · exact h1
  have hperm := (List.subperm_of_subset (missing_nodup L) hsub).perm_of_length_le (by omega)
  cases seq with
  | nil =>
    have := hperm.length_eq
    simp at this
    exact absurd this hne
  | cons t1 r =>
    have ht1 : t1 ∈ missing L := hperm.symm.subset List.mem_cons_self
    have ht1' := (mem_missing t1 L).mp ht1
    have hne1 : t1 ≠ f := fun hh => hfM (hh ▸ ht1)
    have hnotin : t1 ∉ f :: L := by
      intro hh
      rcases List.mem_cons.mp hh with h1 | h1
      · exact hne1 h1
      · exact ht1'.2 h1
    obtain ⟨a, ha, b, hb, hab⟩ := gen_of_ops hv.1 hnotin (T_ne_zero t1 ht1'.1)
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [land_self, lor_self] at hab
        rcases hab with hab | hab <;> exact absurd hab hne1
      · exact lastok_of _ L _ t1 b ht1 hb' hab
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [land_comm, lor_comm] at hab
        exact lastok_of _ L _ t1 a ht1 ha' hab
      · exact absurd ⟨a, ha', b, hb', hab⟩ (hnog t1 ht1)

lemma missing_nil (L : List Nat) (h : ∀ t ∈ T, t ∈ L) : missing L = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro t ht
  have := (mem_missing t L).mp ht
  exact this.2 (h t this.1)

theorem complete : ∀ (k : Nat) (N O : List Nat) (thr : Nat), Sol k N O thr →
    search k N O thr = true
  | 0, N, O, thr, h => by
    obtain ⟨seq, hv, hlen, htar, hex⟩ := h
    have : seq = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    unfold search
    rw [missing_nil]
    · rfl
    · intro t ht
      rcases htar t ht with h1 | h1
      · exact h1
      · simp at h1
  | k + 1, N, O, thr, h => by
    unfold search
    split
    · rfl
    · rename_i m M hM
      split
      · rename_i t ht
        obtain ⟨htM, hg⟩ := findGen_some _ _ _ ht
        rw [← hM] at htM
        have ht' := (mem_missing t _).mp htM
        exact complete k (t :: N) O thr
          (sol_target h ht'.1 ht'.2 ((genPair_iff t _ ht'.2).mp hg))
      · rename_i hnone
        have hnog : ∀ t ∈ missing (N ++ O), ¬ Gen (N ++ O) t := by
          intro t ht hgen
          have ht' := (mem_missing t _).mp ht
          have h1 := (genPair_iff t _ ht'.2).mpr hgen
          have h2 := findGen_none _ _ hnone t (hM ▸ ht)
          rw [h1] at h2
          cases h2
        have hmem : m ∈ missing (N ++ O) := by rw [hM]; exact List.mem_cons_self
        have hm' := (mem_missing m _).mp hmem
        obtain ⟨f, hfL, hf0, hgen, hthr, hsol⟩ := sol_free h ⟨m, hm'.1, hm'.2⟩
        have hfM : f ∉ missing (N ++ O) := fun hh => hnog f hh hgen
        have hcount := sol_count hsol hfM
        have hrec := complete k [f] (N ++ O) f hsol
        have hchk : chk k (N ++ O) (m :: M) f = true := by
          unfold chk
          have h1 : mem f (N ++ O) = false := by
            cases hmm : mem f (N ++ O) with
            | false => rfl
            | true => exact absurd ((mem_iff _ _).mp hmm) hfL
          have h2 : Nat.beq f 0 = false := by
            cases hb : Nat.beq f 0 with
            | false => rfl
            | true => exact absurd ((beq_true_iff _ _).mp hb) hf0
          rw [h1, h2]
          simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true]
          by_cases hlt : (m :: M).length < k
          · left
            exact (Nat.blt_eq).mpr hlt
          · right
            rw [← hM]
            refine sol_last hsol hfM ?_ ?_ hnog
            · rw [hM]; simp
            · rw [hM]; omega
        rw [hM] at hcount
        simp only [Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨Nat.ble_eq.mpr hcount, ?_⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hgen
        have key : ∀ x y, x ∈ N → y ∈ N ++ O → (f = Nat.land x y ∨ f = Nat.lor x y) →
            (N.any (fun x => (N ++ O).any (fun y =>
            (chk k (N ++ O) (m :: M) (Nat.land x y) &&
              search k [Nat.land x y] (N ++ O) (Nat.land x y)) ||
            (chk k (N ++ O) (m :: M) (Nat.lor x y) &&
              search k [Nat.lor x y] (N ++ O) (Nat.lor x y))))) = true := by
          intro x y hx hy hxy
          rw [List.any_eq_true]
          refine ⟨x, hx, ?_⟩
          rw [List.any_eq_true]
          refine ⟨y, hy, ?_⟩
          rcases hxy with rfl | rfl
          · rw [hchk, hrec]; rfl
          · rw [hchk, hrec]; simp
        rcases List.mem_append.mp ha with haN | haO
        · exact Or.inl (key a b haN hb hab)
        · rcases List.mem_append.mp hb with hbN | hbO
          · rw [land_comm, lor_comm] at hab
            exact Or.inl (key b a hbN ha hab)
          · right
            have hne : a ≠ b := by
              rintro rfl
              rw [land_self, lor_self] at hab
              rcases hab with rfl | rfl <;> exact hfL ha
            have hlt := hthr ⟨a, haO, b, hbO, hab⟩
            refine anyPair_of _ ?_ O a b haO hbO hne ?_
            · intro x y
              rw [land_comm x y, lor_comm x y]
            · rcases hab with rfl | rfl
              · rw [hchk, hrec, Nat.blt_eq.mpr hlt]; rfl
              · rw [hchk, hrec, Nat.blt_eq.mpr hlt]; simp

def ONES : Nat := 4294967295
def NS : List Nat := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
def CANDS : List Nat := [2290649224, 2694881440, 2852170240, 2863267840, 3233857728, 3422604288, 3435921408, 4008636142, 4026593280, 4042260480, 4210752250, 4244438268, 4278190080, 4289396650, 4291624908, 4293984240, 4294945450, 4294954188, 4294963440, 4294967040]

def xOf (a : Nat) : Fin 5 → Bool := fun i => a.testBit i

def Inv (ws : (Fin 5 → Bool) → List Bool) (ns : List Nat) : Prop :=
  (∀ n ∈ ns, n < 2 ^ 32) ∧ ∀ a, a < 32 → (ws (xOf a)).length = ns.length ∧
    ∀ w, (ws (xOf a)).getD w false = (ns.getD w 0).testBit a

lemma getD_mem_or (ns : List Nat) (i : Nat) : ns.getD i 0 ∈ ns ∨ ns.getD i 0 = 0 := by
  by_cases h : i < ns.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · right
    exact List.getD_eq_default _ _ (by omega)

lemma getD_lt (ns : List Nat) (h : ∀ n ∈ ns, n < 2 ^ 32) (i : Nat) : ns.getD i 0 < 2 ^ 32 := by
  rcases getD_mem_or ns i with h1 | h1
  · exact h _ h1
  · rw [h1]; norm_num

lemma ones_testBit (a : Nat) (ha : a < 32) : ONES.testBit a = true := by
  revert a
  unfold ONES
  decide

lemma gate_abs (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (ws : (Fin 5 → Bool) → List Bool) (ns : List Nat) (h : Inv ws ns) :
    ∃ v, ops (ONES :: ns) v ∧ v < 2 ^ 32 ∧ ∀ a, a < 32 →
      g.op.eval (g.inputs.map fun i => (ws (xOf a)).getD i false) = v.testBit a := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen
  have hm : ∀ i, ns.getD i 0 ∈ ONES :: ns ∨ ns.getD i 0 = 0 := fun i =>
    (getD_mem_or ns i).imp (List.mem_cons_of_mem _) id
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl
    · refine ⟨ONES, ⟨ONES, ONES, Or.inl List.mem_cons_self, Or.inl List.mem_cons_self,
        Or.inl (land_self _).symm⟩, by unfold ONES; norm_num, ?_⟩
      intro a ha
      rw [ones_testBit a ha]
      rfl
    · refine ⟨0, ⟨0, 0, Or.inr rfl, Or.inr rfl, Or.inl (land_self _).symm⟩, by norm_num, ?_⟩
      intro a ha
      rw [Nat.zero_testBit]
      rfl
  | [i], _ =>
    refine ⟨ns.getD i 0, ⟨_, _, hm i, hm i, Or.inl (land_self _).symm⟩, getD_lt ns h.1 i, ?_⟩
    intro a ha
    rw [← (h.2 a ha).2 i]
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | [i, j], _ =>
    rcases hop with rfl | rfl
    · refine ⟨Nat.land (ns.getD i 0) (ns.getD j 0), ⟨_, _, hm i, hm j, Or.inl rfl⟩,
        Nat.and_lt_two_pow _ (getD_lt ns h.1 j), ?_⟩
      intro a ha
      have : (Nat.land (ns.getD i 0) (ns.getD j 0)).testBit a =
          ((ns.getD i 0).testBit a && (ns.getD j 0).testBit a) := Nat.testBit_and _ _ _
      rw [this, ← (h.2 a ha).2 i, ← (h.2 a ha).2 j]
      simp [GateOp.eval]
    · refine ⟨Nat.lor (ns.getD i 0) (ns.getD j 0), ⟨_, _, hm i, hm j, Or.inr rfl⟩,
        Nat.or_lt_two_pow (getD_lt ns h.1 i) (getD_lt ns h.1 j), ?_⟩
      intro a ha
      have : (Nat.lor (ns.getD i 0) (ns.getD j 0)).testBit a =
          ((ns.getD i 0).testBit a || (ns.getD j 0).testBit a) := Nat.testBit_or _ _ _
      rw [this, ← (h.2 a ha).2 i, ← (h.2 a ha).2 j]
      simp [GateOp.eval]
  | _ :: _ :: _ :: _, hl => simp at hl

lemma abs_wires : ∀ (gs : List Gate) (ws : (Fin 5 → Bool) → List Bool) (ns : List Nat),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    Inv ws ns →
    ∃ seq : List Nat, seq.length = gs.length ∧ Valid (ONES :: ns) seq ∧
      Inv (fun x => gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws x)) (ns ++ seq)
  | [], ws, ns, _, h => ⟨[], rfl, trivial, by simpa using h⟩
  | g :: gs, ws, ns, hg, h => by
    obtain ⟨v, hv1, hv2, hv3⟩ := gate_abs g (hg g List.mem_cons_self) ws ns h
    have hinv : Inv (fun x => ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)])
        (ns ++ [v]) := by
      refine ⟨?_, ?_⟩
      · intro n hn
        rcases List.mem_append.mp hn with h1 | h1
        · exact h.1 n h1
        · rw [List.mem_singleton.mp h1]; exact hv2
      · intro a ha
        have hl := (h.2 a ha).1
        refine ⟨by simp [hl], ?_⟩
        intro w
        rcases Nat.lt_trichotomy w ns.length with hw | hw | hw
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hw]
          exact (h.2 a ha).2 w
        · subst hw
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
            hl, Nat.sub_self]
          exact hv3 a ha
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
          simp
    obtain ⟨seq, hs1, hs2, hs3⟩ := abs_wires gs _ (ns ++ [v])
      (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) hinv
    refine ⟨v :: seq, by simp [hs1], ⟨hv1, hs2⟩, ?_⟩
    simpa using hs3

lemma ofFn5 (x : Fin 5 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4] := by
  simp [List.ofFn_succ]

lemma ns_bits : ∀ a, a < 32 → ∀ w, w < 5 → (NS.getD w 0).testBit a = a.testBit w := by
  decide

lemma inv0 : Inv (fun x => List.ofFn x) NS := by
  refine ⟨by decide, ?_⟩
  intro a ha
  refine ⟨by simp [NS], ?_⟩
  intro w
  by_cases hw : w < 5
  · show (List.ofFn (xOf a)).getD w false = (NS.getD w 0).testBit a
    rw [ns_bits a ha w hw, ofFn5]
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  · show (List.ofFn (xOf a)).getD w false = (NS.getD w 0).testBit a
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp [NS]; omega)]
    simp

def gF (x : Fin 5 → Bool) : Bool := (x 0 && x 1) || (x 2 && x 3 && x 4)

lemma raise_bits : ∀ i : Fin 5, ∀ a, a < 32 →
    gF (Function.update (xOf a) i true) = (T.getD i.val 0).testBit a := by
  decide

lemma T_lt : ∀ i : Fin 5, T.getD i.val 0 < 2 ^ 32 := by decide
lemma T_nz : ∀ i : Fin 5, T.getD i.val 0 ≠ 0 := by decide

lemma eq_of_bits (n m : Nat) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : ∀ a, a < 32 → n.testBit a = m.testBit a) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 32
  · exact h j hj
  · have h2 : (2 : Nat) ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le hm h2)]

lemma root_cands : ∀ a ∈ NS, ∀ b ∈ NS,
    (Nat.land a b ∈ ONES :: NS ∨ Nat.land a b = 0 ∨ Nat.land a b ∈ CANDS) ∧
    (Nat.lor a b ∈ ONES :: NS ∨ Nat.lor a b = 0 ∨ Nat.lor a b ∈ CANDS) := by
  decide

lemma ones_absorb : ∀ a ∈ ONES :: NS,
    (Nat.land ONES a ∈ ONES :: NS) ∧ (Nat.lor ONES a ∈ ONES :: NS) := by
  decide

set_option maxHeartbeats 0 in
lemma child0 : search 8 [2290649224] (ONES :: NS) 2290649224 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child1 : search 8 [2694881440] (ONES :: NS) 2694881440 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child2 : search 8 [2852170240] (ONES :: NS) 2852170240 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child3 : search 8 [2863267840] (ONES :: NS) 2863267840 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child4 : search 8 [3233857728] (ONES :: NS) 3233857728 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child5 : search 8 [3422604288] (ONES :: NS) 3422604288 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child6 : search 8 [3435921408] (ONES :: NS) 3435921408 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child7 : search 8 [4008636142] (ONES :: NS) 4008636142 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child8 : search 8 [4026593280] (ONES :: NS) 4026593280 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child9 : search 8 [4042260480] (ONES :: NS) 4042260480 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child10 : search 8 [4210752250] (ONES :: NS) 4210752250 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child11 : search 8 [4244438268] (ONES :: NS) 4244438268 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child12 : search 8 [4278190080] (ONES :: NS) 4278190080 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child13 : search 8 [4289396650] (ONES :: NS) 4289396650 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child14 : search 8 [4291624908] (ONES :: NS) 4291624908 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child15 : search 8 [4293984240] (ONES :: NS) 4293984240 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child16 : search 8 [4294945450] (ONES :: NS) 4294945450 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child17 : search 8 [4294954188] (ONES :: NS) 4294954188 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child18 : search 8 [4294963440] (ONES :: NS) 4294963440 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma child19 : search 8 [4294967040] (ONES :: NS) 4294967040 = false := by
  decide +kernel

lemma no_child : ∀ f ∈ CANDS, search 8 [f] (ONES :: NS) f = false := by
  intro f hf
  simp only [CANDS, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
  · exact child8
  · exact child9
  · exact child10
  · exact child11
  · exact child12
  · exact child13
  · exact child14
  · exact child15
  · exact child16
  · exact child17
  · exact child18
  · exact child19

theorem no_circuit (D : Circuit) (hD : PEqualNP.MetaComplexity.Monotone2 D) (hsz : D.gates.length ≤ 9)
    (hr : ∀ i : Fin 5, ∃ w : ℕ, ∀ x : Fin 5 → Bool,
      (D.wires (List.ofFn x)).getD w false = gF (Function.update x i true)) : False := by
  obtain ⟨seq, hlen, hval, hinv⟩ := abs_wires D.gates (fun x => List.ofFn x) NS hD inv0
  have htar : ∀ i : Fin 5, T.getD i.val 0 ∈ NS ++ seq := by
    intro i
    obtain ⟨w, hw⟩ := hr i
    have hb : ∀ a, a < 32 → ((NS ++ seq).getD w 0).testBit a = (T.getD i.val 0).testBit a := by
      intro a ha
      rw [← raise_bits i a ha, ← hw (xOf a)]
      exact ((hinv.2 a ha).2 w).symm
    have heq := eq_of_bits _ _ (getD_lt _ hinv.1 w) (T_lt i) hb
    have hne : T.getD i.val 0 ≠ 0 := T_nz i
    rcases getD_mem_or (NS ++ seq) w with h1 | h1
    · rw [← heq]; exact h1
    · exact absurd (heq ▸ h1) hne
  have hsol : Sol 9 [ONES] NS 0 := by
    refine ⟨seq, hval, by omega, ?_, ?_⟩
    · have h0 := htar 0
      have h1 := htar 1
      have h2 := htar 2
      have h3 := htar 3
      have h4 := htar 4
      have lift : ∀ t, t ∈ NS ++ seq → t ∈ [ONES] ++ NS ∨ t ∈ seq := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      intro t ht
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact lift _ h0
      · exact lift _ h1
      · exact lift _ h2
      · exact lift _ h3
      · exact lift _ h4
    · intro x _ _ hx0 _
      omega
  obtain ⟨f, hfL, hf0, hgen, -, hsolf⟩ := sol_free hsol ⟨4241280204, by decide, by decide⟩
  have htrue := complete 8 [f] ([ONES] ++ NS) f hsolf
  have hfc : f ∈ CANDS := by
    obtain ⟨a, ha, b, hb, hab⟩ := hgen
    have hnot : ∀ y, y ∈ ONES :: NS → f ≠ Nat.land ONES y ∧ f ≠ Nat.lor ONES y := by
      intro y hy
      have := ones_absorb y hy
      exact ⟨fun h => hfL (h ▸ this.1), fun h => hfL (h ▸ this.2)⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases hab with h | h
      · exact absurd h (hnot b hb).1
      · exact absurd h (hnot b hb).2
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [land_comm, lor_comm] at hab
        rcases hab with h | h
        · exact absurd h (hnot a ha).1
        · exact absurd h (hnot a ha).2
      · have := root_cands a ha' b hb'
        rcases hab with rfl | rfl
        · rcases this.1 with h | h | h
          · exact absurd h hfL
          · exact absurd h hf0
          · exact h
        · rcases this.2 with h | h | h
          · exact absurd h hfL
          · exact absurd h hf0
          · exact h
  have hfalse := no_child f hfc
  rw [show ([ONES] ++ NS : List Nat) = ONES :: NS from rfl] at htrue
  rw [htrue] at hfalse
  cases hfalse

def cC : Circuit :=
  ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [5, 7]⟩], 8⟩

lemma gF_mono : Monotone gF := by
  intro x y h
  rw [Bool.le_iff_imp]
  have hh : ∀ i, x i = true → y i = true := fun i => Bool.le_iff_imp.mp (h i)
  unfold gF
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rintro (⟨a, b⟩ | ⟨⟨a, b⟩, c⟩)
  · exact Or.inl ⟨hh _ a, hh _ b⟩
  · exact Or.inr ⟨⟨hh _ a, hh _ b⟩, hh _ c⟩

lemma gF_dep : ∀ i : Fin 5, ∃ x : Fin 5 → Bool,
    gF (Function.update x i true) ≠ gF (Function.update x i false) := by
  intro i
  by_cases hi : i.val < 2
  · refine ⟨fun j => decide (j.val < 2), ?_⟩
    revert i
    decide
  · refine ⟨fun j => decide (2 ≤ j.val), ?_⟩
    revert i
    decide

lemma cC_mono : PEqualNP.MetaComplexity.Monotone2 cC := by
  intro g hg
  simp only [cC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

lemma cC_eval : ∀ x : Fin 5 → Bool, cC.eval (List.ofFn x) = gF x := by
  intro x
  rw [ofFn5]
  unfold gF
  generalize x 0 = a0
  generalize x 1 = a1
  generalize x 2 = a2
  generalize x 3 = a3
  generalize x 4 = a4
  revert a0 a1 a2 a3 a4
  decide

lemma not_const : ∀ i : Fin 5, ¬ ∀ x : Fin 5 → Bool, gF (Function.update x i true) = true := by
  intro i h
  have := h (fun _ => false)
  revert this
  revert i
  decide

end PEqualNP.Outside.L_clb_711_aux

theorem PEqualNP.Outside.L_clb_711 : ¬ (∀ (g : (Fin 5 → Bool) → Bool) (s : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  Monotone g → (∀ i : Fin 5, ∃ x : Fin 5 → Bool, g (Function.update x i true) ≠ g (Function.update x i false)) →
  PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ s → (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = g x) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ 4 * D.size ≤ 9 * s ∧
    ∀ i : Fin 5, (∀ x : Fin 5 → Bool, g (Function.update x i true) = true) ∨
      ∃ w : ℕ, ∀ x : Fin 5 → Bool, (D.wires (List.ofFn x)).getD w false = g (Function.update x i true)) := by
  intro h
  obtain ⟨D, hD, hsz, hr⟩ := h PEqualNP.Outside.L_clb_711_aux.gF 4 PEqualNP.Outside.L_clb_711_aux.cC
    PEqualNP.Outside.L_clb_711_aux.gF_mono PEqualNP.Outside.L_clb_711_aux.gF_dep
    PEqualNP.Outside.L_clb_711_aux.cC_mono (by decide) PEqualNP.Outside.L_clb_711_aux.cC_eval
  refine PEqualNP.Outside.L_clb_711_aux.no_circuit D hD ?_ ?_
  · have : D.size = D.gates.length := rfl
    omega
  · intro i
    exact (hr i).resolve_left (PEqualNP.Outside.L_clb_711_aux.not_const i)
