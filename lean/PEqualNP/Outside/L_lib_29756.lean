import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29756_aux

inductive Cert where
  | leaf (P Q : List ℕ) (i j : ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.pow 2 u)

def bit (T l : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div T (Nat.pow 2 l)) 2) 1

theorem bit_eq_testBit (T l : ℕ) : bit T l = T.testBit l := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| 2 ^ u).testBit l = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if Nat.beq x a then true else memNat x as

theorem memNat_true {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    unfold memNat at h
    cases hq : Nat.beq x a
    · rw [hq] at h; exact List.mem_cons_of_mem a (memNat_true h)
    · exact (Nat.eq_of_beq_eq_true hq) ▸ List.mem_cons_self

theorem sub_of_land {R G : ℕ} (h : Nat.beq (Nat.land R G) R = true) :
    ∀ l, R.testBit l = true → G.testBit l = true := by
  intro l hl
  have heq : Nat.land R G = R := Nat.eq_of_beq_eq_true h
  have htb : (R &&& G).testBit l = R.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

def chainCodes : List ℕ → List ℕ
  | x :: y :: r => (32 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (32 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 32 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (32 * v + w)) X && chk n N a b no G (setBit X (32 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (32 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (32 * z + y)) ∨ lastD P = z
  | [], _, z, hz => by cases hz
  | [x], _, z, hz => by
    right
    simp only [List.mem_singleton] at hz
    rw [hz]; rfl
  | x :: y :: r, h, z, hz => by
    simp only [chainCodes, List.mem_cons, forall_eq_or_imp] at h
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact Or.inl ⟨y, by simp, h.1⟩
    · rcases chain_closed C (y :: r) h.2 z hz2 with ⟨y2, hy2, ha⟩ | hl
      · exact Or.inl ⟨y2, List.mem_cons_of_mem _ hy2, ha⟩
      · right
        simpa only [lastD] using hl

theorem lasso_closed (n a : ℕ) (C : ℕ → Prop)
    (P : List ℕ) (i : ℕ) (h : lassoOK n a P i = true) (hC : ∀ c ∈ lassoCodes P i, C c) :
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (32 * z + y) := by
  simp only [lassoOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hh, hi⟩, hr⟩ := h
  have hi2 : i < P.length := Nat.le_of_ble_eq_true hi
  simp only [lassoCodes, List.mem_cons, forall_eq_or_imp] at hC
  refine ⟨?_, fun z hz => Nat.le_of_ble_eq_true (hr z hz), ?_⟩
  · cases P with
    | nil => exact Bool.noConfusion hh
    | cons x r =>
      have hx : x = a := Nat.eq_of_beq_eq_true hh
      rw [← hx]; exact List.mem_cons_self
  · intro z hz
    rcases chain_closed C P hC.2 z hz with h1 | h2
    · exact h1
    · refine ⟨P.getD i 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        exact List.getElem_mem hi2
      · rw [← h2]; exact hC.1

theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hcl : ∀ z ∈ S, ∃ y ∈ S, y ∈ M.getD z []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ t, p t ∈ S ∧ p (t + 1) ∈ M.getD (p t) [] := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ S then Classical.choose (hcl x h) else x
  have hf : ∀ x, x ∈ S → f x ∈ S ∧ f x ∈ M.getD x [] := by
    intro x hx
    have hs := Classical.choose_spec (hcl x hx)
    simp only [f]
    split
    · exact hs
    · next h2 => exact absurd hx h2
  have hin : ∀ t, f^[t] a ∈ S := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun t => f^[t] a, rfl, fun t => ⟨hin t, ?_⟩⟩
  show f^[t + 1] a ∈ M.getD (f^[t] a) []
  rw [Function.iterate_succ_apply']; exact (hf _ (hin t)).2

theorem mask_mem : ∀ (P : List ℕ) (acc x : ℕ),
    (acc.testBit x = true ∨ x ∈ P) → (P.foldl setBit acc).testBit x = true
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: r, acc, x, h => by
    rw [List.foldl_cons]
    apply mask_mem r
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · left; rw [setBit_testBit]; simp
      · right; exact h

theorem mask_disj (P Q : List ℕ) (h : Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0 = true) :
    ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := by
  intro x hx y hy he
  subst he
  have h0 : maskOf P &&& maskOf Q = 0 := Nat.eq_of_beq_eq_true h
  have hp : (maskOf P).testBit x = true := mask_mem P 0 x (Or.inr hx)
  have hq : (maskOf Q).testBit x = true := mask_mem Q 0 x (Or.inr hy)
  have h1 : (maskOf P &&& maskOf Q).testBit x = true := by
    rw [Nat.testBit_and, hp, hq]; rfl
  rw [h0] at h1
  simp at h1

theorem mask_bit (P : List ℕ) (x : ℕ) (hx : x ∈ P) : (maskOf P).testBit x = true :=
  mask_mem P 0 x (Or.inr hx)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 32)
    (h : chkTop n N a b L c = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let Goal := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  rw [chkTop, Bool.and_eq_true] at h
  obtain ⟨hadj, h⟩ := h
  suffices aux : ∀ (d : Cert) (G X : ℕ),
      (∀ u x, u < n → x < n → G.testBit (32 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (32 * u + x) = true → x ∉ M.getD u []) →
      chk n N a b d G X = true → Goal by
    refine aux c (maskOf L) 0 ?_ ?_ h
    · intro u x hu hx hb
      simp only [adjB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        bit_eq_testBit] at hadj
      rcases hadj u hu x hx with h1 | h1
      · rw [h1] at hb; exact Bool.noConfusion hb
      · exact (hM u hu).1 _ (memNat_true h1)
    · intro u x _ _ hb
      simp at hb
  intro d
  induction d with
  | leaf Pl Ql i j =>
    intro G X hG _ hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hp, hq⟩, hs⟩, hd⟩ := hc
    have hC : ∀ k ∈ lassoCodes Pl i ++ lassoCodes Ql j, G.testBit k = true :=
      fun k hk => sub_of_land hs k (mask_bit _ k hk)
    obtain ⟨haP, hrP, hclP⟩ := lasso_closed n a (fun k => G.testBit k = true) Pl i hp
      (fun k hk => hC k (List.mem_append_left _ hk))
    obtain ⟨hbQ, hrQ, hclQ⟩ := lasso_closed n b (fun k => G.testBit k = true) Ql j hq
      (fun k hk => hC k (List.mem_append_right _ hk))
    obtain ⟨p, hp0, hpw⟩ := walk_of_closed M Pl a haP
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclP z hz
        exact ⟨y, hy, hG z y (hrP z hz) (hrP y hy) hk⟩)
    obtain ⟨q, hq0, hqw⟩ := walk_of_closed M Ql b hbQ
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclQ z hz
        exact ⟨y, hy, hG z y (hrQ z hz) (hrQ y hy) hk⟩)
    exact ⟨p, q, hp0, hq0, fun t => ⟨(hpw t).2, (hqw t).2⟩,
      fun s t => mask_disj Pl Ql hd _ (hpw s).1 _ (hqw t).1⟩
  | dead v =>
    intro G X _ hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hv2, hlen2⟩, hs⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hlen : (N.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      by_contra hnot
      have hnm : memNat w (N.getD v []) = false := by
        cases hq : memNat w (N.getD v []) with
        | false => rfl
        | true => exact (hnot (List.mem_toFinset.mpr (memNat_true hq))).elim
      have hnv : Nat.beq w v = false := by
        cases hq : Nat.beq w v with
        | false => rfl
        | true => exact (hne (Nat.eq_of_beq_eq_true hq)).elim
      have hin : 32 * v + w ∈ deadCodes n N v := by
        unfold deadCodes
        refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [hnv, hnm]; rfl
      exact hX v w hv hlt (sub_of_land hs _ (mask_bit _ _ hin)) hm
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro G X hG hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv2, hw2⟩, hy⟩, hno⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hw : w < n := Nat.le_of_ble_eq_true hw2
    by_cases hm : w ∈ M.getD v []
    · apply iy (setBit G (32 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (32 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,41,67,75,100,101,133,140,160,166,192,206,225,232,257,258,290,298,322,323,355,356,389,397,421,422,448,449]

noncomputable def l0 : Cert := (.leaf [3,5,0] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l1 : Cert := (.leaf [3,5,0] [14,1,2,11,4,12,13,6] 1 0)
noncomputable def l2 : Cert := (.leaf [3,5,0,9,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l3 : Cert := (.leaf [3,5,0,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l4 : Cert := (.leaf [3,5,0,7,8,2] [14,1,4,12,13,6] 0 0)
noncomputable def l5 : Cert := (.leaf [3,5,0,7,8,2] [14,1,6] 0 0)
noncomputable def l6 : Cert := (.leaf [3,5,0,7,8,2] [14,1,11,4,12,13,6] 0 0)
noncomputable def l7 : Cert := (.leaf [3,5,0,7,8,2] [14,1,12,13,6] 0 0)
noncomputable def l8 : Cert := (.leaf [3,5,0,7,8,2] [14,1,13,6] 0 0)
noncomputable def l9 : Cert := (.leaf [3,5,0,7,8,2] [14,1] 0 0)
noncomputable def l10 : Cert := (.leaf [3,1,9,10] [14,0,7,8,2,11,4,5] 0 1)
noncomputable def l11 : Cert := (.leaf [3,9,10] [14,0,1,2,11,4,5] 0 1)
noncomputable def l12 : Cert := (.leaf [3,10] [14,0,1,2,11,4,5] 0 1)
noncomputable def l13 : Cert := (.leaf [3,5,1,9,10] [14,0,7,8,2,11,4,12,13,6] 0 1)
noncomputable def l14 : Cert := (.leaf [3,5] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l15 : Cert := (.leaf [3,5,9,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l16 : Cert := (.leaf [3,5,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l22 : Cert := (.leaf [3,5,0,7,8] [14,1,2,11,4,12,13,6] 2 0)
noncomputable def l23 : Cert := (.leaf [3,5,0,7,8] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l24 : Cert := (.leaf [3,5,0,7,8] [14,1,2,11,4,12,13,6] 1 0)
noncomputable def l25 : Cert := (.leaf [3,5,0,7,8] [14,1,2,11,4,12,13,6] 3 0)
noncomputable def l26 : Cert := (.leaf [3,5,0,7,8,9,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l27 : Cert := (.leaf [3,5,0,7,8,10] [14,1,2,11,4,12,13,6] 0 0)
noncomputable def l28 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9] 0 1)
noncomputable def l29 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9,4,12,13,6] 0 0)
noncomputable def l30 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9,6] 0 0)
noncomputable def l31 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9,11,4,12,13,6] 0 0)
noncomputable def l32 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9,12,13,6] 0 0)
noncomputable def l33 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9,13,6] 0 0)
noncomputable def l34 : Cert := (.leaf [3,5,0,7,8,2] [14,1,9] 0 0)
noncomputable def l43 : Cert := (.leaf [3,5,0,1,9,10] [14,2,11,4,12,13,6] 0 0)
noncomputable def l44 : Cert := (.leaf [3,5,0,1,2] [14,4,12,13,6] 0 0)
noncomputable def l45 : Cert := (.leaf [3,5,0,1,2] [14,6] 0 0)
noncomputable def l46 : Cert := (.leaf [3,5,0,1,9,10] [14,7,8,2,11,4,12,13,6] 0 0)
noncomputable def l47 : Cert := (.leaf [3,5,0,1,9,10] [14,8,2,11,4,12,13,6] 0 0)
noncomputable def l48 : Cert := (.leaf [3,5,0,1,2] [14,11,4,12,13,6] 0 0)
noncomputable def l49 : Cert := (.leaf [3,5,0,1,2] [14,12,13,6] 0 0)
noncomputable def l50 : Cert := (.leaf [3,5,0,1,2] [14,13,6] 0 0)
noncomputable def l51 : Cert := (.leaf [3,2] [14,0,1,9,10] 0 1)
noncomputable def l52 : Cert := (.leaf [3,7,8,2] [14,0,1,9,10] 0 1)
noncomputable def l53 : Cert := (.leaf [3,8,2] [14,0,1,9,10] 0 1)
noncomputable def l54 : Cert := (.leaf [3,11] [14,0,1,9,10] 0 1)
noncomputable def l55 : Cert := (.leaf [3,4,2] [14,0,1,9,10] 0 1)
noncomputable def l56 : Cert := (.leaf [3,4] [14,0,1,9,10] 0 1)
noncomputable def l57 : Cert := (.leaf [3,4,7,8,2] [14,0,1,9,10] 0 1)
noncomputable def l58 : Cert := (.leaf [3,4,8,2] [14,0,1,9,10] 0 1)
noncomputable def l59 : Cert := (.leaf [3,4,11] [14,0,1,9,10] 0 1)
noncomputable def l76 : Cert := (.leaf [3,4,12,2] [14,0,1,9,10] 0 1)
noncomputable def l77 : Cert := (.leaf [3,4,12] [14,0,1,9,10] 0 1)
noncomputable def l78 : Cert := (.leaf [3,4,12] [14,0,1,9,10] 1 1)
noncomputable def l79 : Cert := (.leaf [3,4,12,7,8,2] [14,0,1,9,10] 0 1)
noncomputable def l80 : Cert := (.leaf [3,4,12,8,2] [14,0,1,9,10] 0 1)
noncomputable def l81 : Cert := (.leaf [3,4,12,11] [14,0,1,9,10] 0 1)
noncomputable def l82 : Cert := (.leaf [3,4,12,13,2] [14,0,1,9,10] 0 1)
noncomputable def l83 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10] 0 1)
noncomputable def l84 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10] 1 1)
noncomputable def l85 : Cert := (.leaf [3,4,12,13,7,8,2] [14,0,1,9,10] 0 1)
noncomputable def l86 : Cert := (.leaf [3,4,12,13,8,2] [14,0,1,9,10] 0 1)
noncomputable def l87 : Cert := (.leaf [3,4,12,13,11] [14,0,1,9,10] 0 1)
noncomputable def l88 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10] 2 1)
noncomputable def l89 : Cert := (.leaf [3,4,12,13,6,0,7,8,2] [14,1,5] 0 0)
noncomputable def l90 : Cert := (.leaf [3,4,12,13,6,0,7,8,2] [14,1,9,5] 0 0)
noncomputable def l91 : Cert := (.leaf [3,4,12,13,6,0,1,2] [14,5] 0 0)
noncomputable def l93 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2] 0 1)
noncomputable def l94 : Cert := (.leaf [3,4,12,13,6,1,9,10] [14,0,7,8,2,5] 0 1)
noncomputable def l95 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2] 0 2)
noncomputable def l96 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2] 0 3)
noncomputable def l97 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2] 0 0)
noncomputable def l98 : Cert := (.leaf [3,6,1,9,10] [14,0,7,8,2,11,4,5] 0 1)
noncomputable def l99 : Cert := (.leaf [3,12,13,6,1,9,10] [14,0,7,8,2,11,4,5] 0 1)
noncomputable def l100 : Cert := (.leaf [3,13,6,1,9,10] [14,0,7,8,2,11,4,5] 0 1)
noncomputable def l102 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4] 0 0)
noncomputable def l104 : Cert := (.leaf [3,5,6,1,2] [14,0,7,8] 0 0)
noncomputable def l105 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11] 0 1)
noncomputable def l106 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11] 0 4)
noncomputable def l107 : Cert := (.leaf [3,4,12,13,6,1,9,10] [14,0,7,8,2,11,5] 0 1)
noncomputable def l108 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11] 0 2)
noncomputable def l109 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11] 0 3)
noncomputable def l110 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11] 0 0)
noncomputable def l112 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4,12] 0 0)
noncomputable def l114 : Cert := (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4,12,13] 0 0)
noncomputable def l121 : Cert := (.leaf [3,0,7,8,6] [14,1,2,11,4,5] 1 0)
noncomputable def l122 : Cert := (.leaf [3,0,7,8,12,13,6] [14,1,2,11,4,5] 1 0)
noncomputable def l123 : Cert := (.leaf [3,0,7,8,13,6] [14,1,2,11,4,5] 1 0)
noncomputable def l143 : Cert := (.leaf [3,0,7,8,11] [14,1,2,4,5] 0 0)
noncomputable def l147 : Cert := (.leaf [3,0,7,8,11] [14,1,2,12,5] 0 0)
noncomputable def l148 : Cert := (.leaf [3,0,7,8,11] [14,1,2,13,5] 0 0)
noncomputable def l158 : Cert := (.leaf [3,4,12,13,1,9,10] [14,0,7,8,2,6] 0 1)
noncomputable def l160 : Cert := (.leaf [3,4,12,13,1,2] [14,0,7,8,6] 0 1)
noncomputable def l161 : Cert := (.leaf [3,4,12,13,1,9,10] [14,0,7,8,2,11,6] 0 1)
noncomputable def l167 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11] 1 1)
noncomputable def l168 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,9] 1 2)
noncomputable def l169 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,10] 1 2)
noncomputable def l170 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,12,13] 1 1)
noncomputable def l171 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,13] 1 1)
noncomputable def l172 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2] 0 1)
noncomputable def l173 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,4,12,13] 0 1)
noncomputable def l174 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,9] 0 2)
noncomputable def l175 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,10] 0 2)
noncomputable def l176 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,12,13] 0 1)
noncomputable def l177 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,13] 0 1)
noncomputable def l182 : Cert := (.leaf [3,4,1,2] [14,0,7,8,12,5] 0 1)
noncomputable def l183 : Cert := (.leaf [3,4,6,1,2] [14,0,7,8,12,5] 0 1)
noncomputable def l184 : Cert := (.leaf [3,4,9,2] [14,0,7,8,12,5] 0 1)
noncomputable def l185 : Cert := (.leaf [3,4,10] [14,0,7,8,12,5] 0 1)
noncomputable def l186 : Cert := (.leaf [3,4,13,1,2] [14,0,7,8,12,5] 0 1)
noncomputable def l189 : Cert := (.leaf [3,5,0,7,8,12] [14,1,2,11,10] 1 2)
noncomputable def l203 : Cert := (.leaf [3,4,12,1,2] [14,0,7,8,13,5] 0 1)
noncomputable def l204 : Cert := (.leaf [3,4,12,6,1,2] [14,0,7,8,13,5] 0 1)
noncomputable def l205 : Cert := (.leaf [3,4,12,9,2] [14,0,7,8,13,5] 0 1)
noncomputable def l206 : Cert := (.leaf [3,4,12,10] [14,0,7,8,13,5] 0 1)
noncomputable def l208 : Cert := (.leaf [3,5,0,1] [14,9,2,11,4,12,13,6] 0 0)
noncomputable def l210 : Cert := (.leaf [3,5,0,1,8] [14,9,2,11,4,12,13,6] 3 0)
noncomputable def l211 : Cert := (.leaf [3,5,0,1,10] [14,9,2,11,4,12,13,6] 2 0)
noncomputable def l217 : Cert := (.leaf [3,5,0,1,9] [14,10,2,11,4,12,13,6] 0 0)
noncomputable def l219 : Cert := (.leaf [3,5,0,1,9,8] [14,10,2,11,4,12,13,6] 3 0)
noncomputable def l225 : Cert := (.leaf [3,4,12,13,9,2] [14,0,1] 0 1)
noncomputable def l226 : Cert := (.leaf [3,5,6,1] [14,0,7,8,2,11,4,12,13,9] 0 4)
noncomputable def l227 : Cert := (.leaf [3,4,12,13,9,2] [14,1,7] 0 1)
noncomputable def l228 : Cert := (.leaf [3,4,12,13,9,2] [14,1,8] 0 1)
noncomputable def l229 : Cert := (.leaf [3,5,6,1,10] [14,0,7,8,2,11,4,12,13,9] 0 4)
noncomputable def l237 : Cert := (.leaf [3,4,12,13,9,2] [14,0,7,8,6] 0 1)
noncomputable def l259 : Cert := (.leaf [3,4,12,13,10] [14,0,7,8,6] 0 1)
noncomputable def l262 : Cert := (.leaf [3,4,12,13,10] [14,0,1,9] 0 1)
noncomputable def l264 : Cert := (.leaf [3,4,12,13,10] [14,1,9,7] 0 1)
noncomputable def l265 : Cert := (.leaf [3,4,12,13,10] [14,1,9,8] 0 1)
noncomputable def l270 : Cert := (.leaf [3,5,6,9,2] [14,0,1] 0 1)
noncomputable def l271 : Cert := (.leaf [3,5,6,9,2] [14,1,7] 0 1)
noncomputable def l272 : Cert := (.leaf [3,5,6,9,2] [14,1,8] 0 1)
noncomputable def l274 : Cert := (.leaf [3,5,6,9,10] [14,0,1,2] 0 1)
noncomputable def l275 : Cert := (.leaf [3,5,6,9,10] [14,1,2] 0 1)
noncomputable def l276 : Cert := (.leaf [3,4,12,13,6,9,10] [14,1,2,5] 0 0)
noncomputable def l277 : Cert := (.leaf [3,5,6,9,10] [14,1,2,7] 0 1)
noncomputable def l278 : Cert := (.leaf [3,5,6,9,10] [14,1,2,8] 0 1)
noncomputable def l279 : Cert := (.leaf [3,5,6,9,10] [14,1,2] 0 0)
noncomputable def l283 : Cert := (.leaf [3,5,6,9,10] [14,0,1,2,11,4] 0 1)
noncomputable def l284 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4] 0 1)
noncomputable def l285 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4] 0 0)
noncomputable def l287 : Cert := (.leaf [3,5,6,9,2] [14,0,7,8] 0 0)
noncomputable def l288 : Cert := (.leaf [3,5,6,9,10] [14,0,1,2,11] 0 1)
noncomputable def l289 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11] 0 1)
noncomputable def l290 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11] 0 2)
noncomputable def l291 : Cert := (.leaf [3,4,12,13,6,9,10] [14,1,2,11,5] 0 0)
noncomputable def l292 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,7] 0 1)
noncomputable def l293 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,8] 0 1)
noncomputable def l294 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11] 0 0)
noncomputable def l296 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4,12] 0 1)
noncomputable def l297 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4,12] 0 0)
noncomputable def l299 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4,12,13] 0 1)
noncomputable def l300 : Cert := (.leaf [3,5,6,9,10] [14,1,2,11,4,12,13] 0 0)
noncomputable def l306 : Cert := (.leaf [3,0,7,8,4,5] [14,1,2,11,12,13,6] 1 0)
noncomputable def l307 : Cert := (.leaf [3,0,7,8,4,5] [14,1,2,11,13,6] 1 0)
noncomputable def l315 : Cert := (.leaf [3,4,12,13,9,10] [14,1,2,6] 0 0)
noncomputable def l316 : Cert := (.leaf [3,4,12,13,9,10] [14,1,2,11,6] 0 0)
noncomputable def l320 : Cert := (.leaf [3,4,12,6,9,2] [14,0,7,8,13,5] 0 1)
noncomputable def l323 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,12,6] 1 0)
noncomputable def l324 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,4,12,6] 0 0)
noncomputable def l325 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,12,6] 0 0)
noncomputable def l326 : Cert := (.leaf [3,4,6,9,2] [14,0,7,8,12,5] 0 1)
noncomputable def l327 : Cert := (.leaf [3,4,13,9,2] [14,0,7,8,12,5] 0 1)
noncomputable def l333 : Cert := (.leaf [3,4,5,0,7,8] [14,1,2,11,12,9] 1 2)
noncomputable def l334 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,4,12,9] 0 2)
noncomputable def l335 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,12,9] 0 2)
noncomputable def l341 : Cert := (.leaf [3,4,12,10] [14,1,2,13,5] 0 0)
noncomputable def l352 : Cert := (.leaf [3,4,12,10] [14,1,2,11,13,5] 0 0)
noncomputable def l357 : Cert := (.leaf [3,4,12,13,10] [14,1,2,6] 0 0)
noncomputable def l365 : Cert := (.leaf [3,4,12,13,10] [14,1,2,11,6] 0 0)
noncomputable def l367 : Cert := (.leaf [3,5,6,10] [14,0,1] 0 1)
noncomputable def l368 : Cert := (.leaf [3,5,6,10] [14,1,7] 0 1)
noncomputable def l369 : Cert := (.leaf [3,5,6,10] [14,1,8] 0 1)
noncomputable def l370 : Cert := (.leaf [3,5,6,10] [14,0,1,2] 0 1)
noncomputable def l371 : Cert := (.leaf [3,5,6,10] [14,1,2] 0 1)
noncomputable def l372 : Cert := (.leaf [3,4,12,13,6,10] [14,1,2,5] 0 0)
noncomputable def l373 : Cert := (.leaf [3,5,6,10] [14,1,2,7] 0 1)
noncomputable def l374 : Cert := (.leaf [3,5,6,10] [14,1,2,8] 0 1)
noncomputable def l375 : Cert := (.leaf [3,5,6,10] [14,1,2,9] 0 2)
noncomputable def l376 : Cert := (.leaf [3,5,6,10] [14,1,2] 0 0)
noncomputable def l377 : Cert := (.leaf [3,6,10] [14,1,2,11,4,5] 0 0)
noncomputable def l378 : Cert := (.leaf [3,12,13,6,10] [14,1,2,11,4,5] 0 0)
noncomputable def l379 : Cert := (.leaf [3,13,6,10] [14,1,2,11,4,5] 0 0)
noncomputable def l380 : Cert := (.leaf [3,5,6,10] [14,0,1,2,11,4] 0 1)
noncomputable def l381 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4] 0 1)
noncomputable def l382 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,9] 0 2)
noncomputable def l383 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4] 0 0)
noncomputable def l385 : Cert := (.leaf [3,5,6,10] [14,0,7,8] 0 0)
noncomputable def l386 : Cert := (.leaf [3,5,6,10] [14,0,1,9] 0 1)
noncomputable def l387 : Cert := (.leaf [3,5,6,10] [14,1,9,7] 0 1)
noncomputable def l388 : Cert := (.leaf [3,5,6,10] [14,1,9,8] 0 1)
noncomputable def l389 : Cert := (.leaf [3,5,6,10] [14,0,1,2,11] 0 1)
noncomputable def l390 : Cert := (.leaf [3,5,6,10] [14,1,2,11] 0 1)
noncomputable def l391 : Cert := (.leaf [3,5,6,10] [14,1,2,11] 0 2)
noncomputable def l392 : Cert := (.leaf [3,4,12,13,6,10] [14,1,2,11,5] 0 0)
noncomputable def l393 : Cert := (.leaf [3,5,6,10] [14,1,2,11,7] 0 1)
noncomputable def l394 : Cert := (.leaf [3,5,6,10] [14,1,2,11,8] 0 1)
noncomputable def l395 : Cert := (.leaf [3,5,6,10] [14,1,2,11,9] 0 2)
noncomputable def l396 : Cert := (.leaf [3,5,6,10] [14,1,2,11] 0 0)
noncomputable def l397 : Cert := (.leaf [3,5,6,10] [14,0,1,2,11,4,12] 0 1)
noncomputable def l398 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12] 0 1)
noncomputable def l399 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12,9] 0 2)
noncomputable def l400 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12] 0 0)
noncomputable def l402 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12,13] 0 1)
noncomputable def l403 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12,13,9] 0 2)
noncomputable def l404 : Cert := (.leaf [3,5,6,10] [14,1,2,11,4,12,13] 0 0)
noncomputable def l405 : Cert := (.leaf [3,4,12,6,10] [14,1,2,13,5] 0 0)
noncomputable def l406 : Cert := (.leaf [3,4,12,6,10] [14,0,7,8,13,5] 0 1)
noncomputable def l407 : Cert := (.leaf [3,4,12,6,10] [14,1,2,11,13,5] 0 0)
noncomputable def l413 : Cert := (.leaf [3,4,6,10] [14,1,2,11,12,5] 0 0)
noncomputable def l414 : Cert := (.leaf [3,4,10] [14,1,2,11,12,5] 0 0)
noncomputable def l415 : Cert := (.leaf [3,4,13,10] [14,1,2,11,12,5] 0 0)
noncomputable def l417 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,4,12,10] 0 2)
noncomputable def l418 : Cert := (.leaf [3,5,0,7,8,11] [14,1,2,12,10] 0 2)
noncomputable def l427 : Cert := (.leaf [3,4,0,7,8,2] [14,1,9,10,5,6] 0 0)
noncomputable def l428 : Cert := (.leaf [3,4,2] [14,0,1,9,10,5] 0 1)
noncomputable def l429 : Cert := (.leaf [3,4] [14,0,1,9,10,5] 0 1)
noncomputable def l430 : Cert := (.leaf [3,4,7,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l431 : Cert := (.leaf [3,4,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l432 : Cert := (.leaf [3,4,11] [14,0,1,9,10,5] 0 1)
noncomputable def l434 : Cert := (.leaf [3,4,12,13,6,2] [14,0,1,9,10,5] 0 1)
noncomputable def l435 : Cert := (.leaf [3,4,12,13,6] [14,0,1,9,10,5] 0 1)
noncomputable def l436 : Cert := (.leaf [3,4,12,13,6] [14,0,1,9,10,5] 1 1)
noncomputable def l437 : Cert := (.leaf [3,4,12,13,6,7,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l438 : Cert := (.leaf [3,4,12,13,6,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l439 : Cert := (.leaf [3,4,12,13,6,11] [14,0,1,9,10,5] 0 1)
noncomputable def l440 : Cert := (.leaf [3,4,12,13,6] [14,0,1,9,10,5] 2 1)
noncomputable def l441 : Cert := (.leaf [3,4,12,13,6] [14,0,1,9,10,5] 3 1)
noncomputable def l442 : Cert := (.leaf [3,4,12,0,7,8,2] [14,1,9,10,5,6] 0 0)
noncomputable def l443 : Cert := (.leaf [3,4,12,2] [14,0,1,9,10,5] 0 1)
noncomputable def l444 : Cert := (.leaf [3,4,12] [14,0,1,9,10,5] 0 1)
noncomputable def l445 : Cert := (.leaf [3,4,12] [14,0,1,9,10,5] 1 1)
noncomputable def l446 : Cert := (.leaf [3,4,12,7,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l447 : Cert := (.leaf [3,4,12,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l448 : Cert := (.leaf [3,4,12,11] [14,0,1,9,10,5] 0 1)
noncomputable def l449 : Cert := (.leaf [3,4,12,13,0,7,8,2] [14,1,9,10,5,6] 0 0)
noncomputable def l450 : Cert := (.leaf [3,4,12,13,2] [14,0,1,9,10,5] 0 1)
noncomputable def l451 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10,5] 0 1)
noncomputable def l452 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10,5] 1 1)
noncomputable def l453 : Cert := (.leaf [3,4,12,13,7,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l454 : Cert := (.leaf [3,4,12,13,8,2] [14,0,1,9,10,5] 0 1)
noncomputable def l455 : Cert := (.leaf [3,4,12,13,11] [14,0,1,9,10,5] 0 1)
noncomputable def l456 : Cert := (.leaf [3,4,12,13] [14,0,1,9,10,5] 2 1)
noncomputable def l495 : Cert := (.leaf [3,5,6] [14,1,2,11,4,12,13] 1 1)
noncomputable def l496 : Cert := (.leaf [3,5,6] [14,1,2,11,4,12,13,9] 1 2)
noncomputable def l497 : Cert := (.leaf [3,5,6] [14,1,2,11,4,12,13,10] 1 2)
noncomputable def l498 : Cert := (.leaf [3,5,6] [14,1,2,11,4,12,13] 1 0)
noncomputable def l538 : Cert := (.leaf [3,4,12,13,10] [14,0,1,9,5] 0 1)
noncomputable def l539 : Cert := (.leaf [3,4,12,13,10] [14,5,6] 0 0)
noncomputable def l542 : Cert := (.leaf [3,4,12,13,6,9,10] [14,0,1,2,5] 0 1)
noncomputable def l543 : Cert := (.leaf [3,4,12,13,6,9,10] [14,0,1,2,11,5] 0 1)
noncomputable def l552 : Cert := (.leaf [3,4,12,10] [14,1,2,13,6] 0 0)
noncomputable def l555 : Cert := (.leaf [3,4,12,10] [14,1,2,11,13,6] 0 0)
noncomputable def l557 : Cert := (.leaf [3,4,12,13,6,10] [14,0,1,2,5] 0 1)
noncomputable def l559 : Cert := (.leaf [3,4,12,13,6,10] [14,0,1,2,11,5] 0 1)
noncomputable def l560 : Cert := (.leaf [3,4,12,6,10] [14,0,1,2,13,5] 0 1)
noncomputable def l561 : Cert := (.leaf [3,4,12,6,10] [14,0,1,2,11,13,5] 0 1)
noncomputable def l565 : Cert := (.leaf [3,4,6,10] [14,0,1,2,11,12,5] 0 1)
noncomputable def l570 : Cert := (.leaf [3,4,10] [14,0,1,2,11,12,5] 0 1)
noncomputable def l571 : Cert := (.leaf [3,4,13,10] [14,0,1,2,11,12,5] 0 1)
noncomputable def l573 : Cert := (.leaf [3,5,0,1,10] [14,9,2,11,4,12,13,6] 0 0)
noncomputable def l619 : Cert := (.leaf [3,5,6,7,1,2] [14,0] 0 0)
noncomputable def l636 : Cert := (.leaf [3,4,2] [14,1,9,10,8] 0 1)
noncomputable def l637 : Cert := (.leaf [3,4] [14,1,9,10,8] 0 1)
noncomputable def l638 : Cert := (.leaf [3,4,11] [14,1,9,10,8] 0 1)
noncomputable def l657 : Cert := (.leaf [3,4,12,2] [14,1,9,10,8] 0 1)
noncomputable def l658 : Cert := (.leaf [3,4,12] [14,1,9,10,8] 0 1)
noncomputable def l659 : Cert := (.leaf [3,4,12] [14,1,9,10,8] 1 1)
noncomputable def l660 : Cert := (.leaf [3,4,12,11] [14,1,9,10,8] 0 1)
noncomputable def l667 : Cert := (.leaf [3,4,1,2] [14,0,7] 0 0)
noncomputable def l668 : Cert := (.leaf [3,4,8,2] [14,0,7] 0 0)
noncomputable def l669 : Cert := (.leaf [3,4,9,2] [14,0,7] 0 0)
noncomputable def l670 : Cert := (.leaf [3,4,10] [14,0,7] 0 0)
noncomputable def l673 : Cert := (.leaf [3,4,12,1,2] [14,0,7] 0 0)
noncomputable def l674 : Cert := (.leaf [3,4,12,8,2] [14,0,7] 0 0)
noncomputable def l675 : Cert := (.leaf [3,4,12,9,2] [14,0,7] 0 0)
noncomputable def l676 : Cert := (.leaf [3,4,12,10] [14,0,7] 0 0)
noncomputable def l681 : Cert := (.leaf [3,5,6,7,8,2] [14,0,1] 0 1)
noncomputable def l682 : Cert := (.leaf [3,4,12,13,6,7,8,2] [14,0,1,5] 0 1)
noncomputable def l685 : Cert := (.leaf [3,5,0,8,2] [14,1,7] 0 1)
noncomputable def l686 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2] 0 1)
noncomputable def l687 : Cert := (.leaf [3,4,12,13,6,7,1,9,10] [14,0,8,2,5] 0 1)
noncomputable def l688 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2] 0 2)
noncomputable def l689 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2] 0 0)
noncomputable def l694 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4] 0 1)
noncomputable def l695 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4] 0 0)
noncomputable def l697 : Cert := (.leaf [3,5,6,7,1,2] [14,0,8] 0 0)
noncomputable def l699 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11] 0 1)
noncomputable def l700 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11] 0 3)
noncomputable def l701 : Cert := (.leaf [3,4,12,13,6,7,1,9,10] [14,0,8,2,11,5] 0 1)
noncomputable def l702 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11] 0 2)
noncomputable def l703 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11] 0 0)
noncomputable def l704 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4,12] 0 1)
noncomputable def l705 : Cert := (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4,12] 0 0)
noncomputable def l708 : Cert := (.leaf [3,4,12,13,7,1,9,10] [14,0,8,2,6] 0 1)
noncomputable def l709 : Cert := (.leaf [3,5,0,8,6] [14,1,2,11,4,12,13,7] 2 1)
noncomputable def l710 : Cert := (.leaf [3,4,12,13,7,1,9,10] [14,0,8,2,11,6] 0 1)
noncomputable def l720 : Cert := (.leaf [3,5,6,7,1,9] [14,0,8,2,10] 0 3)
noncomputable def l721 : Cert := (.leaf [3,5,6,7,1,9] [14,0,8,2,11,10] 0 3)
noncomputable def l722 : Cert := (.leaf [3,4,12,6,7,1,9] [14,0,8,2,13,5] 0 1)
noncomputable def l723 : Cert := (.leaf [3,5,0,8,13] [14,1,2,11,4,12,6] 1 0)
noncomputable def l724 : Cert := (.leaf [3,4,12,6,7,1,9] [14,0,8,2,11,13,5] 0 1)
noncomputable def l725 : Cert := (.leaf [3,5,6,7,1] [14,0,8,2,9] 0 3)
noncomputable def l726 : Cert := (.leaf [3,5,6,7,1] [14,0,8,2,11,9] 0 3)
noncomputable def l727 : Cert := (.leaf [3,4,6,7,1] [14,0,8,2,12,5] 0 1)
noncomputable def l729 : Cert := (.leaf [3,4,6,7,1] [14,0,8,2,11,12,5] 0 1)
noncomputable def l731 : Cert := (.leaf [3,4,5,0,8] [14,1,2,11,7] 1 1)
noncomputable def l732 : Cert := (.leaf [3,5,0,8,11] [14,1,2,7] 0 1)
noncomputable def l733 : Cert := (.leaf [3,4,7,1] [14,0,8,2,12,5] 0 1)
noncomputable def l735 : Cert := (.leaf [3,4,7,1] [14,0,8,2,11,12,5] 0 1)
noncomputable def l736 : Cert := (.leaf [3,4,13,7,1] [14,0,8,2,12,5] 0 1)
noncomputable def l738 : Cert := (.leaf [3,4,13,7,1] [14,0,8,2,11,12,5] 0 1)
noncomputable def l739 : Cert := (.leaf [3,4,6,7,1,9] [14,0,8,2,12,5] 0 1)
noncomputable def l740 : Cert := (.leaf [3,5,0,8,12] [14,1,2,11,4,6] 1 0)
noncomputable def l741 : Cert := (.leaf [3,4,6,7,1,9] [14,0,8,2,11,12,5] 0 1)
noncomputable def l742 : Cert := (.leaf [3,4,7,1,9] [14,0,8,2,12,5] 0 1)
noncomputable def l743 : Cert := (.leaf [3,4,7,1,2] [14,0,8,12,5] 0 1)
noncomputable def l744 : Cert := (.leaf [3,4,7,1,9] [14,0,8,2,11,12,5] 0 1)
noncomputable def l745 : Cert := (.leaf [3,4,13,7,1,9] [14,0,8,2,12,5] 0 1)
noncomputable def l746 : Cert := (.leaf [3,5,0,8,12] [14,1,2,11,4,13,6] 1 0)
noncomputable def l747 : Cert := (.leaf [3,4,13,7,1,9] [14,0,8,2,11,12,5] 0 1)
noncomputable def l748 : Cert := (.leaf [3,5,6,7,1,10] [14,0,8,2,9] 0 3)
noncomputable def l749 : Cert := (.leaf [3,5,6,7,1,10] [14,0,8,2,11,9] 0 3)
noncomputable def l753 : Cert := (.leaf [3,4,12,7,1,9] [14,0,8,2,13,5] 0 1)
noncomputable def l754 : Cert := (.leaf [3,5,0,8,13] [14,1,2,11,4,12,7] 1 1)
noncomputable def l755 : Cert := (.leaf [3,4,12,7,1,9] [14,0,8,2,11,13,5] 0 1)
noncomputable def l756 : Cert := (.leaf [3,5,0,8,11] [14,1,2,4,6] 0 0)
noncomputable def l757 : Cert := (.leaf [3,5,0,8,11] [14,1,2,4,7] 0 1)
noncomputable def l758 : Cert := (.leaf [3,5,0,8,11] [14,1,2,4,12,7] 0 1)
noncomputable def l762 : Cert := (.leaf [3,4,12,6,7,1,9,10] [14,0,8,2,13,5] 0 1)
noncomputable def l763 : Cert := (.leaf [3,4,12,6,7,1,9,10] [14,0,8,2,11,13,5] 0 1)
noncomputable def l764 : Cert := (.leaf [3,5,6,7,1] [14,0,8,2,10] 0 3)
noncomputable def l765 : Cert := (.leaf [3,5,6,7,1] [14,0,8,2,11,10] 0 3)
noncomputable def l766 : Cert := (.leaf [3,4,6,7,1,9,10] [14,0,8,2,12,5] 0 1)
noncomputable def l767 : Cert := (.leaf [3,4,6,7,1,9,10] [14,0,8,2,11,12,5] 0 1)
noncomputable def l768 : Cert := (.leaf [3,4,7,1,9,10] [14,0,8,2,12,5] 0 1)
noncomputable def l769 : Cert := (.leaf [3,4,7,1,9,10] [14,0,8,2,11,12,5] 0 1)
noncomputable def l770 : Cert := (.leaf [3,4,13,7,1,9,10] [14,0,8,2,12,5] 0 1)
noncomputable def l771 : Cert := (.leaf [3,4,13,7,1,9,10] [14,0,8,2,11,12,5] 0 1)
noncomputable def l772 : Cert := (.leaf [3,4,12,7,1,9,10] [14,0,8,2,13,5] 0 1)
noncomputable def l773 : Cert := (.leaf [3,4,12,7,1,9,10] [14,0,8,2,11,13,5] 0 1)
noncomputable def d25 : Cert := (.split 11 0 l105 (.split 11 1 (.leaf [3,0,7,8,4,5] [14,1,2,11] 1 1) (.split 11 2 l106 (.split 11 5 l107 (.split 11 6 (.leaf [3,0,7,8,4,5] [14,1,2,11,6] 1 1) (.split 11 7 l108 (.split 11 8 l109 (.split 11 9 (.leaf [3,0,7,8,4,5] [14,1,2,11,9] 1 2) (.split 11 10 (.leaf [3,0,7,8,4,5] [14,1,2,11,10] 1 2) (.split 11 12 (.leaf [3,0,7,8,4,5] [14,1,2,11,12,13,6] 1 1) (.split 11 13 (.leaf [3,0,7,8,4,5] [14,1,2,11,13,6] 1 1) (.split 11 14 l110 (.dead 11)))))))))))))
noncomputable def d43 : Cert := (.split 2 0 l93 (.split 2 1 (.leaf [3,0,7,8,11] [14,1,2] 0 1) (.split 2 4 l143 (.split 2 5 l94 (.split 2 6 (.leaf [3,0,7,8,11] [14,1,2,6] 0 1) (.split 2 7 l95 (.split 2 8 l96 (.split 2 9 (.leaf [3,0,7,8,11] [14,1,2,9] 0 2) (.split 2 10 (.leaf [3,0,7,8,11] [14,1,2,10] 0 2) (.split 2 12 l147 (.split 2 13 l148 (.split 2 14 l97 (.dead 2)))))))))))))
noncomputable def d47 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d25 (.split 8 5 l24 (.split 8 6 l121 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d43 (.split 8 12 l122 (.split 8 13 l123 (.split 8 14 l104 (.dead 8)))))))))))))
noncomputable def d74 : Cert := (.split 11 0 l105 (.split 11 1 l167 (.split 11 2 l106 (.split 11 5 l107 (.split 11 6 l161 (.split 11 7 l108 (.split 11 8 l109 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l170 (.split 11 13 l171 (.split 11 14 l110 (.dead 11)))))))))))))
noncomputable def d92 : Cert := (.split 2 0 l93 (.split 2 1 l172 (.split 2 4 l173 (.split 2 5 l94 (.split 2 6 l158 (.split 2 7 l95 (.split 2 8 l96 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l176 (.split 2 13 l177 (.split 2 14 l97 (.dead 2)))))))))))))
noncomputable def d105 : Cert := (.split 4 0 (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4] 0 1) (.split 4 1 l182 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l183 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l59 (.split 4 13 l186 (.split 4 14 l102 (.dead 4)))))))))))))
noncomputable def d118 : Cert := (.split 12 0 (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4,12] 0 1) (.split 12 1 l203 (.split 12 2 l76 (.split 12 3 l77 (.split 12 4 l78 (.split 12 6 l204 (.split 12 7 l79 (.split 12 8 l80 (.split 12 9 l205 (.split 12 10 l206 (.split 12 11 l81 (.split 12 14 l112 (.dead 12)))))))))))))
noncomputable def d120 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d74 (.split 8 5 l24 (.split 8 6 l160 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d92 (.split 8 12 d105 (.split 8 13 d118 (.split 8 14 l104 (.dead 8)))))))))))))
noncomputable def d138 : Cert := (.split 1 0 (.leaf [3,5,0,1] [14,9,2,11,4,12,13,6] 2 0) (.split 1 3 l208 (.split 1 4 l4 (.split 1 5 l89 (.split 1 6 l5 (.split 1 7 (.leaf [3,5,0,1,7] [14,9,2,11,4,12,13,6] 3 0) (.split 1 8 l210 (.split 1 10 l211 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d151 : Cert := (.split 9 0 (.leaf [3,5,0,1,9] [14,10,2,11,4,12,13,6] 2 0) (.split 9 1 l28 (.split 9 3 l217 (.split 9 4 l29 (.split 9 5 l90 (.split 9 6 l30 (.split 9 7 (.leaf [3,5,0,1,9,7] [14,10,2,11,4,12,13,6] 3 0) (.split 9 8 l219 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d155 : Cert := (.split 14 2 l43 (.split 14 3 d120 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 d138 (.split 14 10 d151 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d173 : Cert := (.split 1 0 l225 (.split 1 3 l226 (.split 1 4 l4 (.split 1 5 l89 (.split 1 6 l5 (.split 1 7 l227 (.split 1 8 l228 (.split 1 10 l229 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d186 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 (.leaf [3,5,6,1,2] [14,0,7,8,4,12,13,10] 0 1) (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 (.leaf [3,5,6,1,2] [14,0,7,8,11,4,12,13,10] 0 1) (.split 8 12 (.leaf [3,5,6,1,2] [14,0,7,8,12,13,10] 0 1) (.split 8 13 (.leaf [3,5,6,1,2] [14,0,7,8,13,10] 0 1) (.split 8 14 l104 (.dead 8)))))))))))))
noncomputable def d190 : Cert := (.split 13 0 (.leaf [3,5,6,1,9,10] [14,0,7,8,2,11,4,12,13] 0 1) (.split 13 1 d155 (.split 13 2 l82 (.split 13 3 l83 (.split 13 4 l84 (.split 13 7 l85 (.split 13 8 l86 (.split 13 9 d173 (.split 13 10 d186 (.split 13 11 l87 (.split 13 12 l88 (.split 13 14 l114 (.dead 13)))))))))))))
noncomputable def d191 : Cert := (.split 3 0 d47 (.split 3 1 l10 (.split 3 2 l51 (.split 3 6 l98 (.split 3 7 l52 (.split 3 8 l53 (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 l54 (.split 3 12 l99 (.split 3 13 l100 (.split 3 14 d190 (.dead 3)))))))))))))
noncomputable def d214 : Cert := (.split 11 0 l288 (.split 11 1 l289 (.split 11 2 l290 (.split 11 5 l291 (.split 11 6 (.leaf [3,0,7,8,4,5] [14,1,2,11,6] 1 0) (.split 11 7 l292 (.split 11 8 l293 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l306 (.split 11 13 l307 (.split 11 14 l294 (.dead 11)))))))))))))
noncomputable def d232 : Cert := (.split 2 0 l274 (.split 2 1 l275 (.split 2 4 l143 (.split 2 5 l276 (.split 2 6 (.leaf [3,0,7,8,11] [14,1,2,6] 0 0) (.split 2 7 l277 (.split 2 8 l278 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l147 (.split 2 13 l148 (.split 2 14 l279 (.dead 2)))))))))))))
noncomputable def d236 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d214 (.split 8 5 l24 (.split 8 6 l121 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d232 (.split 8 12 l122 (.split 8 13 l123 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d273 : Cert := (.split 11 0 l288 (.split 11 1 l289 (.split 11 2 l290 (.split 11 5 l291 (.split 11 6 l316 (.split 11 7 l292 (.split 11 8 l293 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l323 (.split 11 13 (.leaf [3,4,12,6,9,10] [14,1,2,11,13,5] 0 0) (.split 11 14 l294 (.dead 11)))))))))))))
noncomputable def d291 : Cert := (.split 2 0 l274 (.split 2 1 l275 (.split 2 4 l324 (.split 2 5 l276 (.split 2 6 l315 (.split 2 7 l277 (.split 2 8 l278 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 (.leaf [3,4,12,6,9,10] [14,1,2,13,5] 0 0) (.split 2 14 l279 (.dead 2)))))))))))))
noncomputable def d304 : Cert := (.split 4 0 l283 (.split 4 1 l284 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l326 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l59 (.split 4 13 l327 (.split 4 14 l285 (.dead 4)))))))))))))
noncomputable def d307 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d273 (.split 8 5 l24 (.split 8 6 l237 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d291 (.split 8 12 d304 (.split 8 13 l320 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d324 : Cert := (.split 11 0 l288 (.split 11 1 l289 (.split 11 2 l290 (.split 11 5 l291 (.split 11 6 l316 (.split 11 7 l292 (.split 11 8 l293 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l333 (.split 11 13 (.leaf [3,4,12,9,10] [14,1,2,11,13,5] 0 0) (.split 11 14 l294 (.dead 11)))))))))))))
noncomputable def d342 : Cert := (.split 2 0 l274 (.split 2 1 l275 (.split 2 4 l334 (.split 2 5 l276 (.split 2 6 l315 (.split 2 7 l277 (.split 2 8 l278 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l335 (.split 2 13 (.leaf [3,4,12,9,10] [14,1,2,13,5] 0 0) (.split 2 14 l279 (.dead 2)))))))))))))
noncomputable def d355 : Cert := (.split 4 0 l283 (.split 4 1 l284 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l326 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l59 (.split 4 13 l327 (.split 4 14 l285 (.dead 4)))))))))))))
noncomputable def d358 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d324 (.split 8 5 l24 (.split 8 6 l237 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d342 (.split 8 12 d355 (.split 8 13 l205 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d371 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 (.leaf [3,5,6,9,2] [14,0,7,8,4,12,10] 0 1) (.split 8 5 l24 (.split 8 6 l237 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 (.leaf [3,5,6,9,2] [14,0,7,8,11,4,12,10] 0 1) (.split 8 12 (.leaf [3,5,6,9,2] [14,0,7,8,12,10] 0 1) (.split 8 13 l206 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d374 : Cert := (.split 12 0 (.leaf [3,5,6,9,10] [14,0,1,2,11,4,12] 0 1) (.split 12 1 l296 (.split 12 2 l76 (.split 12 3 l77 (.split 12 4 l78 (.split 12 6 d307 (.split 12 7 l79 (.split 12 8 l80 (.split 12 9 d358 (.split 12 10 d371 (.split 12 11 l81 (.split 12 14 l297 (.dead 12)))))))))))))
noncomputable def d387 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 (.leaf [3,5,6,9,2] [14,0,7,8,4,12,13,10] 0 1) (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 (.leaf [3,5,6,9,2] [14,0,7,8,11,4,12,13,10] 0 1) (.split 8 12 (.leaf [3,5,6,9,2] [14,0,7,8,12,13,10] 0 1) (.split 8 13 (.leaf [3,5,6,9,2] [14,0,7,8,13,10] 0 1) (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d391 : Cert := (.split 13 0 (.leaf [3,5,6,9,10] [14,0,1,2,11,4,12,13] 0 1) (.split 13 1 l299 (.split 13 2 l82 (.split 13 3 l83 (.split 13 4 l84 (.split 13 7 l85 (.split 13 8 l86 (.split 13 9 d374 (.split 13 10 d387 (.split 13 11 l87 (.split 13 12 l88 (.split 13 14 l300 (.dead 13)))))))))))))
noncomputable def d392 : Cert := (.split 3 0 d236 (.split 3 1 l10 (.split 3 2 l51 (.split 3 6 (.leaf [3,6,9,10] [14,1,2,11,4,5] 0 0) (.split 3 7 l52 (.split 3 8 l53 (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 l54 (.split 3 12 (.leaf [3,12,13,6,9,10] [14,1,2,11,4,5] 0 0) (.split 3 13 (.leaf [3,13,6,9,10] [14,1,2,11,4,5] 0 0) (.split 3 14 d391 (.dead 3)))))))))))))
noncomputable def d403 : Cert := (.split 14 2 l43 (.split 14 3 d392 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l208 (.split 14 10 (.leaf [3,5,0,1] [14,10,2,11,4,12,13,6] 0 0) (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d414 : Cert := (.split 1 0 l270 (.split 1 3 d403 (.split 1 4 l4 (.split 1 5 l89 (.split 1 6 l5 (.split 1 7 l271 (.split 1 8 l272 (.split 1 10 (.leaf [3,5,6,9,2] [14,0,1,10] 0 1) (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d441 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 l169 (.split 11 12 l306 (.split 11 13 l307 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d459 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l143 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l147 (.split 2 13 l148 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d463 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d441 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d459 (.split 8 12 l122 (.split 8 13 l123 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d507 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l324 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 l405 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d511 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d507 (.split 8 12 l189 (.split 8 13 l406 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d524 : Cert := (.split 4 0 l380 (.split 4 1 l381 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l413 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l382 (.split 4 10 l414 (.split 4 11 l59 (.split 4 13 l415 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d527 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d511 (.split 11 12 d524 (.split 11 13 l407 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d559 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l417 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l418 (.split 2 13 l341 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d563 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d559 (.split 8 12 l189 (.split 8 13 l206 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d576 : Cert := (.split 4 0 l380 (.split 4 1 l381 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l413 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l382 (.split 4 10 l414 (.split 4 11 l59 (.split 4 13 l415 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d579 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d563 (.split 11 12 d576 (.split 11 13 l352 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d582 : Cert := (.split 12 0 l397 (.split 12 1 l398 (.split 12 2 l76 (.split 12 3 l77 (.split 12 4 l78 (.split 12 6 d527 (.split 12 7 l79 (.split 12 8 l80 (.split 12 9 l399 (.split 12 10 d579 (.split 12 11 l81 (.split 12 14 l400 (.dead 12)))))))))))))
noncomputable def d583 : Cert := (.split 3 0 d463 (.split 3 1 l10 (.split 3 2 l51 (.split 3 6 l377 (.split 3 7 l52 (.split 3 8 l53 (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 l54 (.split 3 12 l378 (.split 3 13 l379 (.split 3 14 d582 (.dead 3)))))))))))))
noncomputable def d594 : Cert := (.split 14 2 l43 (.split 14 3 d583 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l208 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d615 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 l169 (.split 11 12 l306 (.split 11 13 l307 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d633 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l143 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l147 (.split 2 13 l148 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d637 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d615 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d633 (.split 8 12 l122 (.split 8 13 l123 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d681 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l324 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 l405 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d685 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d681 (.split 8 12 l189 (.split 8 13 l406 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d698 : Cert := (.split 4 0 l380 (.split 4 1 l381 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l413 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l382 (.split 4 10 l414 (.split 4 11 l59 (.split 4 13 l415 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d701 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d685 (.split 11 12 d698 (.split 11 13 l407 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d733 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l417 (.split 2 5 l372 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l418 (.split 2 13 l341 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d737 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d733 (.split 8 12 l189 (.split 8 13 l206 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d750 : Cert := (.split 4 0 l380 (.split 4 1 l381 (.split 4 2 l55 (.split 4 3 l56 (.split 4 6 l413 (.split 4 7 l57 (.split 4 8 l58 (.split 4 9 l382 (.split 4 10 l414 (.split 4 11 l59 (.split 4 13 l415 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d753 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l392 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d737 (.split 11 12 d750 (.split 11 13 l352 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d756 : Cert := (.split 12 0 l397 (.split 12 1 l398 (.split 12 2 l76 (.split 12 3 l77 (.split 12 4 l78 (.split 12 6 d701 (.split 12 7 l79 (.split 12 8 l80 (.split 12 9 l399 (.split 12 10 d753 (.split 12 11 l81 (.split 12 14 l400 (.dead 12)))))))))))))
noncomputable def d757 : Cert := (.split 3 0 d637 (.split 3 1 l10 (.split 3 2 l51 (.split 3 6 l377 (.split 3 7 l52 (.split 3 8 l53 (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 l54 (.split 3 12 l378 (.split 3 13 l379 (.split 3 14 d756 (.dead 3)))))))))))))
noncomputable def d768 : Cert := (.split 14 2 l43 (.split 14 3 d757 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l211 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d773 : Cert := (.split 1 0 l367 (.split 1 3 d594 (.split 1 4 l4 (.split 1 5 l89 (.split 1 6 l5 (.split 1 7 l368 (.split 1 8 l369 (.split 1 10 d768 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d777 : Cert := (.split 13 0 (.leaf [3,5,6,10] [14,0,1,2,11,4,12,13] 0 1) (.split 13 1 l402 (.split 13 2 l82 (.split 13 3 l83 (.split 13 4 l84 (.split 13 7 l85 (.split 13 8 l86 (.split 13 9 l403 (.split 13 10 d773 (.split 13 11 l87 (.split 13 12 l88 (.split 13 14 l404 (.dead 13)))))))))))))
noncomputable def d787 : Cert := (.split 9 0 l386 (.split 9 1 l28 (.split 9 3 d777 (.split 9 4 l29 (.split 9 5 l90 (.split 9 6 l30 (.split 9 7 l387 (.split 9 8 l388 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d791 : Cert := (.split 6 1 d191 (.split 6 2 (.leaf [3,5,6,2] [14,0,1,9,10] 0 1) (.split 6 3 (.leaf [3,5,6] [14,0,1,9,10] 0 1) (.split 6 4 (.leaf [3,4,5,6] [14,0,1,9,10] 1 1) (.split 6 5 (.leaf [3,5,6] [14,0,1,9,10] 1 1) (.split 6 7 (.leaf [3,5,6,7,8,2] [14,0,1,9,10] 0 1) (.split 6 8 (.leaf [3,5,6,8,2] [14,0,1,9,10] 0 1) (.split 6 9 d414 (.split 6 10 d787 (.split 6 11 (.leaf [3,5,6,11] [14,0,1,9,10] 0 1) (.split 6 12 (.leaf [3,5,6,12] [14,0,1,9,10] 1 1) (.split 6 13 (.leaf [3,5,6,13] [14,0,1,9,10] 1 1) (.dead 6)))))))))))))
noncomputable def d792 : Cert := (.split 5 1 l13 (.split 5 2 (.leaf [3,5,2] [14,0,1,9,10] 0 1) (.split 5 3 l14 (.split 5 4 (.leaf [3,4,5] [14,0,1,9,10] 1 1) (.split 5 7 (.leaf [3,5,7,8,2] [14,0,1,9,10] 0 1) (.split 5 8 (.leaf [3,5,8,2] [14,0,1,9,10] 0 1) (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [3,5,11] [14,0,1,9,10] 0 1) (.split 5 12 (.leaf [3,5,12] [14,0,1,9,10] 1 1) (.split 5 13 (.leaf [3,5,13] [14,0,1,9,10] 1 1) (.split 5 14 d791 (.dead 5)))))))))))))
noncomputable def d814 : Cert := (.split 13 0 l449 (.split 13 1 l495 (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 l496 (.split 13 10 l497 (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l498 (.dead 13)))))))))))))
noncomputable def d822 : Cert := (.split 6 1 l98 (.split 6 2 l434 (.split 6 3 l435 (.split 6 4 l436 (.split 6 5 d814 (.split 6 7 l437 (.split 6 8 l438 (.split 6 9 (.leaf [3,6,9,10] [14,0,1,2,11,4,5] 0 1) (.split 6 10 (.leaf [3,6,10] [14,0,1,2,11,4,5] 0 1) (.split 6 11 l439 (.split 6 12 l440 (.split 6 13 l441 (.dead 6)))))))))))))
noncomputable def d844 : Cert := (.split 13 0 l449 (.split 13 1 (.leaf [3,12,13,1,9,10] [14,0,7,8,2,11,4,5] 0 1) (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 (.leaf [3,12,13,9,10] [14,0,1,2,11,4,5] 0 1) (.split 13 10 (.leaf [3,12,13,10] [14,0,1,2,11,4,5] 0 1) (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l498 (.dead 13)))))))))))))
noncomputable def d852 : Cert := (.split 6 1 l99 (.split 6 2 l434 (.split 6 3 l435 (.split 6 4 l436 (.split 6 5 d844 (.split 6 7 l437 (.split 6 8 l438 (.split 6 9 (.leaf [3,12,13,6,9,10] [14,0,1,2,11,4,5] 0 1) (.split 6 10 (.leaf [3,12,13,6,10] [14,0,1,2,11,4,5] 0 1) (.split 6 11 l439 (.split 6 12 l440 (.split 6 13 l441 (.dead 6)))))))))))))
noncomputable def d869 : Cert := (.split 13 0 l449 (.split 13 1 (.leaf [3,13,1,9,10] [14,0,7,8,2,11,4,5] 0 1) (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 (.leaf [3,13,9,10] [14,0,1,2,11,4,5] 0 1) (.split 13 10 (.leaf [3,13,10] [14,0,1,2,11,4,5] 0 1) (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l498 (.dead 13)))))))))))))
noncomputable def d877 : Cert := (.split 6 1 l100 (.split 6 2 l434 (.split 6 3 l435 (.split 6 4 l436 (.split 6 5 d869 (.split 6 7 l437 (.split 6 8 l438 (.split 6 9 (.leaf [3,13,6,9,10] [14,0,1,2,11,4,5] 0 1) (.split 6 10 (.leaf [3,13,6,10] [14,0,1,2,11,4,5] 0 1) (.split 6 11 l439 (.split 6 12 l440 (.split 6 13 l441 (.dead 6)))))))))))))
noncomputable def d894 : Cert := (.split 11 0 l105 (.split 11 1 l167 (.split 11 2 l106 (.split 11 5 l107 (.split 11 6 l161 (.split 11 7 l108 (.split 11 8 l109 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l170 (.split 11 13 l171 (.split 11 14 l110 (.dead 11)))))))))))))
noncomputable def d912 : Cert := (.split 2 0 l93 (.split 2 1 l172 (.split 2 4 l173 (.split 2 5 l94 (.split 2 6 l158 (.split 2 7 l95 (.split 2 8 l96 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l176 (.split 2 13 l177 (.split 2 14 l97 (.dead 2)))))))))))))
noncomputable def d925 : Cert := (.split 4 0 l427 (.split 4 1 l182 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l183 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l432 (.split 4 13 l186 (.split 4 14 l102 (.dead 4)))))))))))))
noncomputable def d938 : Cert := (.split 12 0 l442 (.split 12 1 l203 (.split 12 2 l443 (.split 12 3 l444 (.split 12 4 l445 (.split 12 6 l204 (.split 12 7 l446 (.split 12 8 l447 (.split 12 9 l205 (.split 12 10 l206 (.split 12 11 l448 (.split 12 14 l112 (.dead 12)))))))))))))
noncomputable def d940 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d894 (.split 8 5 l24 (.split 8 6 l160 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d912 (.split 8 12 d925 (.split 8 13 d938 (.split 8 14 l104 (.dead 8)))))))))))))
noncomputable def d951 : Cert := (.split 14 2 l43 (.split 14 3 d940 (.split 14 4 l44 (.split 14 5 (.leaf [3,4,12,13,1,2] [14,5,6] 0 0) (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 (.leaf [3,4,12,13,1,2] [14,9,10,5,6] 0 0) (.split 14 10 (.leaf [3,4,12,13,1,2] [14,10,5,6] 0 0) (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d969 : Cert := (.split 1 0 l225 (.split 1 3 l226 (.split 1 4 l4 (.split 1 5 (.leaf [3,5,6,1] [14,0,7,8,2,11,4,12,13,9] 1 4) (.split 1 6 l5 (.split 1 7 l227 (.split 1 8 l228 (.split 1 10 l229 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d982 : Cert := (.split 9 0 l262 (.split 9 1 l28 (.split 9 3 (.leaf [3,5,6,1,9] [14,0,7,8,2,11,4,12,13,10] 0 4) (.split 9 4 l29 (.split 9 5 l538 (.split 9 6 l30 (.split 9 7 l264 (.split 9 8 l265 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d986 : Cert := (.split 13 0 l449 (.split 13 1 d951 (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 d969 (.split 13 10 d982 (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l114 (.dead 13)))))))))))))
noncomputable def d1002 : Cert := (.split 13 0 l449 (.split 13 1 l495 (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 l496 (.split 13 10 l497 (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l498 (.dead 13)))))))))))))
noncomputable def d1033 : Cert := (.split 11 0 l288 (.split 11 1 l289 (.split 11 2 l290 (.split 11 5 l543 (.split 11 6 l316 (.split 11 7 l292 (.split 11 8 l293 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l323 (.split 11 13 (.leaf [3,4,12,6,9,10] [14,0,1,2,11,13,5] 0 1) (.split 11 14 l294 (.dead 11)))))))))))))
noncomputable def d1051 : Cert := (.split 2 0 l274 (.split 2 1 l275 (.split 2 4 l324 (.split 2 5 l542 (.split 2 6 l315 (.split 2 7 l277 (.split 2 8 l278 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 (.leaf [3,4,12,6,9,10] [14,0,1,2,13,5] 0 1) (.split 2 14 l279 (.dead 2)))))))))))))
noncomputable def d1064 : Cert := (.split 4 0 l427 (.split 4 1 l284 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l326 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l432 (.split 4 13 l327 (.split 4 14 l285 (.dead 4)))))))))))))
noncomputable def d1067 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1033 (.split 8 5 l24 (.split 8 6 l237 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1051 (.split 8 12 d1064 (.split 8 13 l320 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d1084 : Cert := (.split 11 0 l288 (.split 11 1 l289 (.split 11 2 l290 (.split 11 5 l543 (.split 11 6 l316 (.split 11 7 l292 (.split 11 8 l293 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l333 (.split 11 13 (.leaf [3,4,12,9,10] [14,1,2,11,13,6] 0 0) (.split 11 14 l294 (.dead 11)))))))))))))
noncomputable def d1102 : Cert := (.split 2 0 l274 (.split 2 1 l275 (.split 2 4 l334 (.split 2 5 l542 (.split 2 6 l315 (.split 2 7 l277 (.split 2 8 l278 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l335 (.split 2 13 (.leaf [3,4,12,9,10] [14,1,2,13,6] 0 0) (.split 2 14 l279 (.dead 2)))))))))))))
noncomputable def d1115 : Cert := (.split 4 0 l427 (.split 4 1 l284 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l326 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l184 (.split 4 10 l185 (.split 4 11 l432 (.split 4 13 l327 (.split 4 14 l285 (.dead 4)))))))))))))
noncomputable def d1118 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1084 (.split 8 5 l24 (.split 8 6 l237 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1102 (.split 8 12 d1115 (.split 8 13 l205 (.split 8 14 l287 (.dead 8)))))))))))))
noncomputable def d1131 : Cert := (.split 9 0 (.leaf [3,4,12,10] [14,0,1,9] 0 1) (.split 9 1 l28 (.split 9 3 (.leaf [3,5,6,9] [14,1,2,11,4,12,10] 0 2) (.split 9 4 l29 (.split 9 5 (.leaf [3,4,12,10] [14,0,1,9,5] 0 1) (.split 9 6 l30 (.split 9 7 (.leaf [3,4,12,10] [14,1,9,7] 0 1) (.split 9 8 (.leaf [3,4,12,10] [14,1,9,8] 0 1) (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d1134 : Cert := (.split 12 0 l442 (.split 12 1 l296 (.split 12 2 l443 (.split 12 3 l444 (.split 12 4 l445 (.split 12 6 d1067 (.split 12 7 l446 (.split 12 8 l447 (.split 12 9 d1118 (.split 12 10 d1131 (.split 12 11 l448 (.split 12 14 l297 (.dead 12)))))))))))))
noncomputable def d1145 : Cert := (.split 14 2 l43 (.split 14 3 d1134 (.split 14 4 l44 (.split 14 5 (.leaf [3,4,12,13,9,2] [14,5,6] 0 0) (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l208 (.split 14 10 (.leaf [3,4,12,13,9,2] [14,10,5,6] 0 0) (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d1158 : Cert := (.split 9 0 l262 (.split 9 1 l28 (.split 9 3 (.leaf [3,5,6,9] [14,1,2,11,4,12,13,10] 0 2) (.split 9 4 l29 (.split 9 5 l538 (.split 9 6 l30 (.split 9 7 l264 (.split 9 8 l265 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d1162 : Cert := (.split 13 0 l449 (.split 13 1 l299 (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 d1145 (.split 13 10 d1158 (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l300 (.dead 13)))))))))))))
noncomputable def d1173 : Cert := (.split 1 0 l270 (.split 1 3 d1162 (.split 1 4 l4 (.split 1 5 (.leaf [3,4,12,13,6,9,2] [14,0,1,5] 0 1) (.split 1 6 l5 (.split 1 7 l271 (.split 1 8 l272 (.split 1 10 (.leaf [3,4,12,13,6,9,2] [14,0,1,10,5] 0 1) (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1219 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l324 (.split 2 5 l557 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 l560 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d1223 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1219 (.split 8 12 l189 (.split 8 13 l406 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d1236 : Cert := (.split 4 0 l427 (.split 4 1 l381 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l565 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l382 (.split 4 10 (.leaf [3,4,10] [14,1,2,11,12,6] 0 0) (.split 4 11 l432 (.split 4 13 (.leaf [3,4,13,10] [14,1,2,11,12,6] 0 0) (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d1239 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l559 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d1223 (.split 11 12 d1236 (.split 11 13 l561 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d1271 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l417 (.split 2 5 l557 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l418 (.split 2 13 l552 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d1275 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1271 (.split 8 12 l189 (.split 8 13 l206 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d1288 : Cert := (.split 4 0 l427 (.split 4 1 l381 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l565 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l382 (.split 4 10 l570 (.split 4 11 l432 (.split 4 13 l571 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d1291 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l559 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d1275 (.split 11 12 d1288 (.split 11 13 l555 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d1294 : Cert := (.split 12 0 l442 (.split 12 1 l398 (.split 12 2 l443 (.split 12 3 l444 (.split 12 4 l445 (.split 12 6 d1239 (.split 12 7 l446 (.split 12 8 l447 (.split 12 9 l399 (.split 12 10 d1291 (.split 12 11 l448 (.split 12 14 l400 (.dead 12)))))))))))))
noncomputable def d1305 : Cert := (.split 14 2 l43 (.split 14 3 d1294 (.split 14 4 l44 (.split 14 5 l539 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l208 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d1345 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l324 (.split 2 5 l557 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l325 (.split 2 13 l560 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d1349 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1345 (.split 8 12 l189 (.split 8 13 l406 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d1362 : Cert := (.split 4 0 l427 (.split 4 1 l381 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l565 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l382 (.split 4 10 l570 (.split 4 11 l432 (.split 4 13 l571 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d1365 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l559 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d1349 (.split 11 12 d1362 (.split 11 13 l561 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d1397 : Cert := (.split 2 0 l370 (.split 2 1 l371 (.split 2 4 l417 (.split 2 5 l557 (.split 2 6 l357 (.split 2 7 l373 (.split 2 8 l374 (.split 2 9 l375 (.split 2 10 l175 (.split 2 12 l418 (.split 2 13 l552 (.split 2 14 l376 (.dead 2)))))))))))))
noncomputable def d1401 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 l169 (.split 8 5 l24 (.split 8 6 l259 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1397 (.split 8 12 l189 (.split 8 13 l206 (.split 8 14 l385 (.dead 8)))))))))))))
noncomputable def d1414 : Cert := (.split 4 0 l427 (.split 4 1 l381 (.split 4 2 l428 (.split 4 3 l429 (.split 4 6 l565 (.split 4 7 l430 (.split 4 8 l431 (.split 4 9 l382 (.split 4 10 l570 (.split 4 11 l432 (.split 4 13 l571 (.split 4 14 l383 (.dead 4)))))))))))))
noncomputable def d1417 : Cert := (.split 11 0 l389 (.split 11 1 l390 (.split 11 2 l391 (.split 11 5 l559 (.split 11 6 l365 (.split 11 7 l393 (.split 11 8 l394 (.split 11 9 l395 (.split 11 10 d1401 (.split 11 12 d1414 (.split 11 13 l555 (.split 11 14 l396 (.dead 11)))))))))))))
noncomputable def d1420 : Cert := (.split 12 0 l442 (.split 12 1 l398 (.split 12 2 l443 (.split 12 3 l444 (.split 12 4 l445 (.split 12 6 d1365 (.split 12 7 l446 (.split 12 8 l447 (.split 12 9 l399 (.split 12 10 d1417 (.split 12 11 l448 (.split 12 14 l400 (.dead 12)))))))))))))
noncomputable def d1431 : Cert := (.split 14 2 l43 (.split 14 3 d1420 (.split 14 4 l44 (.split 14 5 l539 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 l573 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d1436 : Cert := (.split 1 0 l367 (.split 1 3 d1305 (.split 1 4 l4 (.split 1 5 (.leaf [3,4,12,13,6,10] [14,0,1,5] 0 1) (.split 1 6 l5 (.split 1 7 l368 (.split 1 8 l369 (.split 1 10 d1431 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1440 : Cert := (.split 13 0 l449 (.split 13 1 l402 (.split 13 2 l450 (.split 13 3 l451 (.split 13 4 l452 (.split 13 7 l453 (.split 13 8 l454 (.split 13 9 l403 (.split 13 10 d1436 (.split 13 11 l455 (.split 13 12 l456 (.split 13 14 l404 (.dead 13)))))))))))))
noncomputable def d1450 : Cert := (.split 9 0 l386 (.split 9 1 l28 (.split 9 3 d1440 (.split 9 4 l29 (.split 9 5 (.leaf [3,4,12,13,6,10] [14,0,1,9,5] 0 1) (.split 9 6 l30 (.split 9 7 l387 (.split 9 8 l388 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d1454 : Cert := (.split 6 1 d986 (.split 6 2 l434 (.split 6 3 l435 (.split 6 4 l436 (.split 6 5 d1002 (.split 6 7 l437 (.split 6 8 l438 (.split 6 9 d1173 (.split 6 10 d1450 (.split 6 11 l439 (.split 6 12 l440 (.split 6 13 l441 (.dead 6)))))))))))))
noncomputable def d1455 : Cert := (.split 3 0 (.leaf [3,0,7,8,2] [14,1,9,10,5,6] 0 0) (.split 3 1 l10 (.split 3 2 (.leaf [3,2] [14,0,1,9,10,5] 0 1) (.split 3 6 d822 (.split 3 7 (.leaf [3,7,8,2] [14,0,1,9,10,5] 0 1) (.split 3 8 (.leaf [3,8,2] [14,0,1,9,10,5] 0 1) (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 (.leaf [3,11] [14,0,1,9,10,5] 0 1) (.split 3 12 d852 (.split 3 13 d877 (.split 3 14 d1454 (.dead 3)))))))))))))
noncomputable def d1480 : Cert := (.split 6 1 (.leaf [3,5,6,1,2] [14,0] 0 0) (.split 6 2 (.leaf [3,5,6,2] [14,1,9,10,7] 0 1) (.split 6 3 (.leaf [3,5,6] [14,1,9,10,7] 0 1) (.split 6 4 (.leaf [3,4,5,6] [14,1,9,10,7] 1 1) (.split 6 5 (.leaf [3,5,6] [14,1,9,10,7] 1 1) (.split 6 7 l619 (.split 6 8 (.leaf [3,5,6,8,2] [14,1,9,10,7] 0 1) (.split 6 9 (.leaf [3,5,6,9,2] [14,0] 0 0) (.split 6 10 (.leaf [3,5,6,10] [14,0] 0 0) (.split 6 11 (.leaf [3,5,6,11] [14,1,9,10,7] 0 1) (.split 6 12 (.leaf [3,5,6,12] [14,1,9,10,7] 1 1) (.split 6 13 (.leaf [3,5,6,13] [14,1,9,10,7] 1 1) (.dead 6)))))))))))))
noncomputable def d1481 : Cert := (.split 0 2 (.leaf [3,5,0,2] [14,1,9,10,7] 0 1) (.split 0 3 l0 (.split 0 4 (.leaf [3,4,5,0] [14,1,9,10,7] 1 1) (.split 0 5 l1 (.split 0 6 (.leaf [3,5,0,6] [14,1,9,10,7] 2 1) (.split 0 8 (.leaf [3,5,0,8,2] [14,1,9,10,7] 0 1) (.split 0 9 l2 (.split 0 10 l3 (.split 0 11 (.leaf [3,5,0,11] [14,1,9,10,7] 0 1) (.split 0 12 (.leaf [3,5,0,12] [14,1,9,10,7] 1 1) (.split 0 13 (.leaf [3,5,0,13] [14,1,9,10,7] 1 1) (.split 0 14 d1480 (.dead 0)))))))))))))
noncomputable def d1533 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 (.leaf [3,0,8,4,5] [14,1,2,11,7] 1 1) (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l306 (.split 11 13 l307 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1551 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l143 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 (.leaf [3,0,8,11] [14,1,2,7] 0 1) (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l147 (.split 2 13 l148 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1555 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1533 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1551 (.split 8 12 l122 (.split 8 13 l123 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1593 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l729 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1611 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l727 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1615 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1593 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1611 (.split 8 12 (.leaf [3,4,6,7,1] [14,0,8,12,5] 0 1) (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1630 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l735 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1648 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l733 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1652 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1630 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1648 (.split 8 12 (.leaf [3,4,7,1] [14,0,8,12,5] 0 1) (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1671 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l738 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1689 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l736 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1693 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1671 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1689 (.split 8 12 (.leaf [3,4,13,7,1] [14,0,8,12,5] 0 1) (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1695 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d1615 (.split 4 7 d1652 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d1693 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d1718 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l741 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1736 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l739 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1740 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1718 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1736 (.split 8 12 l740 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1755 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l744 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1773 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l742 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1777 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1755 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1773 (.split 8 12 l743 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1796 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l747 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1814 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l745 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1818 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1796 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1814 (.split 8 12 l746 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1820 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d1740 (.split 4 7 d1777 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d1818 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d1839 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l741 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1857 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l739 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1861 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1839 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1857 (.split 8 12 l740 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1876 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l744 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1894 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l742 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1898 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1876 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1894 (.split 8 12 l743 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1917 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l747 (.split 11 13 l724 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d1935 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l745 (.split 2 13 l722 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d1939 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1917 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d1935 (.split 8 12 l746 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d1941 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d1861 (.split 4 7 d1898 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d1939 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d1946 : Cert := (.split 1 0 l681 (.split 1 3 d1695 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 d1820 (.split 1 10 d1941 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1964 : Cert := (.split 1 0 l681 (.split 1 3 l208 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 l210 (.split 1 10 l573 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1969 : Cert := (.split 14 2 l43 (.split 14 3 d1946 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 d1964 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d1990 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l741 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2008 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l756 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l739 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2012 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d1990 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2008 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2027 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l744 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2045 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l757 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l742 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2049 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2027 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2045 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2068 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l721 (.split 11 12 l747 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2086 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l720 (.split 2 12 l745 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2090 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2068 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2086 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2092 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2012 (.split 4 7 d2049 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2090 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2115 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l741 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2133 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l739 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2137 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2115 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2133 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2152 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l744 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2170 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l742 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2174 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2152 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2170 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2193 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l721 (.split 11 12 l747 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2211 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l720 (.split 2 12 l745 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2215 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2193 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2211 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2217 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2137 (.split 4 7 d2174 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2215 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2236 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l741 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2254 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l739 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2258 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2236 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2254 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2273 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l744 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2291 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l742 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2295 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2273 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2291 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2314 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l721 (.split 11 12 l747 (.split 11 13 l755 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2332 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l720 (.split 2 12 l745 (.split 2 13 l753 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2336 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2314 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2332 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2338 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2258 (.split 4 7 d2295 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2336 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2343 : Cert := (.split 1 0 l681 (.split 1 3 d2092 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 d2217 (.split 1 10 d2338 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2361 : Cert := (.split 1 0 l681 (.split 1 3 l208 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 l210 (.split 1 10 l573 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2366 : Cert := (.split 14 2 l43 (.split 14 3 d2343 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 d2361 (.split 14 10 l217 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d2372 : Cert := (.split 12 0 l704 (.split 12 1 l673 (.split 12 2 l657 (.split 12 3 l658 (.split 12 4 l659 (.split 12 6 d1969 (.split 12 7 d2366 (.split 12 8 l674 (.split 12 9 l675 (.split 12 10 l676 (.split 12 11 l660 (.split 12 14 l705 (.dead 12)))))))))))))
noncomputable def d2402 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l729 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2420 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l756 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l727 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2424 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2402 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2420 (.split 8 12 l740 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2439 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l735 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2457 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l757 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l733 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2461 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2439 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2457 (.split 8 12 l743 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2480 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l738 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2498 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l736 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2502 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2480 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2498 (.split 8 12 l746 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2504 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2424 (.split 4 7 d2461 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2502 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2527 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l767 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2545 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l756 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l766 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2549 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2527 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2545 (.split 8 12 l740 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2564 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l769 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2582 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l757 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l768 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2586 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2564 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2582 (.split 8 12 l743 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2605 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l771 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2623 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l770 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2627 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2605 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2623 (.split 8 12 l746 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2629 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2549 (.split 4 7 d2586 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2627 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2648 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l767 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2666 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l756 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l766 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2670 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2648 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2666 (.split 8 12 l740 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2685 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l769 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2703 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l757 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l768 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2707 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2685 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2703 (.split 8 12 l743 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2726 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l771 (.split 11 13 l763 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2744 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l324 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l770 (.split 2 13 l762 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2748 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2726 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2744 (.split 8 12 l746 (.split 8 13 l723 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2750 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2670 (.split 4 7 d2707 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2748 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2755 : Cert := (.split 1 0 l681 (.split 1 3 d2504 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 d2629 (.split 1 10 d2750 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2773 : Cert := (.split 1 0 l681 (.split 1 3 l208 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 l210 (.split 1 10 l573 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2778 : Cert := (.split 14 2 l43 (.split 14 3 d2755 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 d2773 (.split 14 10 l219 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d2799 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l767 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2817 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l766 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2821 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2799 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2817 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2836 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l769 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2854 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l768 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2858 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2836 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2854 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2877 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l726 (.split 11 10 l765 (.split 11 12 l771 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2895 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l725 (.split 2 10 l764 (.split 2 12 l770 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2899 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2877 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2895 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2901 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2821 (.split 4 7 d2858 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d2899 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d2924 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l767 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2942 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l766 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2946 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2924 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2942 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d2961 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l769 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d2979 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l768 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d2983 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d2961 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d2979 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d3002 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l168 (.split 11 10 l169 (.split 11 12 l771 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d3020 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l174 (.split 2 10 l175 (.split 2 12 l770 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d3024 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d3002 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d3020 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d3026 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d2946 (.split 4 7 d2983 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d3024 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d3045 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l767 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d3063 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l766 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d3067 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d3045 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d3063 (.split 8 12 l740 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d3082 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l769 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d3100 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l768 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d3104 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d3082 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d3100 (.split 8 12 l743 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d3123 : Cert := (.split 11 0 l699 (.split 11 1 l167 (.split 11 2 l700 (.split 11 5 l701 (.split 11 6 l710 (.split 11 7 l731 (.split 11 8 l702 (.split 11 9 l749 (.split 11 10 l169 (.split 11 12 l771 (.split 11 13 l773 (.split 11 14 l703 (.dead 11)))))))))))))
noncomputable def d3141 : Cert := (.split 2 0 l686 (.split 2 1 l172 (.split 2 4 l758 (.split 2 5 l687 (.split 2 6 l708 (.split 2 7 l732 (.split 2 8 l688 (.split 2 9 l748 (.split 2 10 l175 (.split 2 12 l770 (.split 2 13 l772 (.split 2 14 l689 (.dead 2)))))))))))))
noncomputable def d3145 : Cert := (.split 8 0 l22 (.split 8 3 l23 (.split 8 4 d3123 (.split 8 5 l24 (.split 8 6 l709 (.split 8 7 l25 (.split 8 9 l26 (.split 8 10 l27 (.split 8 11 d3141 (.split 8 12 l746 (.split 8 13 l754 (.split 8 14 l697 (.dead 8)))))))))))))
noncomputable def d3147 : Cert := (.split 4 0 l694 (.split 4 1 l667 (.split 4 2 l636 (.split 4 3 l637 (.split 4 6 d3067 (.split 4 7 d3104 (.split 4 8 l668 (.split 4 9 l669 (.split 4 10 l670 (.split 4 11 l638 (.split 4 13 d3145 (.split 4 14 l695 (.dead 4)))))))))))))
noncomputable def d3152 : Cert := (.split 1 0 l681 (.split 1 3 d2901 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 d3026 (.split 1 10 d3147 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3170 : Cert := (.split 1 0 l681 (.split 1 3 l208 (.split 1 4 l4 (.split 1 5 l682 (.split 1 6 l5 (.split 1 7 l685 (.split 1 8 l210 (.split 1 10 l573 (.split 1 11 l6 (.split 1 12 l7 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3175 : Cert := (.split 14 2 l43 (.split 14 3 d3152 (.split 14 4 l44 (.split 14 5 l91 (.split 14 6 l45 (.split 14 7 l46 (.split 14 8 l47 (.split 14 9 d3170 (.split 14 10 l219 (.split 14 11 l48 (.split 14 12 l49 (.split 14 13 l50 (.dead 14)))))))))))))
noncomputable def d3181 : Cert := (.split 12 0 l704 (.split 12 1 l673 (.split 12 2 l657 (.split 12 3 l658 (.split 12 4 l659 (.split 12 6 d2778 (.split 12 7 d3175 (.split 12 8 l674 (.split 12 9 l675 (.split 12 10 l676 (.split 12 11 l660 (.split 12 14 l705 (.dead 12)))))))))))))
noncomputable def d3186 : Cert := (.split 9 0 (.leaf [3,5,6,7,8,2] [14,0,1,9] 0 1) (.split 9 1 l28 (.split 9 3 d2372 (.split 9 4 l29 (.split 9 5 (.leaf [3,4,12,13,6,7,8,2] [14,0,1,9,5] 0 1) (.split 9 6 l30 (.split 9 7 (.leaf [3,5,0,8,2] [14,1,9,7] 0 1) (.split 9 8 d3181 (.split 9 11 l31 (.split 9 12 l32 (.split 9 13 l33 (.split 9 14 l34 (.dead 9)))))))))))))
noncomputable def d3187 : Cert := (.split 3 0 d1555 (.split 3 1 l10 (.split 3 2 (.leaf [3,2] [14,1,9,10,8] 0 1) (.split 3 6 (.leaf [3,6,7,1,9,10] [14,0,8,2,11,4,5] 0 1) (.split 3 7 (.leaf [3,7,1,9,10] [14,0,8,2,11,4,5] 0 1) (.split 3 8 (.leaf [3,8,2] [14,0,7] 0 0) (.split 3 9 l11 (.split 3 10 l12 (.split 3 11 (.leaf [3,11] [14,1,9,10,8] 0 1) (.split 3 12 (.leaf [3,12,13,6,7,1,9,10] [14,0,8,2,11,4,5] 0 1) (.split 3 13 (.leaf [3,13,6,7,1,9,10] [14,0,8,2,11,4,5] 0 1) (.split 3 14 d3186 (.dead 3)))))))))))))
noncomputable def d3194 : Cert := (.split 13 0 (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4,12,13] 0 1) (.split 13 1 (.leaf [3,4,12,13,1,2] [14,0,7] 0 0) (.split 13 2 (.leaf [3,4,12,13,2] [14,1,9,10,8] 0 1) (.split 13 3 (.leaf [3,4,12,13] [14,1,9,10,8] 0 1) (.split 13 4 (.leaf [3,4,12,13] [14,1,9,10,8] 1 1) (.split 13 7 d3187 (.split 13 8 (.leaf [3,4,12,13,8,2] [14,0,7] 0 0) (.split 13 9 (.leaf [3,4,12,13,9,2] [14,0,7] 0 0) (.split 13 10 (.leaf [3,4,12,13,10] [14,0,7] 0 0) (.split 13 11 (.leaf [3,4,12,13,11] [14,1,9,10,8] 0 1) (.split 13 12 (.leaf [3,4,12,13] [14,1,9,10,8] 2 1) (.split 13 14 (.leaf [3,5,6,7,1,9,10] [14,0,8,2,11,4,12,13] 0 0) (.dead 13)))))))))))))
noncomputable def d3195 : Cert := (.split 5 1 l13 (.split 5 2 (.leaf [3,5,2] [14,1,9,10,8] 0 1) (.split 5 3 l14 (.split 5 4 (.leaf [3,4,5] [14,1,9,10,8] 1 1) (.split 5 7 (.leaf [3,5,7,1,9,10] [14,0,8,2,11,4,12,13,6] 0 1) (.split 5 8 (.leaf [3,5,8,2] [14,0,7] 0 0) (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [3,5,11] [14,1,9,10,8] 0 1) (.split 5 12 (.leaf [3,5,12] [14,1,9,10,8] 1 1) (.split 5 13 (.leaf [3,5,13] [14,1,9,10,8] 1 1) (.split 5 14 d3194 (.dead 5)))))))))))))
noncomputable def d3202 : Cert := (.split 0 2 (.leaf [3,5,0,2] [14,1,9,10,8] 0 1) (.split 0 3 l0 (.split 0 4 (.leaf [3,4,5,0] [14,1,9,10,8] 1 1) (.split 0 5 l1 (.split 0 6 (.leaf [3,5,0,6] [14,1,9,10,8] 2 1) (.split 0 8 d3195 (.split 0 9 l2 (.split 0 10 l3 (.split 0 11 (.leaf [3,5,0,11] [14,1,9,10,8] 0 1) (.split 0 12 (.leaf [3,5,0,12] [14,1,9,10,8] 1 1) (.split 0 13 (.leaf [3,5,0,13] [14,1,9,10,8] 1 1) (.split 0 14 l619 (.dead 0)))))))))))))
noncomputable def d3209 : Cert := (.split 6 1 (.leaf [3,5,6,1,2] [14,0,7] 0 0) (.split 6 2 (.leaf [3,5,6,2] [14,1,9,10,8] 0 1) (.split 6 3 (.leaf [3,5,6] [14,1,9,10,8] 0 1) (.split 6 4 (.leaf [3,4,5,6] [14,1,9,10,8] 1 1) (.split 6 5 (.leaf [3,5,6] [14,1,9,10,8] 1 1) (.split 6 7 d3202 (.split 6 8 (.leaf [3,5,6,8,2] [14,0,7] 0 0) (.split 6 9 (.leaf [3,5,6,9,2] [14,0,7] 0 0) (.split 6 10 (.leaf [3,5,6,10] [14,0,7] 0 0) (.split 6 11 (.leaf [3,5,6,11] [14,1,9,10,8] 0 1) (.split 6 12 (.leaf [3,5,6,12] [14,1,9,10,8] 1 1) (.split 6 13 (.leaf [3,5,6,13] [14,1,9,10,8] 1 1) (.dead 6)))))))))))))
noncomputable def d3210 : Cert := (.split 7 0 (.leaf [3,5,0,7] [14,1,2,11,4,12,13,6] 2 0) (.split 7 2 (.leaf [3,5,0,7,2] [14,1,9,10,8] 0 1) (.split 7 3 (.leaf [3,5,0,7] [14,1,2,11,4,12,13,6] 0 0) (.split 7 4 (.leaf [3,4,5,0,7] [14,1,9,10,8] 1 1) (.split 7 5 (.leaf [3,5,0,7] [14,1,2,11,4,12,13,6] 1 0) (.split 7 6 (.leaf [3,5,0,7,6] [14,1,9,10,8] 2 1) (.split 7 9 (.leaf [3,5,0,7,9,10] [14,1,2,11,4,12,13,6] 0 0) (.split 7 10 (.leaf [3,5,0,7,10] [14,1,2,11,4,12,13,6] 0 0) (.split 7 11 (.leaf [3,5,0,7,11] [14,1,9,10,8] 0 1) (.split 7 12 (.leaf [3,5,0,7,12] [14,1,9,10,8] 1 1) (.split 7 13 (.leaf [3,5,0,7,13] [14,1,9,10,8] 1 1) (.split 7 14 d3209 (.dead 7)))))))))))))
noncomputable def d3216 : Cert := (.split 10 0 d792 (.split 10 1 (.leaf [3,5,0,7,8,2] [14,1,9,10] 0 1) (.split 10 4 (.leaf [3,5,0,7,8,2] [14,1,9,10,4,12,13,6] 0 0) (.split 10 5 d1455 (.split 10 6 (.leaf [3,5,0,7,8,2] [14,1,9,10,6] 0 0) (.split 10 7 d1481 (.split 10 8 d3210 (.split 10 9 (.leaf [3,5,0,7,8,2] [14,1,9,10] 0 2) (.split 10 11 (.leaf [3,5,0,7,8,2] [14,1,9,10,11,4,12,13,6] 0 0) (.split 10 12 (.leaf [3,5,0,7,8,2] [14,1,9,10,12,13,6] 0 0) (.split 10 13 (.leaf [3,5,0,7,8,2] [14,1,9,10,13,6] 0 0) (.split 10 14 (.leaf [3,5,0,7,8,2] [14,1,9,10] 0 0) (.dead 10)))))))))))))
noncomputable def cert : Cert := d3216

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 3 14 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29756_aux

theorem PEqualNP.Outside.L_lib_29756 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29756_aux.sound 15 PEqualNP.Outside.L_lib_29756_aux.NN 3 14 PEqualNP.Outside.L_lib_29756_aux.arcs PEqualNP.Outside.L_lib_29756_aux.cert (by decide) PEqualNP.Outside.L_lib_29756_aux.ok
