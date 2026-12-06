import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29161_aux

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

def NN : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]

def arcs : List ℕ := [7,8,41,42,67,68,100,107,133,134,166,172,192,205,225,226,232,257,258,290,291,298,322,323,356,357,384,390,416,417]

noncomputable def l13 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3] 0 2)
noncomputable def l14 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3] 0 0)
noncomputable def l15 : Cert := (.leaf [2,4,5,12,0,8] [6,13,1,9,3,7] 0 2)
noncomputable def l16 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,8] 0 2)
noncomputable def l17 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3] 0 3)
noncomputable def l18 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10,3] 0 3)
noncomputable def l19 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3] 0 1)
noncomputable def l20 : Cert := (.leaf [2,4,0,7] [6,13,1,9,3,11,5] 0 0)
noncomputable def l21 : Cert := (.leaf [2,4] [6,13,1,9,3,11,5] 0 0)
noncomputable def l22 : Cert := (.leaf [2,4,7] [6,13,1,9,3,11,5] 0 0)
noncomputable def l23 : Cert := (.leaf [2,4,8] [6,13,1,9,3,11,5] 0 0)
noncomputable def l24 : Cert := (.leaf [2,4,9] [6,13,1,10,3,11,5] 0 0)
noncomputable def l25 : Cert := (.leaf [2,4,10] [6,13,1,9,3,11,5] 0 0)
noncomputable def l26 : Cert := (.leaf [2,4,12,0,7] [6,13,1,9,3,11,5] 0 0)
noncomputable def l27 : Cert := (.leaf [2,3,11,5,12,0,7] [6,4] 0 0)
noncomputable def l28 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10] 0 2)
noncomputable def l29 : Cert := (.leaf [2,3,11,5,12,0,7] [6,13,1,10,4] 0 0)
noncomputable def l30 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10] 0 0)
noncomputable def l31 : Cert := (.leaf [2,4,5,12,0,8] [6,13,1,10,7] 0 2)
noncomputable def l32 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10,8] 0 2)
noncomputable def l33 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,10] 0 3)
noncomputable def l34 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10] 0 1)
noncomputable def l35 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11] 0 2)
noncomputable def l36 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11] 0 4)
noncomputable def l37 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11] 0 0)
noncomputable def l38 : Cert := (.leaf [2,4,5,12,0,8] [6,13,1,9,3,11,7] 0 2)
noncomputable def l39 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11,8] 0 2)
noncomputable def l40 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11] 0 3)
noncomputable def l41 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,10,3,11] 0 3)
noncomputable def l42 : Cert := (.leaf [2,4,5,12,0,7] [6,13,1,9,3,11] 0 1)
noncomputable def l43 : Cert := (.leaf [2,3,11,5,12,0,7] [6,13,4] 0 0)
noncomputable def l44 : Cert := (.leaf [2,4,5,12,0,7] [6,13] 0 0)
noncomputable def l87 : Cert := (.leaf [2,3,11,0,7] [6,13,1,10,5] 0 0)
noncomputable def l93 : Cert := (.leaf [2,4,5,12,8] [6,0,7,1,9,3,11] 0 1)
noncomputable def l96 : Cert := (.leaf [2,3,11,0,7] [6,13,5] 0 0)
noncomputable def l99 : Cert := (.leaf [2,3,4] [6,0,7,1,10] 1 1)
noncomputable def l100 : Cert := (.leaf [2,4,11] [6,0,7,1,10] 1 1)
noncomputable def l101 : Cert := (.leaf [2,3,4,5] [6,0,7,1,10] 1 1)
noncomputable def l102 : Cert := (.leaf [2,3,11,5] [6,0,7,1,10] 2 1)
noncomputable def l103 : Cert := (.leaf [2,3,4,5,12] [6,0,7,1,10] 1 1)
noncomputable def l104 : Cert := (.leaf [2,3,11,5,12] [6,0,7,1,10] 2 1)
noncomputable def l117 : Cert := (.leaf [2,4,1,9] [6,0,8] 0 1)
noncomputable def l119 : Cert := (.leaf [2,4,1,9] [6,0,8,5] 0 0)
noncomputable def l120 : Cert := (.leaf [2,4,1,9] [6,0,8] 0 0)
noncomputable def l121 : Cert := (.leaf [2,4,1,9] [6,0,7,8] 0 2)
noncomputable def l123 : Cert := (.leaf [2,4,1,9] [6,0,8,10] 0 1)
noncomputable def l125 : Cert := (.leaf [2,4,1,9] [6,0,8,12] 0 1)
noncomputable def l126 : Cert := (.leaf [2,4,1,9] [6,0,8,13] 0 1)
noncomputable def l131 : Cert := (.leaf [2,3,11,5,1,9] [6,0,8,4] 0 0)
noncomputable def l132 : Cert := (.leaf [2,3,11,5,13,1,9] [6,0,8,4] 0 0)
noncomputable def l144 : Cert := (.leaf [2,4,13,0,7] [6,1,9,3,11,5] 0 0)
noncomputable def l145 : Cert := (.leaf [2,4,13,0,7] [6,3,11,5] 0 0)
noncomputable def l146 : Cert := (.leaf [2,4,13,0,8] [6,7,1,9,3,11,5] 0 0)
noncomputable def l147 : Cert := (.leaf [2,4,13,0,7] [6,8,1,9,3,11,5] 0 0)
noncomputable def l148 : Cert := (.leaf [2,4,13,0,7] [6,9,3,11,5] 0 0)
noncomputable def l149 : Cert := (.leaf [2,4,13,0,7] [6,10,3,11,5] 0 0)
noncomputable def l151 : Cert := (.leaf [2,4,13,1,9] [6,0,8] 0 1)
noncomputable def l153 : Cert := (.leaf [2,4,13,1,9] [6,0,8,5] 0 0)
noncomputable def l154 : Cert := (.leaf [2,4,13,1,9] [6,0,8] 0 0)
noncomputable def l155 : Cert := (.leaf [2,4,13,1,9] [6,0,7,8] 0 2)
noncomputable def l159 : Cert := (.leaf [2,4,13,1,9] [6,0,8,12] 0 1)
noncomputable def l160 : Cert := (.leaf [2,4,13] [6,0,7,1,10] 0 1)
noncomputable def l161 : Cert := (.leaf [2,3,4,13] [6,0,7,1,10] 1 1)
noncomputable def l162 : Cert := (.leaf [2,4,13,7] [6,0,8,1,10] 0 1)
noncomputable def l163 : Cert := (.leaf [2,4,13,8] [6,0,7,1,10] 0 1)
noncomputable def l164 : Cert := (.leaf [2,4,13,9] [6,0,7,1,10] 0 1)
noncomputable def l166 : Cert := (.leaf [2,4,13,11] [6,0,7,1,10] 1 1)
noncomputable def l167 : Cert := (.leaf [2,3,0,7] [6,13,1,10,11,4] 0 0)
noncomputable def l169 : Cert := (.leaf [2,3,5,12,0,7] [6,13,1,10,11,4] 0 0)
noncomputable def l170 : Cert := (.leaf [2,3,12,0,7] [6,13,1,10,11,4] 0 0)
noncomputable def l196 : Cert := (.leaf [2,3] [6,13,1,10,11,4] 0 0)
noncomputable def l199 : Cert := (.leaf [2,4,5,0,7] [6,13,1,9,3,11,12] 0 0)
noncomputable def l200 : Cert := (.leaf [2,4,5] [6,13,1,9,3,11,12] 0 0)
noncomputable def l201 : Cert := (.leaf [2,4,5] [6,13,1,9,3,11,12] 1 0)
noncomputable def l202 : Cert := (.leaf [2,4,5,7] [6,13,1,9,3,11,12] 0 0)
noncomputable def l203 : Cert := (.leaf [2,4,5,8] [6,13,1,9,3,11,12] 0 0)
noncomputable def l204 : Cert := (.leaf [2,4,5,9] [6,13,1,10,3,11,12] 0 0)
noncomputable def l205 : Cert := (.leaf [2,4,5,10] [6,13,1,9,3,11,12] 0 0)
noncomputable def l206 : Cert := (.leaf [2,3,11,12,0,7] [6,5] 0 0)
noncomputable def l207 : Cert := (.leaf [2,3,11,12,0,7] [6,13,1,10,5] 0 0)
noncomputable def l208 : Cert := (.leaf [2,3,11,12,0,7] [6,13,5] 0 0)
noncomputable def l213 : Cert := (.leaf [2,3,11,12,8] [6,0,7,1,10] 0 1)
noncomputable def l219 : Cert := (.leaf [2,4,1,9] [6,0,8,3,11,5] 0 0)
noncomputable def l220 : Cert := (.leaf [2,4,1,10] [6,0,8,9,3,11,5] 0 0)
noncomputable def l221 : Cert := (.leaf [2,4,1,9] [6,0,8,11,5] 0 0)
noncomputable def l229 : Cert := (.leaf [2,4,13,0,7] [6,12] 0 0)
noncomputable def l230 : Cert := (.leaf [2,4,13,1,9] [6,0,8,3,11,5] 0 0)
noncomputable def l231 : Cert := (.leaf [2,4,13,1,10] [6,0,8,9,3,11,5] 0 0)
noncomputable def l232 : Cert := (.leaf [2,4,13,1,9] [6,0,8,11,5] 0 0)
noncomputable def l233 : Cert := (.leaf [2,4,13,10] [6,0,7,1,9,3,11,5] 0 0)
noncomputable def l235 : Cert := (.leaf [2,4,5,1,9] [6,13,12] 0 0)
noncomputable def l236 : Cert := (.leaf [2,4,13,12,10] [6,0,7,1,9,3,11,5] 0 0)
noncomputable def l239 : Cert := (.leaf [2,3,11,12,1,9] [6,0,8,13] 0 1)
noncomputable def l243 : Cert := (.leaf [2,3,4] [6,13,1,10,12] 1 0)
noncomputable def l244 : Cert := (.leaf [2,4,11] [6,13,1,10,12] 1 0)
noncomputable def l245 : Cert := (.leaf [2,3,4,5] [6,13,1,10,12] 1 0)
noncomputable def l246 : Cert := (.leaf [2,3,11,5] [6,13,1,10,12] 2 0)
noncomputable def l251 : Cert := (.leaf [2,4,1,9] [6,0,8,10,12] 0 1)
noncomputable def l259 : Cert := (.leaf [2,4,13,1,9] [6,0,8,10,12] 0 1)
noncomputable def l260 : Cert := (.leaf [2,4,13] [6,0,7,1,10,12] 0 1)
noncomputable def l261 : Cert := (.leaf [2,3,4,13] [6,0,7,1,10,12] 1 1)
noncomputable def l262 : Cert := (.leaf [2,4,13,7] [6,0,8,1,10,12] 0 1)
noncomputable def l263 : Cert := (.leaf [2,4,13,8] [6,0,7,1,10,12] 0 1)
noncomputable def l264 : Cert := (.leaf [2,4,13,9] [6,0,7,1,10,12] 0 1)
noncomputable def l285 : Cert := (.leaf [2,4,13,12,8] [6,0,7,1,9,3,11,5] 0 0)
noncomputable def l287 : Cert := (.leaf [2,4,13,12] [6,0,7,1,9,3,11,5] 2 0)
noncomputable def l318 : Cert := (.leaf [2,13] [6,0,7,1,9,3,4] 0 0)
noncomputable def l319 : Cert := (.leaf [2,13,7] [6,0,8,1,9,3,4] 0 0)
noncomputable def l320 : Cert := (.leaf [2,13,8] [6,0,7,1,9,3,4] 0 0)
noncomputable def l321 : Cert := (.leaf [2,13,9] [6,0,7,1,10,3,4] 0 0)
noncomputable def l322 : Cert := (.leaf [2,13,10] [6,0,7,1,9,3,4] 0 0)
noncomputable def l334 : Cert := (.leaf [2,4,5,12,1,9] [6,0,8,13] 0 1)
noncomputable def l335 : Cert := (.leaf [2,4,5,12] [6,0,8,13] 0 1)
noncomputable def l336 : Cert := (.leaf [2,3,4,5,12] [6,0,8,13] 1 1)
noncomputable def l337 : Cert := (.leaf [2,4,5,12] [6,0,8,13] 1 1)
noncomputable def l338 : Cert := (.leaf [2,4,5,12] [6,0,8,13] 2 1)
noncomputable def l339 : Cert := (.leaf [2,4,5,12,7] [6,0,8,13] 0 1)
noncomputable def l340 : Cert := (.leaf [2,4,5,12,9] [6,0,8,13] 0 1)
noncomputable def l341 : Cert := (.leaf [2,4,5,12,10] [6,0,8,13] 0 1)
noncomputable def l342 : Cert := (.leaf [2,3,11,5,12] [6,0,8,13] 2 1)
noncomputable def l347 : Cert := (.leaf [2,13,11,5] [6,0,7,1,9,3,4] 1 0)
noncomputable def l353 : Cert := (.leaf [2,3,4,13] [6,0,7,1,10,11,5] 1 0)
noncomputable def d12 : Cert := (.split 8 0 (.leaf [2,1,9] [6,0,8] 0 1) (.split 8 3 (.leaf [2,1,9] [6,0,8,3,4] 0 0) (.split 8 4 (.leaf [2,1,9] [6,0,8,4] 0 0) (.split 8 5 (.leaf [2,1,9] [6,0,8,5] 0 0) (.split 8 6 (.leaf [2,1,9] [6,0,8] 0 0) (.split 8 7 (.leaf [2,1,9] [6,0,7,8] 0 2) (.split 8 9 (.leaf [2,1,10] [6,0,8,9,3,4] 0 0) (.split 8 10 (.leaf [2,1,9] [6,0,8,10,3,4] 0 0) (.split 8 11 (.leaf [2,1,9] [6,0,8,11,4] 0 0) (.split 8 12 (.leaf [2,1,9] [6,0,8,12] 0 1) (.split 8 13 (.leaf [2,1,9] [6,0,8,13] 0 1) (.dead 8))))))))))))
noncomputable def d28 : Cert := (.split 12 1 (.leaf [2,3,11,5,12,1,9] [6,0,8,4] 0 0) (.split 12 2 (.leaf [2,4,5,12] [6,0,7,1,9,3,11] 0 1) (.split 12 3 l103 (.split 12 4 (.leaf [2,4,5,12] [6,0,7,1,9,3,11] 1 1) (.split 12 5 (.leaf [2,4,5,12] [6,0,7,1,9,3,11] 2 1) (.split 12 7 (.leaf [2,4,5,12,7] [6,0,8,1,9,3,11] 0 1) (.split 12 8 l93 (.split 12 9 (.leaf [2,4,5,12,9] [6,0,7,1,10,3,11] 0 1) (.split 12 10 (.leaf [2,4,5,12,10] [6,0,7,1,9,3,11] 0 1) (.split 12 11 l104 (.split 12 13 (.leaf [2,3,11,5,12,13,1,9] [6,0,8,4] 0 0) (.dead 12))))))))))))
noncomputable def d37 : Cert := (.split 8 0 l117 (.split 8 3 (.leaf [2,4,1,9] [6,0,8,3,11] 0 1) (.split 8 4 d28 (.split 8 5 l119 (.split 8 6 l120 (.split 8 7 l121 (.split 8 9 (.leaf [2,4,1,10] [6,0,8,9,3,11] 0 1) (.split 8 10 l123 (.split 8 11 (.leaf [2,4,1,9] [6,0,8,11] 0 1) (.split 8 12 l125 (.split 8 13 l126 (.dead 8))))))))))))
noncomputable def d57 : Cert := (.split 13 2 l160 (.split 13 3 l161 (.split 13 4 l43 (.split 13 5 l96 (.split 13 6 l44 (.split 13 7 l162 (.split 13 8 l163 (.split 13 9 l164 (.split 13 10 (.leaf [2,4,13,10] [6,0,7,1,9,3,11] 0 1) (.split 13 11 l166 (.split 13 12 (.leaf [2,3,11,0,7] [6,13,12] 0 0) (.dead 13))))))))))))
noncomputable def d58 : Cert := (.split 4 0 l20 (.split 4 1 d37 (.split 4 2 l21 (.split 4 3 l99 (.split 4 7 l22 (.split 4 8 l23 (.split 4 9 l24 (.split 4 10 l25 (.split 4 11 l100 (.split 4 12 l26 (.split 4 13 d57 (.dead 4))))))))))))
noncomputable def d77 : Cert := (.split 3 0 l167 (.split 3 1 l13 (.split 3 2 (.leaf [2,3] [6,0,7,1,10,11] 0 1) (.split 3 5 l169 (.split 3 6 l14 (.split 3 7 l15 (.split 3 8 l16 (.split 3 9 l17 (.split 3 10 l18 (.split 3 12 l170 (.split 3 13 l19 (.dead 3))))))))))))
noncomputable def d80 : Cert := (.split 10 0 d58 (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 l87 (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 d77 (.split 10 12 (.leaf [2,3,11,0,7] [6,13,1,10,12] 0 0) (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d101 : Cert := (.split 3 0 l167 (.split 3 1 l13 (.split 3 2 l196 (.split 3 5 l169 (.split 3 6 l14 (.split 3 7 l15 (.split 3 8 l16 (.split 3 9 l17 (.split 3 10 l18 (.split 3 12 l170 (.split 3 13 l19 (.dead 3))))))))))))
noncomputable def d104 : Cert := (.split 10 0 (.leaf [2,3,11] [6,0,7,1,10] 0 1) (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 (.leaf [2,3,11] [6,13,1,10,5] 0 0) (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 d101 (.split 10 12 (.leaf [2,3,11] [6,13,1,10,12] 0 0) (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d125 : Cert := (.split 5 0 l199 (.split 5 1 l131 (.split 5 2 l200 (.split 5 3 l101 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l102 (.split 5 13 l132 (.dead 5))))))))))))
noncomputable def d134 : Cert := (.split 8 0 l117 (.split 8 3 l219 (.split 8 4 d125 (.split 8 5 l119 (.split 8 6 l120 (.split 8 7 l121 (.split 8 9 l220 (.split 8 10 l123 (.split 8 11 l221 (.split 8 12 l125 (.split 8 13 l126 (.dead 8))))))))))))
noncomputable def d185 : Cert := (.split 12 1 l239 (.split 12 2 (.leaf [2,3,11,12] [6,0,7,1,10] 0 1) (.split 12 3 l103 (.split 12 4 (.leaf [2,4,5,12] [6,0,7,1,10] 1 1) (.split 12 5 (.leaf [2,4,5,12] [6,0,7,1,10] 2 1) (.split 12 7 (.leaf [2,3,11,12,7] [6,0,8,1,10] 0 1) (.split 12 8 l213 (.split 12 9 (.leaf [2,3,11,12,9] [6,0,7,1,10] 0 1) (.split 12 10 l236 (.split 12 11 l104 (.split 12 13 (.leaf [2,4,13,12] [6,0,7,1,10] 2 1) (.dead 12))))))))))))
noncomputable def d186 : Cert := (.split 8 0 l151 (.split 8 3 l230 (.split 8 4 l132 (.split 8 5 l153 (.split 8 6 l154 (.split 8 7 l155 (.split 8 9 l231 (.split 8 10 (.leaf [2,4,13,1,9] [6,0,8,10] 0 1) (.split 8 11 l232 (.split 8 12 l159 (.split 8 13 d185 (.dead 8))))))))))))
noncomputable def d187 : Cert := (.split 5 0 l199 (.split 5 1 l235 (.split 5 2 l200 (.split 5 3 l101 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l102 (.split 5 13 d186 (.dead 5))))))))))))
noncomputable def d188 : Cert := (.split 13 2 l160 (.split 13 3 l161 (.split 13 4 l43 (.split 13 5 l208 (.split 13 6 l44 (.split 13 7 l162 (.split 13 8 l163 (.split 13 9 l164 (.split 13 10 l233 (.split 13 11 l166 (.split 13 12 d187 (.dead 13))))))))))))
noncomputable def d198 : Cert := (.split 6 1 l144 (.split 6 2 d188 (.split 6 3 l145 (.split 6 4 l27 (.split 6 5 l206 (.split 6 7 l146 (.split 6 8 l147 (.split 6 9 l148 (.split 6 10 l149 (.split 6 11 (.leaf [2,4,13,0,7] [6,11,5] 0 0) (.split 6 12 l229 (.dead 6))))))))))))
noncomputable def d199 : Cert := (.split 4 0 l20 (.split 4 1 d134 (.split 4 2 l21 (.split 4 3 l99 (.split 4 7 l22 (.split 4 8 l23 (.split 4 9 l24 (.split 4 10 l25 (.split 4 11 l100 (.split 4 12 l26 (.split 4 13 d198 (.dead 4))))))))))))
noncomputable def d218 : Cert := (.split 3 0 l167 (.split 3 1 l13 (.split 3 2 l196 (.split 3 5 l169 (.split 3 6 l14 (.split 3 7 l15 (.split 3 8 l16 (.split 3 9 l17 (.split 3 10 l18 (.split 3 12 l170 (.split 3 13 l19 (.dead 3))))))))))))
noncomputable def d236 : Cert := (.split 5 0 l199 (.split 5 1 l131 (.split 5 2 l200 (.split 5 3 l245 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l246 (.split 5 13 l132 (.dead 5))))))))))))
noncomputable def d245 : Cert := (.split 8 0 l117 (.split 8 3 l219 (.split 8 4 d236 (.split 8 5 l119 (.split 8 6 l120 (.split 8 7 l121 (.split 8 9 l220 (.split 8 10 l251 (.split 8 11 l221 (.split 8 12 l125 (.split 8 13 l126 (.dead 8))))))))))))
noncomputable def d296 : Cert := (.split 12 1 l239 (.split 12 2 (.leaf [2,4,13,12] [6,0,7,1,9,3,5] 0 0) (.split 12 3 (.leaf [2,3,5,12] [6,0,8,13] 1 1) (.split 12 4 (.leaf [2,4,13,12] [6,0,7,1,9,3,5] 1 0) (.split 12 5 (.leaf [2,3,5,12] [6,0,8,13] 2 1) (.split 12 7 (.leaf [2,4,13,12,7] [6,0,8,1,9,3,5] 0 0) (.split 12 8 (.leaf [2,4,13,12,8] [6,0,7,1,9,3,5] 0 0) (.split 12 9 (.leaf [2,4,13,12,9] [6,0,7,1,10,3,5] 0 0) (.split 12 10 l236 (.split 12 11 (.leaf [2,4,13,12,11] [6,0,7,1,9,3,5] 1 0) (.split 12 13 (.leaf [2,4,13,12] [6,0,7,1,9,3,5] 2 0) (.dead 12))))))))))))
noncomputable def d297 : Cert := (.split 8 0 l151 (.split 8 3 l230 (.split 8 4 l132 (.split 8 5 l153 (.split 8 6 l154 (.split 8 7 l155 (.split 8 9 l231 (.split 8 10 l259 (.split 8 11 l232 (.split 8 12 l159 (.split 8 13 d296 (.dead 8))))))))))))
noncomputable def d298 : Cert := (.split 5 0 l199 (.split 5 1 l235 (.split 5 2 l200 (.split 5 3 l245 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l246 (.split 5 13 d297 (.dead 5))))))))))))
noncomputable def d299 : Cert := (.split 13 2 l260 (.split 13 3 l261 (.split 13 4 l43 (.split 13 5 l208 (.split 13 6 l44 (.split 13 7 l262 (.split 13 8 l263 (.split 13 9 l264 (.split 13 10 l233 (.split 13 11 (.leaf [2,3,5,12,0,7] [6,13,11,4] 0 0) (.split 13 12 d298 (.dead 13))))))))))))
noncomputable def d309 : Cert := (.split 6 1 l144 (.split 6 2 d299 (.split 6 3 l145 (.split 6 4 l27 (.split 6 5 l206 (.split 6 7 l146 (.split 6 8 l147 (.split 6 9 l148 (.split 6 10 l149 (.split 6 11 (.leaf [2,3,5,12,0,7] [6,11,4] 0 0) (.split 6 12 l229 (.dead 6))))))))))))
noncomputable def d310 : Cert := (.split 4 0 l20 (.split 4 1 d245 (.split 4 2 l21 (.split 4 3 l243 (.split 4 7 l22 (.split 4 8 l23 (.split 4 9 l24 (.split 4 10 l25 (.split 4 11 l244 (.split 4 12 l26 (.split 4 13 d309 (.dead 4))))))))))))
noncomputable def d330 : Cert := (.split 5 0 l199 (.split 5 1 l131 (.split 5 2 l200 (.split 5 3 l245 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l246 (.split 5 13 l132 (.dead 5))))))))))))
noncomputable def d339 : Cert := (.split 8 0 l117 (.split 8 3 l219 (.split 8 4 d330 (.split 8 5 l119 (.split 8 6 l120 (.split 8 7 l121 (.split 8 9 l220 (.split 8 10 l251 (.split 8 11 l221 (.split 8 12 l125 (.split 8 13 l126 (.dead 8))))))))))))
noncomputable def d390 : Cert := (.split 12 1 l239 (.split 12 2 (.leaf [2,4,13,12] [6,0,7,1,9,3,11,5] 0 0) (.split 12 3 (.leaf [2,3,12] [6,0,8,13] 1 1) (.split 12 4 (.leaf [2,4,13,12] [6,0,7,1,9,3,11,5] 1 0) (.split 12 5 (.leaf [2,3,12,5] [6,0,8,13] 2 1) (.split 12 7 (.leaf [2,4,13,12,7] [6,0,8,1,9,3,11,5] 0 0) (.split 12 8 l285 (.split 12 9 (.leaf [2,4,13,12,9] [6,0,7,1,10,3,11,5] 0 0) (.split 12 10 l236 (.split 12 11 (.leaf [2,3,11,12] [6,0,8,13] 2 1) (.split 12 13 l287 (.dead 12))))))))))))
noncomputable def d391 : Cert := (.split 8 0 l151 (.split 8 3 l230 (.split 8 4 l132 (.split 8 5 l153 (.split 8 6 l154 (.split 8 7 l155 (.split 8 9 l231 (.split 8 10 l259 (.split 8 11 l232 (.split 8 12 l159 (.split 8 13 d390 (.dead 8))))))))))))
noncomputable def d392 : Cert := (.split 5 0 l199 (.split 5 1 l235 (.split 5 2 l200 (.split 5 3 l245 (.split 5 4 l201 (.split 5 7 l202 (.split 5 8 l203 (.split 5 9 l204 (.split 5 10 l205 (.split 5 11 l246 (.split 5 13 d391 (.dead 5))))))))))))
noncomputable def d393 : Cert := (.split 13 2 l260 (.split 13 3 l261 (.split 13 4 l43 (.split 13 5 l208 (.split 13 6 l44 (.split 13 7 l262 (.split 13 8 l263 (.split 13 9 l264 (.split 13 10 l233 (.split 13 11 (.leaf [2,3,12,0,7] [6,13,11,4] 0 0) (.split 13 12 d392 (.dead 13))))))))))))
noncomputable def d403 : Cert := (.split 6 1 l144 (.split 6 2 d393 (.split 6 3 l145 (.split 6 4 l27 (.split 6 5 l206 (.split 6 7 l146 (.split 6 8 l147 (.split 6 9 l148 (.split 6 10 l149 (.split 6 11 (.leaf [2,3,12,0,7] [6,11,4] 0 0) (.split 6 12 l229 (.dead 6))))))))))))
noncomputable def d404 : Cert := (.split 4 0 l20 (.split 4 1 d339 (.split 4 2 l21 (.split 4 3 l243 (.split 4 7 l22 (.split 4 8 l23 (.split 4 9 l24 (.split 4 10 l25 (.split 4 11 l244 (.split 4 12 l26 (.split 4 13 d403 (.dead 4))))))))))))
noncomputable def d406 : Cert := (.split 3 0 (.leaf [2,3,0,7] [6,13,1,10,12] 0 0) (.split 3 1 l13 (.split 3 2 (.leaf [2,3] [6,13,1,10,12] 0 0) (.split 3 5 d310 (.split 3 6 l14 (.split 3 7 l15 (.split 3 8 l16 (.split 3 9 l17 (.split 3 10 l18 (.split 3 12 d404 (.split 3 13 l19 (.dead 3))))))))))))
noncomputable def d408 : Cert := (.split 10 0 d199 (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 l207 (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 d218 (.split 10 12 d406 (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d410 : Cert := (.split 11 0 d80 (.split 11 1 l35 (.split 11 2 d104 (.split 11 3 l36 (.split 11 6 l37 (.split 11 7 l38 (.split 11 8 l39 (.split 11 9 l40 (.split 11 10 l41 (.split 11 12 d408 (.split 11 13 l42 (.dead 11))))))))))))
noncomputable def d460 : Cert := (.split 10 0 l161 (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 l87 (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 (.leaf [2,3,4,13] [6,0,7,1,10,11] 1 1) (.split 10 12 l261 (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d470 : Cert := (.split 13 2 l318 (.split 13 3 d460 (.split 13 4 l43 (.split 13 5 l96 (.split 13 6 l44 (.split 13 7 l319 (.split 13 8 l320 (.split 13 9 l321 (.split 13 10 l322 (.split 13 11 (.leaf [2,13,11,5,12] [6,0,7,1,9,3,4] 1 0) (.split 13 12 l287 (.dead 13))))))))))))
noncomputable def d471 : Cert := (.split 12 1 l334 (.split 12 2 l335 (.split 12 3 l336 (.split 12 4 l337 (.split 12 5 l338 (.split 12 7 l339 (.split 12 8 l93 (.split 12 9 l340 (.split 12 10 l341 (.split 12 11 l342 (.split 12 13 d470 (.dead 12))))))))))))
noncomputable def d508 : Cert := (.split 10 0 l213 (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 l207 (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 l353 (.split 10 12 l261 (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d518 : Cert := (.split 13 2 l318 (.split 13 3 d508 (.split 13 4 l43 (.split 13 5 l208 (.split 13 6 l44 (.split 13 7 l319 (.split 13 8 l320 (.split 13 9 l321 (.split 13 10 l322 (.split 13 11 l347 (.split 13 12 l285 (.dead 13))))))))))))
noncomputable def d534 : Cert := (.split 10 0 l161 (.split 10 1 l28 (.split 10 4 l29 (.split 10 5 l207 (.split 10 6 l30 (.split 10 7 l31 (.split 10 8 l32 (.split 10 9 l33 (.split 10 11 l353 (.split 10 12 l261 (.split 10 13 l34 (.dead 10))))))))))))
noncomputable def d544 : Cert := (.split 13 2 l318 (.split 13 3 d534 (.split 13 4 l43 (.split 13 5 l208 (.split 13 6 l44 (.split 13 7 l319 (.split 13 8 l320 (.split 13 9 l321 (.split 13 10 l322 (.split 13 11 l347 (.split 13 12 l287 (.dead 13))))))))))))
noncomputable def d545 : Cert := (.split 12 1 l334 (.split 12 2 l335 (.split 12 3 l336 (.split 12 4 l337 (.split 12 5 l338 (.split 12 7 l339 (.split 12 8 d518 (.split 12 9 l340 (.split 12 10 l341 (.split 12 11 l342 (.split 12 13 d544 (.dead 12))))))))))))
noncomputable def d546 : Cert := (.split 5 0 l199 (.split 5 1 (.leaf [2,4,5,1,9] [6,0,8,13] 0 1) (.split 5 2 (.leaf [2,4,5] [6,0,8,13] 0 1) (.split 5 3 (.leaf [2,3,4,5] [6,0,8,13] 1 1) (.split 5 4 (.leaf [2,4,5] [6,0,8,13] 1 1) (.split 5 7 (.leaf [2,4,5,7] [6,0,8,13] 0 1) (.split 5 8 l203 (.split 5 9 (.leaf [2,4,5,9] [6,0,8,13] 0 1) (.split 5 10 (.leaf [2,4,5,10] [6,0,8,13] 0 1) (.split 5 11 (.leaf [2,3,11,5] [6,0,8,13] 2 1) (.split 5 13 d545 (.dead 5))))))))))))
noncomputable def d548 : Cert := (.split 11 0 d471 (.split 11 1 l35 (.split 11 2 (.leaf [2,3,11] [6,0,8,13] 0 1) (.split 11 3 l36 (.split 11 6 l37 (.split 11 7 l38 (.split 11 8 l39 (.split 11 9 l40 (.split 11 10 l41 (.split 11 12 d546 (.split 11 13 l42 (.dead 11))))))))))))
noncomputable def d549 : Cert := (.split 4 0 l20 (.split 4 1 l126 (.split 4 2 l21 (.split 4 3 (.leaf [2,3,4] [6,0,8,13] 1 1) (.split 4 7 l22 (.split 4 8 l23 (.split 4 9 l24 (.split 4 10 l25 (.split 4 11 (.leaf [2,4,11] [6,0,8,13] 1 1) (.split 4 12 l26 (.split 4 13 d548 (.dead 4))))))))))))
noncomputable def d550 : Cert := (.split 8 0 (.leaf [2,13,1,9] [6,0,8] 0 1) (.split 8 3 (.leaf [2,13,1,9] [6,0,8,3,4] 0 0) (.split 8 4 (.leaf [2,13,1,9] [6,0,8,4] 0 0) (.split 8 5 (.leaf [2,13,1,9] [6,0,8,5] 0 0) (.split 8 6 (.leaf [2,13,1,9] [6,0,8] 0 0) (.split 8 7 (.leaf [2,13,1,9] [6,0,7,8] 0 2) (.split 8 9 (.leaf [2,13,1,10] [6,0,8,9,3,4] 0 0) (.split 8 10 (.leaf [2,13,1,9] [6,0,8,10,3,4] 0 0) (.split 8 11 (.leaf [2,13,1,9] [6,0,8,11,4] 0 0) (.split 8 12 (.leaf [2,13,1,9] [6,0,8,12] 0 1) (.split 8 13 d549 (.dead 8))))))))))))
noncomputable def d560 : Cert := (.split 6 1 (.leaf [2,13,0,7] [6,1,9,3,4] 0 0) (.split 6 2 d550 (.split 6 3 (.leaf [2,13,0,7] [6,3,4] 0 0) (.split 6 4 l27 (.split 6 5 (.leaf [2,13,0,7] [6,5] 0 0) (.split 6 7 (.leaf [2,13,0,8] [6,7,1,9,3,4] 0 0) (.split 6 8 (.leaf [2,13,0,7] [6,8,1,9,3,4] 0 0) (.split 6 9 (.leaf [2,13,0,7] [6,9,3,4] 0 0) (.split 6 10 (.leaf [2,13,0,7] [6,10,3,4] 0 0) (.split 6 11 (.leaf [2,13,0,7] [6,11,4] 0 0) (.split 6 12 (.leaf [2,13,0,7] [6,12] 0 0) (.dead 6))))))))))))
noncomputable def d561 : Cert := (.split 2 0 (.leaf [2,0,7] [6,13,1,9,3,4] 0 0) (.split 2 1 d12 (.split 2 5 (.leaf [2,5,12,0,7] [6,13,1,9,3,4] 0 0) (.split 2 6 d410 (.split 2 7 (.leaf [2,7] [6,13,1,9,3,4] 0 0) (.split 2 8 (.leaf [2,8] [6,13,1,9,3,4] 0 0) (.split 2 9 (.leaf [2,9] [6,13,1,10,3,4] 0 0) (.split 2 10 (.leaf [2,10] [6,13,1,9,3,4] 0 0) (.split 2 11 (.leaf [2,11,5,12,0,7] [6,13,1,9,3,4] 0 0) (.split 2 12 (.leaf [2,12,0,7] [6,13,1,9,3,4] 0 0) (.split 2 13 d560 (.dead 2))))))))))))
noncomputable def cert : Cert := d561

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 2 6 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29161_aux

theorem PEqualNP.Outside.L_lib_29161 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29161_aux.sound 14 PEqualNP.Outside.L_lib_29161_aux.NN 2 6 PEqualNP.Outside.L_lib_29161_aux.arcs PEqualNP.Outside.L_lib_29161_aux.cert (by decide) PEqualNP.Outside.L_lib_29161_aux.ok
