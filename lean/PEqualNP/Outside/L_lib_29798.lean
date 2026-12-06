import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29798_aux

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

def NN : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [5, 6], [0, 6], [0, 1]]

def arcs : List ℕ := [7,8,41,42,67,68,100,101,133,139,166,172,192,205,225,226,232,257,258,290,291,298,322,323,357,358,384,390,416,417]

noncomputable def l4 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3] 0 1)
noncomputable def l5 : Cert := (.leaf [11,5,12,0,7,2,4] [13,1,9,3,6] 1 0)
noncomputable def l6 : Cert := (.leaf [11,6,0,8,2,4] [13,1,9,3,7] 0 1)
noncomputable def l7 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,8] 0 1)
noncomputable def l8 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3] 0 2)
noncomputable def l9 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10,3] 0 2)
noncomputable def l10 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3] 0 0)
noncomputable def l11 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5] 0 1)
noncomputable def l12 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5] 0 3)
noncomputable def l13 : Cert := (.leaf [11,6,0,8,2,4] [13,1,9,3,5,7] 0 1)
noncomputable def l14 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,8] 0 1)
noncomputable def l15 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5] 0 2)
noncomputable def l16 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10,3,5] 0 2)
noncomputable def l17 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5] 0 0)
noncomputable def l18 : Cert := (.leaf [11,6,2,4] [13,0,7,1,9,3,5,12] 0 1)
noncomputable def l19 : Cert := (.leaf [11,6,4] [13,0,7,2,3,5,12] 0 1)
noncomputable def l20 : Cert := (.leaf [11,6,7,2,4] [13,0,8,1,9,3,5,12] 0 1)
noncomputable def l21 : Cert := (.leaf [11,6,8,2,4] [13,0,7,1,9,3,5,12] 0 1)
noncomputable def l22 : Cert := (.leaf [11,6,9,2,4] [13,0,7,1,10,3,5,12] 0 1)
noncomputable def l23 : Cert := (.leaf [11,6,10,2,4] [13,0,7,1,9,3,5,12] 0 1)
noncomputable def l24 : Cert := (.leaf [11,6] [13,0,7,2,3,5,12] 0 1)
noncomputable def l25 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10] 0 1)
noncomputable def l26 : Cert := (.leaf [11,5,12,0,7,2,3] [13,1,10,6] 1 0)
noncomputable def l27 : Cert := (.leaf [11,6,0,8,2,4] [13,1,10,7] 0 1)
noncomputable def l28 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10,8] 0 1)
noncomputable def l29 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,10] 0 2)
noncomputable def l30 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10] 0 0)
noncomputable def l39 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12] 0 1)
noncomputable def l40 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12] 0 3)
noncomputable def l41 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12] 0 4)
noncomputable def l42 : Cert := (.leaf [11,6,0,8,2,4] [13,1,9,3,5,12,7] 0 1)
noncomputable def l43 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12,8] 0 1)
noncomputable def l44 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12] 0 2)
noncomputable def l45 : Cert := (.leaf [11,6,0,7,2,4] [13,1,10,3,5,12] 0 2)
noncomputable def l46 : Cert := (.leaf [11,6,0,7,2,4] [13,1,9,3,5,12] 0 0)
noncomputable def l67 : Cert := (.leaf [11,1,9,2,4] [13,0,8] 0 1)
noncomputable def l68 : Cert := (.leaf [11,1,9,2,4] [13,0,8,3,5,6] 0 1)
noncomputable def l69 : Cert := (.leaf [11,1,9,2,4] [13,0,8,5,6] 0 1)
noncomputable def l70 : Cert := (.leaf [11,1,9,2,4] [13,0,8,6] 0 1)
noncomputable def l71 : Cert := (.leaf [11,1,9,2,4] [13,0,7,8] 0 2)
noncomputable def l72 : Cert := (.leaf [11,1,10,2,4] [13,0,8,9,3,5,6] 0 1)
noncomputable def l73 : Cert := (.leaf [11,1,9,2,4] [13,0,8,10,3,5,6] 0 1)
noncomputable def l74 : Cert := (.leaf [11,1,9,2,4] [13,0,8,12] 0 1)
noncomputable def l75 : Cert := (.leaf [11,1,9,2,4] [13,0,8] 0 0)
noncomputable def l87 : Cert := (.leaf [11,5,6,3] [13,1,9,2] 1 1)
noncomputable def l97 : Cert := (.leaf [11,6,0,7,2] [13,1,9,3,4] 0 3)
noncomputable def l98 : Cert := (.leaf [11,5,12,0,7,2] [13,1,9,3,4,6] 0 0)
noncomputable def l106 : Cert := (.leaf [11,6,0,7,2] [13,1,9,3,4,5,12] 0 4)
noncomputable def l111 : Cert := (.leaf [11,6,0,8] [13,1,9,2,3,5,12] 0 3)
noncomputable def l114 : Cert := (.leaf [11,5,12] [13,0,7,2,3] 0 1)
noncomputable def l136 : Cert := (.leaf [11,3] [13,0,7,2,4,5,6] 0 1)
noncomputable def l158 : Cert := (.leaf [11,6,0,8,4] [13,1,9,2,3,5,12] 0 3)
noncomputable def l159 : Cert := (.leaf [11,6,0,8,10] [13,1,9,2,3,5,12] 0 3)
noncomputable def l168 : Cert := (.leaf [11,5,6] [13,0,7,2,3] 1 3)
noncomputable def l169 : Cert := (.leaf [11,6,12] [13,0,7,2,3] 1 3)
noncomputable def l177 : Cert := (.leaf [11,5] [13,0,7,2,3,12] 0 1)
noncomputable def l189 : Cert := (.leaf [11,6,0,8] [13,1,9,2,3,5,12] 2 3)
noncomputable def l190 : Cert := (.leaf [11,6,0,8] [13,1,9,2,3,5,12] 1 3)
noncomputable def l191 : Cert := (.leaf [11,5,12,2,3] [13,0,7,8] 1 2)
noncomputable def l192 : Cert := (.leaf [11,5,12,2,3] [13,0,8] 1 0)
noncomputable def l193 : Cert := (.leaf [11,5,12,2,3] [13,0,7,1,10] 1 1)
noncomputable def l197 : Cert := (.leaf [11,5,6,0,8] [13,1,9,2,3] 1 3)
noncomputable def l198 : Cert := (.leaf [11,5,12,0,8] [13,1,9,2,3] 2 3)
noncomputable def l230 : Cert := (.leaf [11,5,6,3] [13,0,7,2] 1 1)
noncomputable def l232 : Cert := (.leaf [11,5,6,3] [13,0,7,2] 1 2)
noncomputable def l233 : Cert := (.leaf [11,5,6,3] [13,0,8,2] 1 2)
noncomputable def l234 : Cert := (.leaf [11,5,6,3] [13,1,9,2] 1 2)
noncomputable def l235 : Cert := (.leaf [11,5,6,3] [13,1,10,2] 1 2)
noncomputable def l236 : Cert := (.leaf [11,5,6,3] [13,0,7,2,12] 1 1)
noncomputable def l237 : Cert := (.leaf [11,5,6,3] [13,0,7,2] 1 0)
noncomputable def l238 : Cert := (.leaf [11,5,6,3] [13,0,7,2,4] 1 1)
noncomputable def l239 : Cert := (.leaf [11,5,6,3] [13,1,9,2,4] 1 1)
noncomputable def l240 : Cert := (.leaf [11,5,6,3] [13,0,7,2,4] 1 3)
noncomputable def l241 : Cert := (.leaf [11,5,6,3] [13,0,7,2,4] 1 2)
noncomputable def l242 : Cert := (.leaf [11,5,6,3] [13,0,8,2,4] 1 2)
noncomputable def l243 : Cert := (.leaf [11,5,6,3] [13,1,9,2,4] 1 2)
noncomputable def l244 : Cert := (.leaf [11,5,6,3] [13,1,10,2,4] 1 2)
noncomputable def l245 : Cert := (.leaf [11,5,6,3] [13,0,7,2,4,12] 1 1)
noncomputable def l246 : Cert := (.leaf [11,5,6,3] [13,0,7,2,4] 1 0)
noncomputable def l301 : Cert := (.leaf [11,5,6] [13,0,7,2,4] 1 1)
noncomputable def l303 : Cert := (.leaf [11,5,6] [13,0,7,2,4] 1 3)
noncomputable def l309 : Cert := (.leaf [11,5,6] [13,0,7,2,4,12] 1 1)
noncomputable def l325 : Cert := (.leaf [11,6,12] [13,0,7,2,4] 1 1)
noncomputable def l327 : Cert := (.leaf [11,6,12] [13,0,7,2,4] 1 3)
noncomputable def l334 : Cert := (.leaf [11,6,12] [13,0,7,2,3,5] 1 1)
noncomputable def l335 : Cert := (.leaf [11,6,12] [13,0,7,2,3,5] 1 3)
noncomputable def l336 : Cert := (.leaf [11,6,12] [13,0,7,2,4,5] 1 4)
noncomputable def l341 : Cert := (.leaf [11,5] [13,0,7,2,4,12] 0 1)
noncomputable def l345 : Cert := (.leaf [11,5,0,7,2,4] [13,1,9,3,12,6] 1 0)
noncomputable def l346 : Cert := (.leaf [11,5,2,4] [13,1,9,3,12,6] 1 0)
noncomputable def l347 : Cert := (.leaf [11,5,4] [13,0,7,2,3,12] 1 1)
noncomputable def l377 : Cert := (.leaf [11,6,1,9,3,4] [13,0,7,2,5,12] 0 1)
noncomputable def l378 : Cert := (.leaf [11,6,3,4] [13,0,7,2,5,12] 0 1)
noncomputable def d13 : Cert := (.split 8 0 l67 (.split 8 3 l68 (.split 8 4 (.leaf [11,1,9,2] [13,0,8,4,5,6] 1 1) (.split 8 5 l69 (.split 8 6 l70 (.split 8 7 l71 (.split 8 9 l72 (.split 8 10 l73 (.split 8 11 (.leaf [11,6,0,8] [13,1,9,2] 0 1) (.split 8 12 l74 (.split 8 13 l75 (.dead 8))))))))))))
noncomputable def d48 : Cert := (.split 3 0 l114 (.split 3 1 l4 (.split 3 2 (.leaf [11,6,0,8] [13,1,9,2,3] 0 3) (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 (.leaf [11,1,9,3] [13,0,7,2,4,5,6] 0 1) (.split 3 12 (.leaf [11,1,9,3,12] [13,0,7,2,4,5,6] 0 1) (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d50 : Cert := (.split 12 1 l39 (.split 12 2 l111 (.split 12 3 l40 (.split 12 4 l106 (.split 12 5 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l45 (.split 12 11 d48 (.split 12 13 l46 (.dead 12))))))))))))
noncomputable def d53 : Cert := (.split 8 0 l67 (.split 8 3 l68 (.split 8 4 (.leaf [11,1,9,2] [13,0,8,4,5,6] 0 1) (.split 8 5 l69 (.split 8 6 l70 (.split 8 7 l71 (.split 8 9 l72 (.split 8 10 l73 (.split 8 11 d50 (.split 8 12 l74 (.split 8 13 l75 (.dead 8))))))))))))
noncomputable def d56 : Cert := (.split 2 0 (.leaf [11,1,9,3,4] [13,0,7,2] 0 1) (.split 2 1 d13 (.split 2 5 (.leaf [11,1,9,3,4] [13,0,7,2,5,6] 0 1) (.split 2 6 (.leaf [11,1,9,3,4] [13,0,7,2,6] 0 1) (.split 2 7 (.leaf [11,1,9,3,4] [13,0,7,2] 0 2) (.split 2 8 (.leaf [11,1,9,3,4] [13,0,8,2] 0 2) (.split 2 9 (.leaf [11,1,10,3,4] [13,0,7,2,9] 0 3) (.split 2 10 (.leaf [11,1,9,3,4] [13,0,7,2,10] 0 3) (.split 2 11 d53 (.split 2 12 (.leaf [11,1,9,3,4] [13,0,7,2,12] 0 1) (.split 2 13 (.leaf [11,1,9,3,4] [13,0,7,2] 0 0) (.dead 2))))))))))))
noncomputable def d79 : Cert := (.split 3 0 (.leaf [11,3,0,7,2] [13,1,10,4,5,6] 1 0) (.split 3 1 l4 (.split 3 2 (.leaf [11,3,2] [13,1,10,4,5,6] 1 0) (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 l136 (.split 3 12 (.leaf [11,3,12,0,7,2] [13,1,10,4,5,6] 1 0) (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d101 : Cert := (.split 4 0 (.leaf [11,5,12,2] [13,0,7,1,9,3,4] 0 1) (.split 4 1 (.leaf [11,6,0,7,2] [13,1,9,3,4] 0 1) (.split 4 2 (.leaf [11,3,5,6] [13,0,7,2,4] 1 3) (.split 4 3 l97 (.split 4 6 l98 (.split 4 7 (.leaf [11,6,0,8,2] [13,1,9,3,4,7] 0 1) (.split 4 8 (.leaf [11,6,0,7,2] [13,1,9,3,4,8] 0 1) (.split 4 9 (.leaf [11,6,0,7,2] [13,1,9,3,4] 0 2) (.split 4 10 (.leaf [11,6,0,7,2] [13,1,10,3,4] 0 2) (.split 4 12 (.leaf [11,3,5,6] [13,0,7,2,4,12] 1 1) (.split 4 13 (.leaf [11,6,0,7,2] [13,1,9,3,4] 0 0) (.dead 4))))))))))))
noncomputable def d110 : Cert := (.split 6 1 (.leaf [11,6,1,10] [13,0,7,2,3,5,12] 0 1) (.split 6 2 l18 (.split 6 3 d101 (.split 6 4 l19 (.split 6 5 l168 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 l169 (.dead 6))))))))))))
noncomputable def d128 : Cert := (.split 5 0 (.leaf [11,5,0,7,2] [13,1,9,3,12,6] 0 0) (.split 5 1 l11 (.split 5 2 (.leaf [11,5,2] [13,1,9,3,12,6] 0 0) (.split 5 3 l12 (.split 5 4 (.leaf [11,6,0,7,2] [13,1,9,3,4,5] 0 4) (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l177 (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d130 : Cert := (.split 3 0 (.leaf [11,5,12,2] [13,0,7,1,9,3] 0 1) (.split 3 1 l4 (.split 3 2 d110 (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 l136 (.split 3 12 d128 (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d149 : Cert := (.split 3 0 l114 (.split 3 1 l4 (.split 3 2 (.leaf [11,5,12] [13,0,7,2,3] 0 3) (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 l136 (.split 3 12 (.leaf [11,3,12] [13,0,7,2,4,5,6] 0 1) (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d151 : Cert := (.split 12 1 l39 (.split 12 2 d130 (.split 12 3 l40 (.split 12 4 l106 (.split 12 5 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l45 (.split 12 11 d149 (.split 12 13 l46 (.dead 12))))))))))))
noncomputable def d154 : Cert := (.split 10 0 (.leaf [11,3,4] [13,0,7,1,10] 0 1) (.split 10 1 l25 (.split 10 4 d79 (.split 10 5 (.leaf [11,3,4] [13,1,10,5,6] 0 0) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d151 (.split 10 12 (.leaf [11,3,4] [13,1,10,12,6] 0 0) (.split 10 13 l30 (.dead 10))))))))))))
noncomputable def d157 : Cert := (.split 2 0 (.leaf [11,3,4] [13,0,7,2] 0 1) (.split 2 1 (.leaf [11,3,4] [13,1,9,2] 0 1) (.split 2 5 (.leaf [11,3,4] [13,0,7,2,5,6] 0 1) (.split 2 6 (.leaf [11,3,4] [13,0,7,2,6] 0 1) (.split 2 7 (.leaf [11,3,4] [13,0,7,2] 0 2) (.split 2 8 (.leaf [11,3,4] [13,0,8,2] 0 2) (.split 2 9 (.leaf [11,3,4] [13,1,9,2] 0 2) (.split 2 10 (.leaf [11,3,4] [13,1,10,2] 0 2) (.split 2 11 d154 (.split 2 12 (.leaf [11,3,4] [13,0,7,2,12] 0 1) (.split 2 13 (.leaf [11,3,4] [13,0,7,2] 0 0) (.dead 2))))))))))))
noncomputable def d178 : Cert := (.split 8 0 l189 (.split 8 3 (.leaf [11,6,1,9,2,4] [13,0,8,3,5] 0 1) (.split 8 4 l158 (.split 8 5 l197 (.split 8 6 l190 (.split 8 7 l191 (.split 8 9 (.leaf [11,6,1,10,2,4] [13,0,8,9,3,5] 0 1) (.split 8 10 (.leaf [11,6,1,9,2,4] [13,0,8,10,3,5] 0 1) (.split 8 11 l111 (.split 8 12 l198 (.split 8 13 l192 (.dead 8))))))))))))
noncomputable def d202 : Cert := (.split 8 0 l189 (.split 8 3 (.leaf [11,5,0,8,3] [13,1,9,2,6] 1 0) (.split 8 4 l158 (.split 8 5 l197 (.split 8 6 l190 (.split 8 7 l191 (.split 8 9 (.leaf [11,5,0,8,9,3] [13,1,10,2,6] 1 0) (.split 8 10 l159 (.split 8 11 l111 (.split 8 12 l198 (.split 8 13 l192 (.dead 8))))))))))))
noncomputable def d218 : Cert := (.split 4 0 l238 (.split 4 1 l239 (.split 4 2 l240 (.split 4 3 l97 (.split 4 6 l98 (.split 4 7 l241 (.split 4 8 l242 (.split 4 9 l243 (.split 4 10 l244 (.split 4 12 l245 (.split 4 13 l246 (.dead 4))))))))))))
noncomputable def d221 : Cert := (.split 2 0 l230 (.split 2 1 l87 (.split 2 5 (.leaf [11,6,3,4] [13,0,7,2,5] 0 1) (.split 2 6 d202 (.split 2 7 l232 (.split 2 8 l233 (.split 2 9 l234 (.split 2 10 l235 (.split 2 11 d218 (.split 2 12 l236 (.split 2 13 l237 (.dead 2))))))))))))
noncomputable def d224 : Cert := (.split 10 0 l193 (.split 10 1 l25 (.split 10 4 (.leaf [11,6,3,2] [13,0,7,1,10,4,5] 2 1) (.split 10 5 (.leaf [11,6,3,2] [13,0,7,1,10,5] 2 1) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d221 (.split 10 12 (.leaf [11,5,0,7,2,3] [13,1,10,12,6] 4 0) (.split 10 13 l30 (.dead 10))))))))))))
noncomputable def d233 : Cert := (.split 6 1 d178 (.split 6 2 l18 (.split 6 3 d224 (.split 6 4 l19 (.split 6 5 l168 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 l169 (.dead 6))))))))))))
noncomputable def d246 : Cert := (.split 8 0 l189 (.split 8 3 (.leaf [11,6,1,9,2,4] [13,0,8,3,5,12] 0 1) (.split 8 4 l158 (.split 8 5 l197 (.split 8 6 l190 (.split 8 7 l191 (.split 8 9 (.leaf [11,6,1,10,2,4] [13,0,8,9,3,5,12] 0 1) (.split 8 10 (.leaf [11,6,1,9,2,4] [13,0,8,10,3,5,12] 0 1) (.split 8 11 l111 (.split 8 12 l198 (.split 8 13 l192 (.dead 8))))))))))))
noncomputable def d270 : Cert := (.split 8 0 l189 (.split 8 3 (.leaf [11,5,12,0,8,3] [13,1,9,2,6] 1 0) (.split 8 4 l158 (.split 8 5 l197 (.split 8 6 l190 (.split 8 7 l191 (.split 8 9 (.leaf [11,5,12,0,8,9,3] [13,1,10,2,6] 1 0) (.split 8 10 l159 (.split 8 11 l111 (.split 8 12 l198 (.split 8 13 l192 (.dead 8))))))))))))
noncomputable def d286 : Cert := (.split 4 0 l238 (.split 4 1 l239 (.split 4 2 l240 (.split 4 3 l97 (.split 4 6 l98 (.split 4 7 l241 (.split 4 8 l242 (.split 4 9 l243 (.split 4 10 l244 (.split 4 12 l245 (.split 4 13 l246 (.dead 4))))))))))))
noncomputable def d289 : Cert := (.split 2 0 l230 (.split 2 1 l87 (.split 2 5 (.leaf [11,6,3,4] [13,0,7,2,5] 0 3) (.split 2 6 d270 (.split 2 7 l232 (.split 2 8 l233 (.split 2 9 l234 (.split 2 10 l235 (.split 2 11 d286 (.split 2 12 l236 (.split 2 13 l237 (.dead 2))))))))))))
noncomputable def d292 : Cert := (.split 10 0 l193 (.split 10 1 l25 (.split 10 4 (.leaf [11,6,3,2] [13,0,7,1,10,4,5,12] 2 1) (.split 10 5 (.leaf [11,6,3,2] [13,0,7,1,10,5,12] 2 1) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d289 (.split 10 12 (.leaf [11,5,2,3] [13,1,10,12,6] 2 0) (.split 10 13 l30 (.dead 10))))))))))))
noncomputable def d301 : Cert := (.split 6 1 d246 (.split 6 2 l18 (.split 6 3 d292 (.split 6 4 l19 (.split 6 5 l168 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 l169 (.dead 6))))))))))))
noncomputable def d310 : Cert := (.split 5 0 d233 (.split 5 1 l11 (.split 5 2 d301 (.split 5 3 l12 (.split 5 4 (.leaf [11,5,4] [13,0,7,2,3] 1 3) (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [11,5] [13,0,7,2,3] 0 3) (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d335 : Cert := (.split 8 0 l189 (.split 8 3 (.leaf [11,6,0,8,3] [13,1,9,2,4,5,12] 0 3) (.split 8 4 l158 (.split 8 5 (.leaf [11,5,12,0,8] [13,1,9,2,4,6] 1 0) (.split 8 6 l190 (.split 8 7 l191 (.split 8 9 (.leaf [11,6,0,8,9,3] [13,1,10,2,4,5,12] 0 3) (.split 8 10 (.leaf [11,6,0,8,10,3] [13,1,9,2,4,5,12] 0 3) (.split 8 11 l111 (.split 8 12 (.leaf [11,5,6] [13,0,8,12] 1 1) (.split 8 13 l192 (.dead 8))))))))))))
noncomputable def d342 : Cert := (.split 4 0 l301 (.split 4 1 (.leaf [11,5,6] [13,1,9,2,4] 1 1) (.split 4 2 l303 (.split 4 3 (.leaf [11,5,6] [13,1,9,3,4] 1 3) (.split 4 6 d335 (.split 4 7 (.leaf [11,5,6] [13,0,7,2,4] 1 2) (.split 4 8 (.leaf [11,5,6] [13,0,8,2,4] 1 2) (.split 4 9 (.leaf [11,5,6] [13,1,9,2,4] 1 2) (.split 4 10 (.leaf [11,5,6] [13,1,10,2,4] 1 2) (.split 4 12 l309 (.split 4 13 (.leaf [11,5,6] [13,0,7,2,4] 1 0) (.dead 4))))))))))))
noncomputable def d368 : Cert := (.split 4 0 l325 (.split 4 1 (.leaf [11,6,12] [13,1,9,2,4] 1 1) (.split 4 2 l327 (.split 4 3 (.leaf [11,6,12] [13,1,9,3,4] 1 3) (.split 4 6 (.leaf [11,5] [13,0,7,2,4,6] 0 1) (.split 4 7 (.leaf [11,6,12] [13,0,7,2,4] 1 2) (.split 4 8 (.leaf [11,6,12] [13,0,8,2,4] 1 2) (.split 4 9 (.leaf [11,6,12] [13,1,9,2,4] 1 2) (.split 4 10 (.leaf [11,6,12] [13,1,10,2,4] 1 2) (.split 4 12 l341 (.split 4 13 (.leaf [11,6,12] [13,0,7,2,4] 1 0) (.dead 4))))))))))))
noncomputable def d370 : Cert := (.split 5 0 l334 (.split 5 1 l11 (.split 5 2 l335 (.split 5 3 l12 (.split 5 4 l336 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 d368 (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d371 : Cert := (.split 6 1 (.leaf [11,6,1,9,3] [13,0,7,2,4,5,12] 0 1) (.split 6 2 l18 (.split 6 3 (.leaf [11,6,3] [13,0,7,2,4,5,12] 0 1) (.split 6 4 l19 (.split 6 5 d342 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 d370 (.dead 6))))))))))))
noncomputable def d383 : Cert := (.split 5 0 l345 (.split 5 1 l11 (.split 5 2 l346 (.split 5 3 l12 (.split 5 4 l347 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l177 (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d385 : Cert := (.split 3 0 (.leaf [11,5,12,2,4] [13,0,7,1,9,3] 1 1) (.split 3 1 l4 (.split 3 2 d310 (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 d371 (.split 3 12 d383 (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d425 : Cert := (.split 6 1 l377 (.split 6 2 l18 (.split 6 3 l378 (.split 6 4 l19 (.split 6 5 l301 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 l325 (.dead 6))))))))))))
noncomputable def d438 : Cert := (.split 6 1 l377 (.split 6 2 l18 (.split 6 3 l378 (.split 6 4 l19 (.split 6 5 l303 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 l327 (.dead 6))))))))))))
noncomputable def d447 : Cert := (.split 4 0 d425 (.split 4 1 (.leaf [11,5,6,0,7,2] [13,1,9,3,4] 1 1) (.split 4 2 d438 (.split 4 3 (.leaf [11,5,6,0,7,2] [13,1,9,3,4] 1 3) (.split 4 6 (.leaf [11,5,12,0,7,2] [13,1,9,3,4,6] 1 0) (.split 4 7 (.leaf [11,5,6,0,8,2] [13,1,9,3,4,7] 1 1) (.split 4 8 (.leaf [11,5,6,0,7,2] [13,1,9,3,4,8] 1 1) (.split 4 9 (.leaf [11,5,6,0,7,2] [13,1,9,3,4] 1 2) (.split 4 10 (.leaf [11,5,6,0,7,2] [13,1,10,3,4] 1 2) (.split 4 12 (.leaf [11,5,6,0,7,2] [13,1,9,3,4,12] 1 4) (.split 4 13 (.leaf [11,5,6,0,7,2] [13,1,9,3,4] 1 0) (.dead 4))))))))))))
noncomputable def d449 : Cert := (.split 13 2 (.leaf [11,6,0,7,1,9,3] [13,2,4,5,12] 0 2) (.split 13 3 (.leaf [11,6,0,7,1,10] [13,3,4,5,12] 0 2) (.split 13 4 (.leaf [11,6,0,7,2,3] [13,4,5,12] 0 1) (.split 13 5 (.leaf [11,6,0,7,2,3] [13,5,12,4] 0 1) (.split 13 6 (.leaf [11,5,12,0,7,2,3] [13,6] 1 0) (.split 13 7 (.leaf [11,6,0,8,1,9,3] [13,7,2,4,5,12] 0 3) (.split 13 8 (.leaf [11,6,0,7,1,9,3] [13,8,2,4,5,12] 0 3) (.split 13 9 (.leaf [11,6,0,7,1,10,3] [13,9,2,4,5,12] 0 3) (.split 13 10 (.leaf [11,6,0,7,1,9,3] [13,10,2,4,5,12] 0 3) (.split 13 11 d447 (.split 13 12 (.leaf [11,6,0,7,2,3] [13,12,4,5] 0 1) (.dead 13))))))))))))
noncomputable def d452 : Cert := (.split 10 0 (.leaf [11,5,12,4] [13,0,7,1,10] 1 1) (.split 10 1 l25 (.split 10 4 (.leaf [11,6,0,7,2,3] [13,1,10,4,5,12] 0 3) (.split 10 5 (.leaf [11,6,0,7,2,3] [13,1,10,5,12,4] 0 3) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d449 (.split 10 12 (.leaf [11,6,0,7,2,3] [13,1,10,12,4,5] 0 3) (.split 10 13 l30 (.dead 10))))))))))))
noncomputable def d464 : Cert := (.split 5 0 l345 (.split 5 1 l11 (.split 5 2 l346 (.split 5 3 l12 (.split 5 4 l347 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l177 (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d466 : Cert := (.split 3 0 (.leaf [11,5,12,4] [13,0,7,2,3] 1 1) (.split 3 1 l4 (.split 3 2 (.leaf [11,5,12,4] [13,0,7,2,3] 1 3) (.split 3 6 l5 (.split 3 7 l6 (.split 3 8 l7 (.split 3 9 l8 (.split 3 10 l9 (.split 3 11 d452 (.split 3 12 d464 (.split 3 13 l10 (.dead 3))))))))))))
noncomputable def d494 : Cert := (.split 5 0 l334 (.split 5 1 l11 (.split 5 2 l335 (.split 5 3 l12 (.split 5 4 (.leaf [11,5,4] [13,0,7,2,12] 1 1) (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 (.leaf [11,5] [13,0,7,2,12] 0 1) (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d495 : Cert := (.split 6 1 (.leaf [11,5,6,1,9,3] [13,0,7,2,12] 1 1) (.split 6 2 l18 (.split 6 3 l236 (.split 6 4 l19 (.split 6 5 (.leaf [11,5,6] [13,0,7,2,12] 1 1) (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 d494 (.dead 6))))))))))))
noncomputable def d497 : Cert := (.split 2 0 (.leaf [11,5,12,4] [13,0,7,2] 1 1) (.split 2 1 (.leaf [11,5,12,4] [13,1,9,2] 1 1) (.split 2 5 d466 (.split 2 6 (.leaf [11,5,12,4] [13,0,7,2,6] 1 1) (.split 2 7 (.leaf [11,5,12,4] [13,0,7,2] 1 2) (.split 2 8 (.leaf [11,5,12,4] [13,0,8,2] 1 2) (.split 2 9 (.leaf [11,5,12,4] [13,1,9,2] 1 2) (.split 2 10 (.leaf [11,5,12,4] [13,1,10,2] 1 2) (.split 2 11 l106 (.split 2 12 d495 (.split 2 13 (.leaf [11,5,12,4] [13,0,7,2] 1 0) (.dead 2))))))))))))
noncomputable def d533 : Cert := (.split 5 0 l334 (.split 5 1 l11 (.split 5 2 l335 (.split 5 3 l12 (.split 5 4 l336 (.split 5 7 l13 (.split 5 8 l14 (.split 5 9 l15 (.split 5 10 l16 (.split 5 11 l341 (.split 5 13 l17 (.dead 5))))))))))))
noncomputable def d534 : Cert := (.split 6 1 (.leaf [11,5,6,1,9,3] [13,0,7,2,4,12] 1 1) (.split 6 2 l18 (.split 6 3 l245 (.split 6 4 l19 (.split 6 5 l309 (.split 6 7 l20 (.split 6 8 l21 (.split 6 9 l22 (.split 6 10 l23 (.split 6 11 l24 (.split 6 12 d533 (.dead 6))))))))))))
noncomputable def d536 : Cert := (.split 4 0 (.leaf [11,5,12] [13,0,7,2,4] 0 1) (.split 4 1 (.leaf [11,5,12] [13,1,9,2,4] 0 1) (.split 4 2 (.leaf [11,5,12] [13,0,7,2,4] 0 3) (.split 4 3 (.leaf [11,5,12] [13,1,9,3,4] 0 3) (.split 4 6 (.leaf [11,5,12] [13,0,7,2,4,6] 0 1) (.split 4 7 (.leaf [11,5,12] [13,0,7,2,4] 0 2) (.split 4 8 (.leaf [11,5,12] [13,0,8,2,4] 0 2) (.split 4 9 (.leaf [11,5,12] [13,1,9,2,4] 0 2) (.split 4 10 (.leaf [11,5,12] [13,1,10,2,4] 0 2) (.split 4 12 d534 (.split 4 13 (.leaf [11,5,12] [13,0,7,2,4] 0 0) (.dead 4))))))))))))
noncomputable def d538 : Cert := (.split 12 1 l39 (.split 12 2 d385 (.split 12 3 l40 (.split 12 4 d497 (.split 12 5 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l45 (.split 12 11 d536 (.split 12 13 l46 (.dead 12))))))))))))
noncomputable def d539 : Cert := (.split 11 0 (.leaf [11,0,7,2,4] [13,1,9,3,5,6] 0 0) (.split 11 1 d56 (.split 11 2 (.leaf [11,2,4] [13,1,9,3,5,6] 0 0) (.split 11 3 d157 (.split 11 4 (.leaf [11,4] [13,1,9,3,5,6] 0 0) (.split 11 7 (.leaf [11,7,2,4] [13,1,9,3,5,6] 0 0) (.split 11 8 (.leaf [11,8,2,4] [13,1,9,3,5,6] 0 0) (.split 11 9 (.leaf [11,9,2,4] [13,1,10,3,5,6] 0 0) (.split 11 10 (.leaf [11,10,2,4] [13,1,9,3,5,6] 0 0) (.split 11 12 (.leaf [11,12,0,7,2,4] [13,1,9,3,5,6] 0 0) (.split 11 13 d538 (.dead 11))))))))))))
noncomputable def cert : Cert := d539

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 11 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29798_aux

theorem PEqualNP.Outside.L_lib_29798 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29798_aux.sound 14 PEqualNP.Outside.L_lib_29798_aux.NN 11 13 PEqualNP.Outside.L_lib_29798_aux.arcs PEqualNP.Outside.L_lib_29798_aux.cert (by decide) PEqualNP.Outside.L_lib_29798_aux.ok
