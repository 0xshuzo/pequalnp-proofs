import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29843_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]

def arcs : List ℕ := [7,8,34,41,67,74,100,107,133,140,160,166,192,193,225,226,232,257,258,290,291,323,324,356,357,389,390]

noncomputable def l0 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,1] 0 0)
noncomputable def l1 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,1] 0 2)
noncomputable def l2 : Cert := (.leaf [2,3,11,5,0,8] [4,12,6,1,7] 0 3)
noncomputable def l3 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,1,8] 0 3)
noncomputable def l4 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,1,10] 0 0)
noncomputable def l5 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,1] 0 1)
noncomputable def l6 : Cert := (.leaf [2,0,7] [4,5,6,1,9,3] 0 0)
noncomputable def l7 : Cert := (.leaf [2,5,0,7] [4,12,6,1,9,3] 0 0)
noncomputable def l8 : Cert := (.leaf [2,7] [4,5,6,1,9,3] 0 0)
noncomputable def l9 : Cert := (.leaf [2,8] [4,5,6,1,9,3] 0 0)
noncomputable def l10 : Cert := (.leaf [2,11,5,0,7] [4,12,6,1,9,3] 0 0)
noncomputable def l11 : Cert := (.leaf [2,3,11,5,0,7] [4,10] 0 0)
noncomputable def l12 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6] 0 0)
noncomputable def l13 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6,10] 0 0)
noncomputable def l14 : Cert := (.leaf [2,3,11,5,0,7] [4,12,6] 0 1)
noncomputable def l22 : Cert := (.leaf [2,10,0,7] [4,5,6,1,9,3] 0 0)
noncomputable def l23 : Cert := (.leaf [2,10] [4,5,6,1,9,3] 0 0)
noncomputable def l24 : Cert := (.leaf [2,10,5,0,7] [4,12,6,1,9,3] 0 0)
noncomputable def l25 : Cert := (.leaf [2,10,7] [4,5,6,1,9,3] 0 0)
noncomputable def l26 : Cert := (.leaf [2,10,8] [4,5,6,1,9,3] 0 0)
noncomputable def l27 : Cert := (.leaf [2,10,11,5,0,7] [4,12,6,1,9,3] 0 0)
noncomputable def l28 : Cert := (.leaf [2,3,11,5,0,7] [4,12] 0 0)
noncomputable def l29 : Cert := (.leaf [2,3,11,5,0,7] [4,12,10] 0 0)
noncomputable def l34 : Cert := (.leaf [2,3,11,5] [4,12,6,0,7,1,9] 0 3)
noncomputable def l35 : Cert := (.leaf [2,3,11,5] [4,12,6,0,7,1,9] 1 3)
noncomputable def l36 : Cert := (.leaf [2,3,11,5,7] [4,12,6,0,8,1,9] 0 3)
noncomputable def l37 : Cert := (.leaf [2,3,11,5,8] [4,12,6,0,7,1,9] 0 3)
noncomputable def l38 : Cert := (.leaf [2,3,11,5,10] [4,12,6,0,7,1,9] 1 3)
noncomputable def l39 : Cert := (.leaf [2,3,11,5] [4,12,6,0,7,1,9] 2 3)
noncomputable def l40 : Cert := (.leaf [2,3,11] [4,5,0,7,1,9] 0 2)
noncomputable def l41 : Cert := (.leaf [2,3,11] [4,5,0,7,1,9] 1 2)
noncomputable def l42 : Cert := (.leaf [2,3,11,7] [4,5,0,8,1,9] 0 2)
noncomputable def l43 : Cert := (.leaf [2,3,11,8] [4,5,0,7,1,9] 0 2)
noncomputable def l44 : Cert := (.leaf [2,3,11,10] [4,5,0,7,1,9] 1 2)
noncomputable def l47 : Cert := (.leaf [2,3,11,5,9] [4,12,6,0,7,1] 0 3)
noncomputable def l48 : Cert := (.leaf [2,10,9] [4,5,0,7,1] 0 2)
noncomputable def l62 : Cert := (.leaf [2,3,11,5,1] [4,12,6,0,8,10] 0 0)
noncomputable def l64 : Cert := (.leaf [2,10,6,0,7] [4,5,1,9,3] 0 0)
noncomputable def l65 : Cert := (.leaf [2,10,12,6,0,7] [4,5,1,9,3] 0 0)
noncomputable def l76 : Cert := (.leaf [2,10,1] [4,5,0,8,3] 0 0)
noncomputable def l77 : Cert := (.leaf [2,10,1] [4,5,0,8] 0 1)
noncomputable def l78 : Cert := (.leaf [2,10,1] [4,5,0,8,11] 0 0)
noncomputable def l81 : Cert := (.leaf [2,10,1] [4,12,11] 0 0)
noncomputable def l87 : Cert := (.leaf [2,3,6,1] [4,5] 0 0)
noncomputable def l88 : Cert := (.leaf [2,3,12,6,1] [4,5] 0 0)
noncomputable def l89 : Cert := (.leaf [2,10,1] [4,5] 0 0)
noncomputable def l90 : Cert := (.leaf [2,10,6,1] [4,5] 0 0)
noncomputable def l91 : Cert := (.leaf [2,10,12,6,1] [4,5] 0 0)
noncomputable def l94 : Cert := (.leaf [2,3,11,6,1] [4,5] 0 0)
noncomputable def l99 : Cert := (.leaf [2,3,1] [4,5,12] 0 1)
noncomputable def l100 : Cert := (.leaf [2,3,6,1] [4,5,12] 0 1)
noncomputable def l101 : Cert := (.leaf [2,3,11,5,12] [4,0,7,1] 3 1)
noncomputable def l107 : Cert := (.leaf [2,10,1] [4,5,12] 0 1)
noncomputable def l108 : Cert := (.leaf [2,10,6,1] [4,5,12] 0 1)
noncomputable def l109 : Cert := (.leaf [2,3,11,0,7] [4,5,12] 0 1)
noncomputable def l110 : Cert := (.leaf [2,3,11,1] [4,5,12] 0 1)
noncomputable def l111 : Cert := (.leaf [2,3,11,6,1] [4,5,12] 0 1)
noncomputable def l119 : Cert := (.leaf [2,10,12,6] [4,5,0,7,1] 0 2)
noncomputable def l120 : Cert := (.leaf [2,10,12,6,7] [4,5,0,8,1] 0 2)
noncomputable def l121 : Cert := (.leaf [2,10,12,6,8] [4,5,0,7,1] 0 2)
noncomputable def l122 : Cert := (.leaf [2,10,12,6,9] [4,5,0,7,1] 0 2)
noncomputable def l123 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8] 0 2)
noncomputable def l124 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8,3] 0 0)
noncomputable def l125 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8] 0 0)
noncomputable def l126 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8] 0 1)
noncomputable def l127 : Cert := (.leaf [2,10,12,6,1] [4,5,0,7,8] 0 3)
noncomputable def l129 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8,11] 0 0)
noncomputable def l130 : Cert := (.leaf [2,10,12,0,7] [4,5,6,1,9,3] 0 0)
noncomputable def l131 : Cert := (.leaf [2,10,12] [4,5,0,7,1] 0 2)
noncomputable def l132 : Cert := (.leaf [2,10,12,7] [4,5,0,8,1] 0 2)
noncomputable def l133 : Cert := (.leaf [2,10,12,8] [4,5,0,7,1] 0 2)
noncomputable def l134 : Cert := (.leaf [2,10,12,9] [4,5,0,7,1] 0 2)
noncomputable def l136 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1] 1 2)
noncomputable def l137 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1] 2 2)
noncomputable def l138 : Cert := (.leaf [2,3,11,12,6,1] [4,5,0,8,10] 0 0)
noncomputable def l139 : Cert := (.leaf [2,3,11,12] [4,5,0,7,1] 1 2)
noncomputable def l140 : Cert := (.leaf [2,3,11,12] [4,5,0,7,1] 2 2)
noncomputable def l141 : Cert := (.leaf [2,10,12,1] [4,5,6] 0 1)
noncomputable def l143 : Cert := (.leaf [2,10,9] [4,5,6,1,3] 0 0)
noncomputable def l148 : Cert := (.leaf [2,10,1] [4,5,9,3] 0 0)
noncomputable def l149 : Cert := (.leaf [2,10,1] [4,5,0,8] 0 2)
noncomputable def l150 : Cert := (.leaf [2,10,1] [4,5,0,8] 0 0)
noncomputable def l151 : Cert := (.leaf [2,10,1] [4,5,0,8,6] 0 2)
noncomputable def l152 : Cert := (.leaf [2,10,1] [4,5,0,7,8] 0 3)
noncomputable def l153 : Cert := (.leaf [2,10,1] [4,5,0,8,9] 0 2)
noncomputable def l154 : Cert := (.leaf [2,10,1] [4,5,0,8,12] 0 1)
noncomputable def l167 : Cert := (.leaf [2,10,6,1] [4,5,9,3] 0 0)
noncomputable def l172 : Cert := (.leaf [2,10,6,1] [4,5,0,8] 0 2)
noncomputable def l173 : Cert := (.leaf [2,10,6,1] [4,5,0,8,3] 0 0)
noncomputable def l174 : Cert := (.leaf [2,10,6,1] [4,5,0,8] 0 0)
noncomputable def l175 : Cert := (.leaf [2,10,6,1] [4,5,0,8] 0 1)
noncomputable def l176 : Cert := (.leaf [2,10,6,1] [4,5,0,7,8] 0 3)
noncomputable def l178 : Cert := (.leaf [2,10,6,1] [4,5,0,8,11] 0 0)
noncomputable def l185 : Cert := (.leaf [2,10,6,1] [4,12,11] 0 0)
noncomputable def l187 : Cert := (.leaf [2,10,12,6,1] [4,3] 0 0)
noncomputable def l191 : Cert := (.leaf [2,10,12,6,1] [4,9,3] 0 0)
noncomputable def l192 : Cert := (.leaf [2,10,12,6,1] [4,11] 0 0)
noncomputable def l193 : Cert := (.leaf [2,10,12,6,1] [4,5,9,3] 0 0)
noncomputable def l194 : Cert := (.leaf [2,10,12,6] [4,5,0,7,1,3] 0 0)
noncomputable def l195 : Cert := (.leaf [2,10,12,6,7] [4,5,0,8,1,3] 0 0)
noncomputable def l196 : Cert := (.leaf [2,10,12,6,8] [4,5,0,7,1,3] 0 0)
noncomputable def l197 : Cert := (.leaf [2,10,12,6,9] [4,5,0,7,1,3] 0 0)
noncomputable def l198 : Cert := (.leaf [2,10,12] [4,5,6,1,3] 0 0)
noncomputable def l199 : Cert := (.leaf [2,10,12,7] [4,5,6,1,3] 0 0)
noncomputable def l200 : Cert := (.leaf [2,10,12,8] [4,5,6,1,3] 0 0)
noncomputable def l201 : Cert := (.leaf [2,10,12,9] [4,5,6,1,3] 0 0)
noncomputable def l203 : Cert := (.leaf [2,10,12,5] [4,0,7,1,3] 2 0)
noncomputable def l204 : Cert := (.leaf [2,3,11,9] [4,5,12] 0 1)
noncomputable def l205 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1,9] 1 2)
noncomputable def l206 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1,9] 2 2)
noncomputable def l207 : Cert := (.leaf [2,3,11,12] [4,5,0,7,1,9] 1 2)
noncomputable def l208 : Cert := (.leaf [2,3,11,12] [4,5,0,7,1,9] 2 2)
noncomputable def l212 : Cert := (.leaf [2,10,9] [4,5,6,1] 0 1)
noncomputable def l213 : Cert := (.leaf [2,3,11,0,7] [4,5,6,1] 0 1)
noncomputable def l214 : Cert := (.leaf [2,3,11,9] [4,5,6,1] 0 1)
noncomputable def l229 : Cert := (.leaf [2,10,12,5,0,7] [4,1,9,3] 0 0)
noncomputable def l230 : Cert := (.leaf [2,10,12,5,0,7] [4,6,1,9,3] 0 0)
noncomputable def l231 : Cert := (.leaf [2,10,12,5,0,8] [4,7,1,9,3] 0 0)
noncomputable def l232 : Cert := (.leaf [2,10,12,5,0,7] [4,8,1,9,3] 0 0)
noncomputable def l233 : Cert := (.leaf [2,10,12,6] [4,5,0,7,1] 0 1)
noncomputable def l234 : Cert := (.leaf [2,10,12,6,7] [4,5,0,8,1] 0 1)
noncomputable def l235 : Cert := (.leaf [2,10,12,6,8] [4,5,0,7,1] 0 1)
noncomputable def l236 : Cert := (.leaf [2,10,12,6,9] [4,5,0,7,1] 0 1)
noncomputable def l237 : Cert := (.leaf [2,10,12] [4,5,6,1] 0 1)
noncomputable def l238 : Cert := (.leaf [2,10,12,7] [4,5,6,1] 0 1)
noncomputable def l239 : Cert := (.leaf [2,10,12,8] [4,5,6,1] 0 1)
noncomputable def l240 : Cert := (.leaf [2,10,12,9] [4,5,6,1] 0 1)
noncomputable def l242 : Cert := (.leaf [2,9] [4,5,6,1,11] 0 0)
noncomputable def l244 : Cert := (.leaf [2,3,5,0,7] [4,12,6,1,11] 0 0)
noncomputable def l245 : Cert := (.leaf [2,3,9] [4,5,6,1,11] 0 0)
noncomputable def l246 : Cert := (.leaf [2,10,9] [4,5,6,1,11] 0 0)
noncomputable def l257 : Cert := (.leaf [2,3,1] [4,5,0,8] 0 2)
noncomputable def l258 : Cert := (.leaf [2,3,1] [4,5,0,8] 0 0)
noncomputable def l259 : Cert := (.leaf [2,3,1] [4,5,0,8] 0 1)
noncomputable def l260 : Cert := (.leaf [2,3,1] [4,5,0,8,6] 0 2)
noncomputable def l261 : Cert := (.leaf [2,3,1] [4,5,0,7,8] 0 3)
noncomputable def l263 : Cert := (.leaf [2,3,1] [4,5,0,8,10] 0 0)
noncomputable def l264 : Cert := (.leaf [2,3,1] [4,5,0,8,11] 0 0)
noncomputable def l265 : Cert := (.leaf [2,3,1] [4,5,0,8,12] 0 1)
noncomputable def l269 : Cert := (.leaf [2,12,6,1] [4,5,0,8,3] 0 0)
noncomputable def l286 : Cert := (.leaf [2,3,6,1] [4,5,0,8] 0 2)
noncomputable def l287 : Cert := (.leaf [2,3,6,1] [4,5,0,8] 0 0)
noncomputable def l288 : Cert := (.leaf [2,3,6,1] [4,5,0,8] 0 1)
noncomputable def l289 : Cert := (.leaf [2,3,6,1] [4,5,0,7,8] 0 3)
noncomputable def l292 : Cert := (.leaf [2,3,6,1] [4,5,0,8,11] 0 0)
noncomputable def l308 : Cert := (.leaf [2,3,12,5,0,7] [4,1,11] 0 0)
noncomputable def l309 : Cert := (.leaf [2,3,12,5,0,7] [4,6,1,11] 0 0)
noncomputable def l310 : Cert := (.leaf [2,3,12,5,0,8] [4,7,1,11] 0 0)
noncomputable def l311 : Cert := (.leaf [2,3,12,5,0,7] [4,8,1,11] 0 0)
noncomputable def l312 : Cert := (.leaf [2,3,12,6,1] [4,11] 0 0)
noncomputable def l318 : Cert := (.leaf [2,3,12,6,9] [4,5,0,7,1,11] 0 0)
noncomputable def l319 : Cert := (.leaf [2,3,12,6,1] [4,5,0,8] 0 2)
noncomputable def l320 : Cert := (.leaf [2,3,12,6,1] [4,5,0,8] 0 0)
noncomputable def l321 : Cert := (.leaf [2,3,12,6,1] [4,5,0,8] 0 1)
noncomputable def l322 : Cert := (.leaf [2,3,12,6,1] [4,5,0,7,8] 0 3)
noncomputable def l325 : Cert := (.leaf [2,3,12,6,1] [4,5,0,8,11] 0 0)
noncomputable def l326 : Cert := (.leaf [2,3,12,0,7] [4,5,6,1,11] 0 0)
noncomputable def l327 : Cert := (.leaf [2,3,12] [4,5,6,1,11] 0 0)
noncomputable def l328 : Cert := (.leaf [2,3,12] [4,5,6,1,11] 1 0)
noncomputable def l329 : Cert := (.leaf [2,3,12,7] [4,5,6,1,11] 0 0)
noncomputable def l330 : Cert := (.leaf [2,3,12,8] [4,5,6,1,11] 0 0)
noncomputable def l331 : Cert := (.leaf [2,3,12,9] [4,5,6,1,11] 0 0)
noncomputable def l342 : Cert := (.leaf [2,3,11,0,7] [4,5,6,1,9] 0 1)
noncomputable def l343 : Cert := (.leaf [2,3,11] [4,5,6,1,9] 0 1)
noncomputable def l344 : Cert := (.leaf [2,3,11] [4,5,6,1,9] 1 1)
noncomputable def l345 : Cert := (.leaf [2,3,11,7] [4,5,6,1,9] 0 1)
noncomputable def l346 : Cert := (.leaf [2,3,11,8] [4,5,6,1,9] 0 1)
noncomputable def l347 : Cert := (.leaf [2,3,11,10] [4,5,6,1,9] 1 1)
noncomputable def l348 : Cert := (.leaf [2,3,11,5] [4,12,6,0,7,1] 0 3)
noncomputable def l349 : Cert := (.leaf [2,3,11,5] [4,12,6,0,7,1] 1 3)
noncomputable def l350 : Cert := (.leaf [2,3,11,5,7] [4,12,6,0,8,1] 0 3)
noncomputable def l351 : Cert := (.leaf [2,3,11,5,8] [4,12,6,0,7,1] 0 3)
noncomputable def l355 : Cert := (.leaf [2,3,12,6,0,7] [4,5,1,9] 0 1)
noncomputable def l359 : Cert := (.leaf [2,10,1] [4,5,0,8,9] 0 1)
noncomputable def l361 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8,9] 0 1)
noncomputable def l362 : Cert := (.leaf [2,10,1] [4,5,3] 0 0)
noncomputable def l371 : Cert := (.leaf [2,3,11,5] [4,12,6,0,8,10] 0 0)
noncomputable def l374 : Cert := (.leaf [2,3,11,1] [4,5,0,8,10] 0 0)
noncomputable def l375 : Cert := (.leaf [2,3,11,6,1] [4,5,0,8,10] 0 0)
noncomputable def l376 : Cert := (.leaf [2,3,11,9] [4,5,0,8,10] 0 0)
noncomputable def l381 : Cert := (.leaf [2,10,6,1] [4,5,3] 0 0)
noncomputable def l382 : Cert := (.leaf [2,10,6,0,8] [4,5,7,1,3] 0 0)
noncomputable def l383 : Cert := (.leaf [2,10,6,0,7] [4,5,8,1,3] 0 0)
noncomputable def l384 : Cert := (.leaf [2,10,6,1] [4,5,11] 0 0)
noncomputable def l385 : Cert := (.leaf [2,10,6,1] [4,5,0,8,9] 0 1)
noncomputable def l388 : Cert := (.leaf [2,3,11,5] [4,12,6,0,8] 0 2)
noncomputable def l393 : Cert := (.leaf [2,3,1] [4,5,10] 0 0)
noncomputable def l394 : Cert := (.leaf [2,3,6,1] [4,5,10] 0 0)
noncomputable def l395 : Cert := (.leaf [2,3,9] [4,5,10] 0 0)
noncomputable def l396 : Cert := (.leaf [2,3,12,6,1] [4,5,10] 0 0)
noncomputable def l398 : Cert := (.leaf [2,3,11,1] [4,5,10] 0 0)
noncomputable def l399 : Cert := (.leaf [2,3,11,6,1] [4,5,10] 0 0)
noncomputable def l400 : Cert := (.leaf [2,3,11,9] [4,5,10] 0 0)
noncomputable def l401 : Cert := (.leaf [2,3,11,12,6,1] [4,5,10] 0 0)
noncomputable def l402 : Cert := (.leaf [2,10,12,6,1] [4,5,3] 0 0)
noncomputable def l403 : Cert := (.leaf [2,10,12,6,0,8] [4,5,7,1,3] 0 0)
noncomputable def l404 : Cert := (.leaf [2,10,12,6,0,7] [4,5,8,1,3] 0 0)
noncomputable def l405 : Cert := (.leaf [2,10,12,6,1] [4,5,11] 0 0)
noncomputable def l412 : Cert := (.leaf [2,3,11,5] [4,12,6,0,8] 0 1)
noncomputable def l415 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1,9] 1 1)
noncomputable def l416 : Cert := (.leaf [2,3,11,12,6] [4,5,0,7,1,9] 2 1)
noncomputable def l417 : Cert := (.leaf [2,3,11,12] [4,5,6,1,9] 1 1)
noncomputable def l418 : Cert := (.leaf [2,3,11,12] [4,5,6,1,9] 2 1)
noncomputable def l421 : Cert := (.leaf [2,10,12,6,0,8] [4,5,7,1] 0 1)
noncomputable def l422 : Cert := (.leaf [2,10,12,6,0,7] [4,5,8,1] 0 1)
noncomputable def l423 : Cert := (.leaf [2,10,12,5] [4,0,7,1,9,3] 0 0)
noncomputable def l424 : Cert := (.leaf [2,10,12,5] [4,0,7,1,9,3] 1 0)
noncomputable def l425 : Cert := (.leaf [2,10,12,5] [4,0,7,1,9,3] 2 0)
noncomputable def l427 : Cert := (.leaf [2,10,12,5,6,11] [4,0,7,1,9,3] 3 0)
noncomputable def l437 : Cert := (.leaf [2,3,6,1] [4,5,11] 0 0)
noncomputable def l446 : Cert := (.leaf [2,12,6,1] [4,5,3] 0 0)
noncomputable def l449 : Cert := (.leaf [2,3,12,6,0,8] [4,5,7,1,9] 0 1)
noncomputable def l450 : Cert := (.leaf [2,3,12,6,0,7] [4,5,8,1,9] 0 1)
noncomputable def l451 : Cert := (.leaf [2,3,12,6,1] [4,5,9] 0 1)
noncomputable def l452 : Cert := (.leaf [2,3,12,6,1] [4,5,11] 0 0)
noncomputable def l457 : Cert := (.leaf [2,3,12,6,1] [4,5,0,8,9] 0 1)
noncomputable def l460 : Cert := (.leaf [2,3,11,1] [4,5,6] 0 1)
noncomputable def l461 : Cert := (.leaf [2,3,11,9] [4,5,6] 0 1)
noncomputable def l462 : Cert := (.leaf [2,3,12,1] [4,5,6] 0 1)
noncomputable def l463 : Cert := (.leaf [2,6,1] [4,12,11] 0 0)
noncomputable def l465 : Cert := (.leaf [2,3,11,6,1] [4,5,0,8,12] 0 1)
noncomputable def l466 : Cert := (.leaf [2,1] [4,5,6,11] 0 0)
noncomputable def l467 : Cert := (.leaf [2,3,11,6] [4,5,0,7,1,9] 2 1)
noncomputable def l468 : Cert := (.leaf [2,3,12,1] [4,5,6,11] 0 0)
noncomputable def l469 : Cert := (.leaf [2,3,0,7] [4,5,6,1,9,11] 0 0)
noncomputable def l470 : Cert := (.leaf [2,3] [4,5,6,1,9,11] 0 0)
noncomputable def l471 : Cert := (.leaf [2,3,5,0,7] [4,12,6,1,9,11] 0 0)
noncomputable def l472 : Cert := (.leaf [2,3,7] [4,5,6,1,9,11] 0 0)
noncomputable def l473 : Cert := (.leaf [2,3,8] [4,5,6,1,9,11] 0 0)
noncomputable def l474 : Cert := (.leaf [2,3,10] [4,5,6,1,9,11] 1 0)
noncomputable def l483 : Cert := (.leaf [2,3,1] [4,5,0,8,9,11] 0 0)
noncomputable def l490 : Cert := (.leaf [2,3,6,0,7] [4,5,1,9,11] 0 0)
noncomputable def l496 : Cert := (.leaf [2,3,6,1] [4,5,0,8,9,11] 0 0)
noncomputable def l502 : Cert := (.leaf [2,3,12,5,0,7] [4,1,9,11] 0 0)
noncomputable def l503 : Cert := (.leaf [2,3,12,5,0,7] [4,6,1,9,11] 0 0)
noncomputable def l504 : Cert := (.leaf [2,3,12,5,0,8] [4,7,1,9,11] 0 0)
noncomputable def l505 : Cert := (.leaf [2,3,12,5,0,7] [4,8,1,9,11] 0 0)
noncomputable def l506 : Cert := (.leaf [2,3,12,6,1] [4,9,11] 0 0)
noncomputable def l507 : Cert := (.leaf [2,3,12,6,0,7] [4,5,1,9,11] 0 0)
noncomputable def l514 : Cert := (.leaf [2,3,12,0,7] [4,5,6,1,9,11] 0 0)
noncomputable def l533 : Cert := (.leaf [2,10,12,6,1] [4,5,0,8,9,3] 0 0)
noncomputable def l535 : Cert := (.leaf [2,3,11] [4,5,12] 1 1)
noncomputable def l539 : Cert := (.leaf [2,3,12,6] [4,5,0,7,1,9,11] 1 0)
noncomputable def l540 : Cert := (.leaf [2,3,12] [4,5,6,1,9,11] 1 0)
noncomputable def l543 : Cert := (.leaf [2,3,11] [4,5,6,1] 0 1)
noncomputable def l544 : Cert := (.leaf [2,3,11] [4,5,6,1] 1 1)
noncomputable def l545 : Cert := (.leaf [2,3,11,7] [4,5,6,1] 0 1)
noncomputable def l546 : Cert := (.leaf [2,3,11,8] [4,5,6,1] 0 1)
noncomputable def l547 : Cert := (.leaf [2,3,11,10] [4,5,6,1] 1 1)
noncomputable def l551 : Cert := (.leaf [2,3,6,1] [4,5,9,11] 0 0)
noncomputable def l559 : Cert := (.leaf [2,3,12,6,1] [4,5,9,11] 0 0)
noncomputable def l568 : Cert := (.leaf [2,3,12,5,6] [4,0,7,1,9,11] 3 0)
noncomputable def l569 : Cert := (.leaf [2,3,11,12] [4,5,6] 2 1)
noncomputable def l582 : Cert := (.leaf [2,3,12,6,0,8] [4,5,7,1,11] 0 0)
noncomputable def l583 : Cert := (.leaf [2,3,12,6,0,7] [4,5,8,1,11] 0 0)
noncomputable def l593 : Cert := (.leaf [2,10,12,11,0,7] [4,5,6,1,9,3] 0 0)
noncomputable def l594 : Cert := (.leaf [2,10,12,11] [4,5,6,1,9,3] 0 0)
noncomputable def l595 : Cert := (.leaf [2,10,12,6,11] [4,5,0,7,1,9,3] 3 0)
noncomputable def l596 : Cert := (.leaf [2,10,12,11,7] [4,5,6,1,9,3] 0 0)
noncomputable def l597 : Cert := (.leaf [2,10,12,11,8] [4,5,6,1,9,3] 0 0)
noncomputable def l598 : Cert := (.leaf [2,10,12,11] [4,5,6,1,9,3] 1 0)
noncomputable def l599 : Cert := (.leaf [2,10,12,11] [4,5,6,1,9,3] 2 0)
noncomputable def d11 : Cert := (.split 8 0 (.leaf [2,3,11,5,1] [4,12,6,0,8] 0 3) (.split 8 3 l76 (.split 8 4 (.leaf [2,3,11,5,1] [4,12,6,0,8] 0 0) (.split 8 5 l77 (.split 8 6 (.leaf [2,3,11,5,1] [4,12,6,0,8] 0 2) (.split 8 7 (.leaf [2,3,11,5,1] [4,12,6,0,7,8] 0 4) (.split 8 9 (.leaf [2,3,11,5,1] [4,12,6,0,8,9] 0 3) (.split 8 10 l62 (.split 8 11 l78 (.split 8 12 (.leaf [2,3,11,5,1] [4,12,6,0,8] 0 1) (.dead 8)))))))))))
noncomputable def d20 : Cert := (.split 10 0 l22 (.split 10 1 d11 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l64 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 l65 (.dead 10)))))))))))
noncomputable def d33 : Cert := (.split 10 0 l22 (.split 10 1 l89 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l90 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 l91 (.dead 10)))))))))))
noncomputable def d72 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l131 (.split 12 3 l139 (.split 12 4 l28 (.split 12 7 l132 (.split 12 8 l133 (.split 12 9 l134 (.split 12 10 l29 (.split 12 11 l140 (.dead 12)))))))))))
noncomputable def d79 : Cert := (.split 6 2 l119 (.split 6 3 l136 (.split 6 4 l12 (.split 6 5 d72 (.split 6 7 l120 (.split 6 8 l121 (.split 6 9 l122 (.split 6 10 l13 (.split 6 11 l137 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d80 : Cert := (.split 11 0 l109 (.split 11 1 l110 (.split 11 2 l40 (.split 11 3 l41 (.split 11 6 l111 (.split 11 7 l42 (.split 11 8 l43 (.split 11 9 (.leaf [2,3,11,9] [4,5,0,7,1] 0 2) (.split 11 10 l44 (.split 11 12 d79 (.dead 11)))))))))))
noncomputable def d88 : Cert := (.split 4 0 l101 (.split 4 1 (.leaf [2,3,11,5,12] [4,1,0,7] 3 1) (.split 4 2 d80 (.split 4 3 (.leaf [2,10,12,5] [4,3] 2 0) (.split 4 6 (.leaf [2,3,11,5,12] [4,6,0,7,1] 3 2) (.split 4 7 (.leaf [2,3,11,5,12] [4,7,1,0] 3 1) (.split 4 8 (.leaf [2,3,11,5,12] [4,8,1,0] 3 1) (.split 4 9 (.leaf [2,3,11,5,12] [4,9,0,7,1] 3 2) (.split 4 10 l11 (.split 4 11 (.leaf [2,10,12,5] [4,11] 2 0) (.dead 4)))))))))))
noncomputable def d89 : Cert := (.split 10 0 l22 (.split 10 1 l107 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l108 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 d88 (.dead 10)))))))))))
noncomputable def d90 : Cert := (.split 5 1 d20 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 d33 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l47 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 d89 (.dead 5)))))))))))
noncomputable def d102 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 l153 (.split 8 10 l62 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d112 : Cert := (.split 5 1 d102 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l89 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l148 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 l107 (.dead 5)))))))))))
noncomputable def d125 : Cert := (.split 5 1 l64 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l90 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l167 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 l108 (.dead 5)))))))))))
noncomputable def d163 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l198 (.split 12 3 l207 (.split 12 4 l28 (.split 12 7 l199 (.split 12 8 l200 (.split 12 9 l201 (.split 12 10 l29 (.split 12 11 l208 (.dead 12)))))))))))
noncomputable def d170 : Cert := (.split 6 2 l194 (.split 6 3 l205 (.split 6 4 l12 (.split 6 5 d163 (.split 6 7 l195 (.split 6 8 l196 (.split 6 9 l197 (.split 6 10 l13 (.split 6 11 l206 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d171 : Cert := (.split 11 0 l109 (.split 11 1 l110 (.split 11 2 l40 (.split 11 3 l41 (.split 11 6 l111 (.split 11 7 l42 (.split 11 8 l43 (.split 11 9 l204 (.split 11 10 l44 (.split 11 12 d170 (.dead 11)))))))))))
noncomputable def d179 : Cert := (.split 4 0 l203 (.split 4 1 (.leaf [2,10,12,5,0,7] [4,1,3] 0 0) (.split 4 2 d171 (.split 4 3 l187 (.split 4 6 (.leaf [2,10,12,5,0,7] [4,6,1,3] 0 0) (.split 4 7 (.leaf [2,10,12,5,0,8] [4,7,1,3] 0 0) (.split 4 8 (.leaf [2,10,12,5,0,7] [4,8,1,3] 0 0) (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d180 : Cert := (.split 5 1 l65 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l91 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l193 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 d179 (.dead 5)))))))))))
noncomputable def d181 : Cert := (.split 10 0 l22 (.split 10 1 d112 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 d125 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l143 (.split 10 11 l27 (.split 10 12 d180 (.dead 10)))))))))))
noncomputable def d194 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 l153 (.split 8 10 l62 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d204 : Cert := (.split 5 1 d194 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l89 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l148 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 l107 (.dead 5)))))))))))
noncomputable def d217 : Cert := (.split 5 1 l64 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l90 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l167 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 l108 (.dead 5)))))))))))
noncomputable def d255 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l237 (.split 12 3 l207 (.split 12 4 l28 (.split 12 7 l238 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l29 (.split 12 11 l208 (.dead 12)))))))))))
noncomputable def d262 : Cert := (.split 6 2 l233 (.split 6 3 l205 (.split 6 4 l12 (.split 6 5 d255 (.split 6 7 l234 (.split 6 8 l235 (.split 6 9 l236 (.split 6 10 l13 (.split 6 11 l206 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d263 : Cert := (.split 11 0 l213 (.split 11 1 l110 (.split 11 2 l40 (.split 11 3 l41 (.split 11 6 l111 (.split 11 7 l42 (.split 11 8 l43 (.split 11 9 l214 (.split 11 10 l44 (.split 11 12 d262 (.dead 11)))))))))))
noncomputable def d271 : Cert := (.split 4 0 (.leaf [2,10,12,5] [4,0,7,1,9] 2 1) (.split 4 1 l229 (.split 4 2 d263 (.split 4 3 l187 (.split 4 6 l230 (.split 4 7 l231 (.split 4 8 l232 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d272 : Cert := (.split 5 1 l65 (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l91 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 l193 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 d271 (.dead 5)))))))))))
noncomputable def d273 : Cert := (.split 10 0 l22 (.split 10 1 d204 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 d217 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 d272 (.dead 10)))))))))))
noncomputable def d290 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d299 : Cert := (.split 8 0 l257 (.split 8 3 d290 (.split 8 4 l258 (.split 8 5 l259 (.split 8 6 l260 (.split 8 7 l261 (.split 8 9 (.leaf [2,3,1] [4,5,0,8,9] 0 2) (.split 8 10 l263 (.split 8 11 l264 (.split 8 12 l265 (.dead 8)))))))))))
noncomputable def d318 : Cert := (.split 10 0 l22 (.split 10 1 l148 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l167 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l193 (.dead 10)))))))))))
noncomputable def d322 : Cert := (.split 5 1 (.leaf [2,3,6,0,7] [4,5,1,11] 0 0) (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l87 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 d318 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 l100 (.dead 5)))))))))))
noncomputable def d343 : Cert := (.split 10 0 l22 (.split 10 1 l148 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l167 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l193 (.dead 10)))))))))))
noncomputable def d379 : Cert := (.split 12 0 l326 (.split 12 1 l141 (.split 12 2 l327 (.split 12 3 l328 (.split 12 4 l28 (.split 12 7 l329 (.split 12 8 l330 (.split 12 9 l331 (.split 12 10 l29 (.split 12 11 l208 (.dead 12)))))))))))
noncomputable def d386 : Cert := (.split 6 2 (.leaf [2,3,12,6] [4,5,0,7,1,9] 0 2) (.split 6 3 (.leaf [2,3,12,6] [4,5,0,7,1,9] 1 2) (.split 6 4 l12 (.split 6 5 d379 (.split 6 7 (.leaf [2,3,12,6,7] [4,5,0,8,1,9] 0 2) (.split 6 8 (.leaf [2,3,12,6,8] [4,5,0,7,1,9] 0 2) (.split 6 9 l318 (.split 6 10 l13 (.split 6 11 l206 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d387 : Cert := (.split 11 0 l109 (.split 11 1 l110 (.split 11 2 l40 (.split 11 3 l41 (.split 11 6 l111 (.split 11 7 l42 (.split 11 8 l43 (.split 11 9 l204 (.split 11 10 l44 (.split 11 12 d386 (.dead 11)))))))))))
noncomputable def d395 : Cert := (.split 4 0 (.leaf [2,3,12,5] [4,0,7,1,9] 2 1) (.split 4 1 l308 (.split 4 2 d387 (.split 4 3 l187 (.split 4 6 l309 (.split 4 7 l310 (.split 4 8 l311 (.split 4 9 (.leaf [2,3,12,5] [4,9,0,7,1] 2 1) (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d396 : Cert := (.split 10 0 l22 (.split 10 1 l107 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l108 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 d395 (.dead 10)))))))))))
noncomputable def d397 : Cert := (.split 5 1 (.leaf [2,3,12,6,0,7] [4,5,1,11] 0 0) (.split 5 2 l34 (.split 5 3 l35 (.split 5 4 l88 (.split 5 7 l36 (.split 5 8 l37 (.split 5 9 d343 (.split 5 10 l38 (.split 5 11 l39 (.split 5 12 d396 (.dead 5)))))))))))
noncomputable def d398 : Cert := (.split 3 0 (.leaf [2,3,0,7] [4,5,6,1,11] 0 0) (.split 3 1 d299 (.split 3 2 (.leaf [2,3] [4,5,0,7,1,9] 0 2) (.split 3 5 l244 (.split 3 6 d322 (.split 3 7 (.leaf [2,3,7] [4,5,0,8,1,9] 0 2) (.split 3 8 (.leaf [2,3,8] [4,5,0,7,1,9] 0 2) (.split 3 9 l245 (.split 3 10 (.leaf [2,3,10] [4,5,0,7,1,9] 1 2) (.split 3 12 d397 (.dead 3)))))))))))
noncomputable def d400 : Cert := (.split 1 0 d90 (.split 1 3 d181 (.split 1 4 l0 (.split 1 5 d273 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 10 l4 (.split 1 11 d398 (.split 1 12 l5 (.dead 1)))))))))))
noncomputable def d414 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 l359 (.split 8 10 l62 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d423 : Cert := (.split 10 0 l22 (.split 10 1 d414 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l64 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 l65 (.dead 10)))))))))))
noncomputable def d436 : Cert := (.split 10 0 l22 (.split 10 1 l89 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l90 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 l91 (.dead 10)))))))))))
noncomputable def d475 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l131 (.split 12 3 l139 (.split 12 4 l28 (.split 12 7 l132 (.split 12 8 l133 (.split 12 9 l134 (.split 12 10 l29 (.split 12 11 l140 (.dead 12)))))))))))
noncomputable def d482 : Cert := (.split 6 2 l119 (.split 6 3 l136 (.split 6 4 l12 (.split 6 5 d475 (.split 6 7 l120 (.split 6 8 l121 (.split 6 9 l122 (.split 6 10 l13 (.split 6 11 l137 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d483 : Cert := (.split 11 0 l342 (.split 11 1 l110 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l111 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l204 (.split 11 10 l347 (.split 11 12 d482 (.dead 11)))))))))))
noncomputable def d491 : Cert := (.split 4 0 l101 (.split 4 1 l229 (.split 4 2 d483 (.split 4 3 l187 (.split 4 6 l230 (.split 4 7 l231 (.split 4 8 l232 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d492 : Cert := (.split 10 0 l22 (.split 10 1 l107 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l108 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 d491 (.dead 10)))))))))))
noncomputable def d493 : Cert := (.split 5 1 d423 (.split 5 2 l348 (.split 5 3 l349 (.split 5 4 d436 (.split 5 7 l350 (.split 5 8 l351 (.split 5 9 l47 (.split 5 10 (.leaf [2,3,11,5,10] [4,12,6,0,7,1] 1 3) (.split 5 11 (.leaf [2,3,11,5] [4,12,6,0,7,1] 2 3) (.split 5 12 d492 (.dead 5)))))))))))
noncomputable def d512 : Cert := (.split 11 0 l342 (.split 11 1 l374 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l375 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l376 (.split 11 10 l347 (.split 11 12 l138 (.dead 11)))))))))))
noncomputable def d515 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 l359 (.split 8 10 d512 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d529 : Cert := (.split 8 0 l172 (.split 8 3 l173 (.split 8 4 l174 (.split 8 5 l175 (.split 8 6 l388 (.split 8 7 l176 (.split 8 9 l385 (.split 8 10 l371 (.split 8 11 l178 (.split 8 12 (.leaf [2,10,6,1] [4,5,0,8,12] 0 1) (.dead 8)))))))))))
noncomputable def d545 : Cert := (.split 11 0 l342 (.split 11 1 l398 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l399 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l400 (.split 11 10 l347 (.split 11 12 l401 (.dead 11)))))))))))
noncomputable def d548 : Cert := (.split 5 1 l64 (.split 5 2 d529 (.split 5 3 l381 (.split 5 4 l90 (.split 5 7 l382 (.split 5 8 l383 (.split 5 9 l167 (.split 5 10 d545 (.split 5 11 l384 (.split 5 12 l108 (.dead 5)))))))))))
noncomputable def d563 : Cert := (.split 5 1 l65 (.split 5 2 (.leaf [2,10,12,5] [4,0,7,1,3] 0 0) (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l403 (.split 5 8 l404 (.split 5 9 l193 (.split 5 10 (.leaf [2,10,12,5] [4,0,7,1,3] 1 0) (.split 5 11 l405 (.split 5 12 l203 (.dead 5)))))))))))
noncomputable def d576 : Cert := (.split 8 0 l123 (.split 8 3 l124 (.split 8 4 l125 (.split 8 5 l126 (.split 8 6 l388 (.split 8 7 l127 (.split 8 9 l361 (.split 8 10 l371 (.split 8 11 l129 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d592 : Cert := (.split 11 0 l342 (.split 11 1 l398 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l399 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l400 (.split 11 10 l347 (.split 11 12 l401 (.dead 11)))))))))))
noncomputable def d616 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l198 (.split 12 3 l417 (.split 12 4 l28 (.split 12 7 l199 (.split 12 8 l200 (.split 12 9 l201 (.split 12 10 l29 (.split 12 11 l418 (.dead 12)))))))))))
noncomputable def d623 : Cert := (.split 6 2 l194 (.split 6 3 l415 (.split 6 4 l12 (.split 6 5 d616 (.split 6 7 l195 (.split 6 8 l196 (.split 6 9 l197 (.split 6 10 l13 (.split 6 11 l416 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d624 : Cert := (.split 11 0 l342 (.split 11 1 l110 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l111 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l204 (.split 11 10 l347 (.split 11 12 d623 (.dead 11)))))))))))
noncomputable def d625 : Cert := (.split 5 1 l65 (.split 5 2 d576 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l403 (.split 5 8 l404 (.split 5 9 l193 (.split 5 10 d592 (.split 5 11 l405 (.split 5 12 d624 (.dead 5)))))))))))
noncomputable def d633 : Cert := (.split 4 0 d563 (.split 4 1 l229 (.split 4 2 d625 (.split 4 3 l187 (.split 4 6 l230 (.split 4 7 l231 (.split 4 8 l232 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d634 : Cert := (.split 10 0 l22 (.split 10 1 d515 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 d548 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l143 (.split 10 11 l27 (.split 10 12 d633 (.dead 10)))))))))))
noncomputable def d654 : Cert := (.split 11 0 l342 (.split 11 1 l374 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l375 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l376 (.split 11 10 l347 (.split 11 12 l138 (.dead 11)))))))))))
noncomputable def d657 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 l359 (.split 8 10 d654 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d671 : Cert := (.split 8 0 l172 (.split 8 3 l173 (.split 8 4 l174 (.split 8 5 l175 (.split 8 6 l388 (.split 8 7 l176 (.split 8 9 l385 (.split 8 10 l371 (.split 8 11 l178 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d687 : Cert := (.split 11 0 l342 (.split 11 1 l398 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l399 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l400 (.split 11 10 l347 (.split 11 12 l401 (.dead 11)))))))))))
noncomputable def d690 : Cert := (.split 5 1 l64 (.split 5 2 d671 (.split 5 3 l381 (.split 5 4 l90 (.split 5 7 (.leaf [2,10,6,0,8] [4,5,7,1] 0 1) (.split 5 8 (.leaf [2,10,6,0,7] [4,5,8,1] 0 1) (.split 5 9 l167 (.split 5 10 d687 (.split 5 11 l384 (.split 5 12 l108 (.dead 5)))))))))))
noncomputable def d705 : Cert := (.split 5 1 l65 (.split 5 2 l423 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l421 (.split 5 8 l422 (.split 5 9 l193 (.split 5 10 l424 (.split 5 11 l405 (.split 5 12 l425 (.dead 5)))))))))))
noncomputable def d718 : Cert := (.split 8 0 l123 (.split 8 3 l124 (.split 8 4 l125 (.split 8 5 l126 (.split 8 6 l388 (.split 8 7 l127 (.split 8 9 l361 (.split 8 10 l371 (.split 8 11 l129 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d734 : Cert := (.split 11 0 l342 (.split 11 1 l398 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l399 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l400 (.split 11 10 l347 (.split 11 12 l401 (.dead 11)))))))))))
noncomputable def d758 : Cert := (.split 12 0 l130 (.split 12 1 l141 (.split 12 2 l237 (.split 12 3 l417 (.split 12 4 l28 (.split 12 7 l238 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l29 (.split 12 11 l418 (.dead 12)))))))))))
noncomputable def d765 : Cert := (.split 6 2 l233 (.split 6 3 l415 (.split 6 4 l12 (.split 6 5 d758 (.split 6 7 l234 (.split 6 8 l235 (.split 6 9 l236 (.split 6 10 l13 (.split 6 11 l416 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d766 : Cert := (.split 11 0 l342 (.split 11 1 l110 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l111 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l214 (.split 11 10 l347 (.split 11 12 d765 (.dead 11)))))))))))
noncomputable def d767 : Cert := (.split 5 1 l65 (.split 5 2 d718 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l421 (.split 5 8 l422 (.split 5 9 l193 (.split 5 10 d734 (.split 5 11 l405 (.split 5 12 d766 (.dead 5)))))))))))
noncomputable def d775 : Cert := (.split 4 0 d705 (.split 4 1 l229 (.split 4 2 d767 (.split 4 3 l187 (.split 4 6 l230 (.split 4 7 l231 (.split 4 8 l232 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d776 : Cert := (.split 10 0 l22 (.split 10 1 d657 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 d690 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 d775 (.dead 10)))))))))))
noncomputable def d793 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d802 : Cert := (.split 8 0 l257 (.split 8 3 d793 (.split 8 4 l258 (.split 8 5 l259 (.split 8 6 l260 (.split 8 7 l261 (.split 8 9 (.leaf [2,3,1] [4,5,0,8,9] 0 1) (.split 8 10 l263 (.split 8 11 l264 (.split 8 12 l265 (.dead 8)))))))))))
noncomputable def d817 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d826 : Cert := (.split 8 0 l286 (.split 8 3 d817 (.split 8 4 l287 (.split 8 5 l288 (.split 8 6 l388 (.split 8 7 l289 (.split 8 9 (.leaf [2,3,6,1] [4,5,0,8,9] 0 1) (.split 8 10 l371 (.split 8 11 l292 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d837 : Cert := (.split 10 0 l22 (.split 10 1 l362 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l381 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l402 (.dead 10)))))))))))
noncomputable def d845 : Cert := (.split 5 1 (.leaf [2,3,6,0,7] [4,5,1,9] 0 1) (.split 5 2 d826 (.split 5 3 d837 (.split 5 4 l87 (.split 5 7 (.leaf [2,3,6,0,8] [4,5,7,1,9] 0 1) (.split 5 8 (.leaf [2,3,6,0,7] [4,5,8,1,9] 0 1) (.split 5 9 (.leaf [2,3,6,1] [4,5,9] 0 1) (.split 5 10 l394 (.split 5 11 l437 (.split 5 12 l100 (.dead 5)))))))))))
noncomputable def d888 : Cert := (.split 8 0 l319 (.split 8 3 l124 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l457 (.split 8 10 l375 (.split 8 11 l325 (.split 8 12 l465 (.dead 8)))))))))))
noncomputable def d897 : Cert := (.split 5 1 (.leaf [2,3,11,6,0,7] [4,5,1,9] 0 1) (.split 5 2 d888 (.split 5 3 l402 (.split 5 4 l94 (.split 5 7 l449 (.split 5 8 l450 (.split 5 9 l451 (.split 5 10 l399 (.split 5 11 l452 (.split 5 12 l111 (.dead 5)))))))))))
noncomputable def d903 : Cert := (.split 11 0 l342 (.split 11 1 l460 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 d897 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l461 (.split 11 10 l347 (.split 11 12 l418 (.dead 11)))))))))))
noncomputable def d911 : Cert := (.split 4 0 (.leaf [2,3,12,5,6] [4,0,7,1,11] 3 0) (.split 4 1 l308 (.split 4 2 d903 (.split 4 3 l187 (.split 4 6 l309 (.split 4 7 l310 (.split 4 8 l311 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d912 : Cert := (.split 10 0 l22 (.split 10 1 l81 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l185 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 d911 (.dead 10)))))))))))
noncomputable def d913 : Cert := (.split 12 0 l326 (.split 12 1 l462 (.split 12 2 l327 (.split 12 3 l328 (.split 12 4 l28 (.split 12 7 l329 (.split 12 8 l330 (.split 12 9 l331 (.split 12 10 l29 (.split 12 11 d912 (.dead 12)))))))))))
noncomputable def d951 : Cert := (.split 8 0 l319 (.split 8 3 l124 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l457 (.split 8 10 l371 (.split 8 11 l325 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d969 : Cert := (.split 11 0 l342 (.split 11 1 l110 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l467 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l204 (.split 11 10 l347 (.split 11 12 l418 (.dead 11)))))))))))
noncomputable def d970 : Cert := (.split 5 1 l355 (.split 5 2 d951 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l449 (.split 5 8 l450 (.split 5 9 l451 (.split 5 10 l396 (.split 5 11 l452 (.split 5 12 d969 (.dead 5)))))))))))
noncomputable def d988 : Cert := (.split 8 0 l319 (.split 8 3 l269 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l457 (.split 8 10 l371 (.split 8 11 l325 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1006 : Cert := (.split 11 0 l342 (.split 11 1 l110 (.split 11 2 l343 (.split 11 3 l344 (.split 11 6 l467 (.split 11 7 l345 (.split 11 8 l346 (.split 11 9 l204 (.split 11 10 l347 (.split 11 12 l418 (.dead 11)))))))))))
noncomputable def d1007 : Cert := (.split 5 1 l355 (.split 5 2 d988 (.split 5 3 l446 (.split 5 4 l91 (.split 5 7 l449 (.split 5 8 l450 (.split 5 9 l451 (.split 5 10 l396 (.split 5 11 l452 (.split 5 12 d1006 (.dead 5)))))))))))
noncomputable def d1008 : Cert := (.split 2 0 l6 (.split 2 1 l466 (.split 2 4 d970 (.split 2 5 l7 (.split 2 6 l463 (.split 2 7 l8 (.split 2 8 l9 (.split 2 9 l242 (.split 2 11 l10 (.split 2 12 d1007 (.dead 2)))))))))))
noncomputable def d1016 : Cert := (.split 4 0 l427 (.split 4 1 l308 (.split 4 2 d1008 (.split 4 3 l187 (.split 4 6 l309 (.split 4 7 l310 (.split 4 8 l311 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d1017 : Cert := (.split 10 0 l22 (.split 10 1 l81 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l185 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 d1016 (.dead 10)))))))))))
noncomputable def d1018 : Cert := (.split 12 0 l326 (.split 12 1 l468 (.split 12 2 l327 (.split 12 3 l328 (.split 12 4 l28 (.split 12 7 l329 (.split 12 8 l330 (.split 12 9 l331 (.split 12 10 l29 (.split 12 11 d1017 (.dead 12)))))))))))
noncomputable def d1020 : Cert := (.split 6 2 (.leaf [2,3,12,6] [4,5,0,7,1,9] 0 1) (.split 6 3 (.leaf [2,3,12,6] [4,5,0,7,1,9] 1 1) (.split 6 4 l12 (.split 6 5 d913 (.split 6 7 (.leaf [2,3,12,6,7] [4,5,0,8,1,9] 0 1) (.split 6 8 (.leaf [2,3,12,6,8] [4,5,0,7,1,9] 0 1) (.split 6 9 l318 (.split 6 10 l13 (.split 6 11 d1018 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d1021 : Cert := (.split 3 0 (.leaf [2,3,0,7] [4,5,6,1,9] 0 1) (.split 3 1 d802 (.split 3 2 (.leaf [2,3] [4,5,6,1,9] 0 1) (.split 3 5 l244 (.split 3 6 d845 (.split 3 7 (.leaf [2,3,7] [4,5,6,1,9] 0 1) (.split 3 8 (.leaf [2,3,8] [4,5,6,1,9] 0 1) (.split 3 9 l245 (.split 3 10 (.leaf [2,3,10] [4,5,6,1,9] 1 1) (.split 3 12 d1020 (.dead 3)))))))))))
noncomputable def d1023 : Cert := (.split 1 0 d493 (.split 1 3 d634 (.split 1 4 l0 (.split 1 5 d776 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 10 l4 (.split 1 11 d1021 (.split 1 12 l5 (.dead 1)))))))))))
noncomputable def d1040 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1049 : Cert := (.split 8 0 l257 (.split 8 3 d1040 (.split 8 4 l258 (.split 8 5 l259 (.split 8 6 l260 (.split 8 7 l261 (.split 8 9 l483 (.split 8 10 l263 (.split 8 11 l264 (.split 8 12 l265 (.dead 8)))))))))))
noncomputable def d1059 : Cert := (.split 5 1 d1049 (.split 5 2 l348 (.split 5 3 l349 (.split 5 4 (.leaf [2,3,1] [4,5] 0 0) (.split 5 7 l350 (.split 5 8 l351 (.split 5 9 l47 (.split 5 10 l393 (.split 5 11 (.leaf [2,3,1] [4,5,11] 0 0) (.split 5 12 l99 (.dead 5)))))))))))
noncomputable def d1072 : Cert := (.split 5 1 l490 (.split 5 2 l348 (.split 5 3 l349 (.split 5 4 l87 (.split 5 7 l350 (.split 5 8 l351 (.split 5 9 l47 (.split 5 10 l394 (.split 5 11 l437 (.split 5 12 l100 (.dead 5)))))))))))
noncomputable def d1119 : Cert := (.split 12 0 l514 (.split 12 1 l462 (.split 12 2 (.leaf [2,3,12] [4,5,0,7,1] 0 2) (.split 12 3 (.leaf [2,3,12] [4,5,0,7,1] 1 2) (.split 12 4 l28 (.split 12 7 (.leaf [2,3,12,7] [4,5,0,8,1] 0 2) (.split 12 8 (.leaf [2,3,12,8] [4,5,0,7,1] 0 2) (.split 12 9 (.leaf [2,3,12,9] [4,5,0,7,1] 0 2) (.split 12 10 l29 (.split 12 11 l140 (.dead 12)))))))))))
noncomputable def d1126 : Cert := (.split 6 2 (.leaf [2,3,12,6] [4,5,0,7,1] 0 2) (.split 6 3 (.leaf [2,3,12,6] [4,5,0,7,1] 1 2) (.split 6 4 l12 (.split 6 5 d1119 (.split 6 7 (.leaf [2,3,12,6,7] [4,5,0,8,1] 0 2) (.split 6 8 (.leaf [2,3,12,6,8] [4,5,0,7,1] 0 2) (.split 6 9 (.leaf [2,3,12,6,9] [4,5,0,7,1] 0 2) (.split 6 10 l13 (.split 6 11 l137 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d1127 : Cert := (.split 11 0 l109 (.split 11 1 l110 (.split 11 2 (.leaf [2,3,11] [4,5,0,7,1] 0 2) (.split 11 3 (.leaf [2,3,11] [4,5,0,7,1] 1 2) (.split 11 6 l111 (.split 11 7 (.leaf [2,3,11,7] [4,5,0,8,1] 0 2) (.split 11 8 (.leaf [2,3,11,8] [4,5,0,7,1] 0 2) (.split 11 9 l204 (.split 11 10 (.leaf [2,3,11,10] [4,5,0,7,1] 1 2) (.split 11 12 d1126 (.dead 11)))))))))))
noncomputable def d1135 : Cert := (.split 4 0 l425 (.split 4 1 l502 (.split 4 2 d1127 (.split 4 3 l187 (.split 4 6 l503 (.split 4 7 l504 (.split 4 8 l505 (.split 4 9 l506 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d1136 : Cert := (.split 10 0 l22 (.split 10 1 l107 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l108 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l48 (.split 10 11 l27 (.split 10 12 d1135 (.dead 10)))))))))))
noncomputable def d1137 : Cert := (.split 5 1 l507 (.split 5 2 l348 (.split 5 3 l349 (.split 5 4 l88 (.split 5 7 l350 (.split 5 8 l351 (.split 5 9 l47 (.split 5 10 l396 (.split 5 11 l452 (.split 5 12 d1136 (.dead 5)))))))))))
noncomputable def d1138 : Cert := (.split 3 0 l469 (.split 3 1 d1059 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 d1072 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 (.leaf [2,3,9] [4,5,0,7,1] 0 2) (.split 3 10 l474 (.split 3 12 d1137 (.dead 3)))))))))))
noncomputable def d1157 : Cert := (.split 3 0 l469 (.split 3 1 l263 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 (.leaf [2,3,6,1] [4,5,0,8,10] 0 0) (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 (.leaf [2,3,9] [4,5,0,8,10] 0 0) (.split 3 10 l474 (.split 3 12 (.leaf [2,3,12,6,1] [4,5,0,8,10] 0 0) (.dead 3)))))))))))
noncomputable def d1160 : Cert := (.split 8 0 l149 (.split 8 3 l76 (.split 8 4 l150 (.split 8 5 l77 (.split 8 6 l151 (.split 8 7 l152 (.split 8 9 (.leaf [2,10,1] [4,5,0,8,9,3] 0 0) (.split 8 10 d1157 (.split 8 11 l78 (.split 8 12 l154 (.dead 8)))))))))))
noncomputable def d1174 : Cert := (.split 8 0 l172 (.split 8 3 l173 (.split 8 4 l174 (.split 8 5 l175 (.split 8 6 l388 (.split 8 7 l176 (.split 8 9 (.leaf [2,10,6,1] [4,5,0,8,9,3] 0 0) (.split 8 10 l371 (.split 8 11 l178 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1190 : Cert := (.split 3 0 l469 (.split 3 1 l393 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 l394 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 l395 (.split 3 10 l474 (.split 3 12 l396 (.dead 3)))))))))))
noncomputable def d1193 : Cert := (.split 5 1 l64 (.split 5 2 d1174 (.split 5 3 l381 (.split 5 4 l90 (.split 5 7 l382 (.split 5 8 l383 (.split 5 9 l167 (.split 5 10 d1190 (.split 5 11 l384 (.split 5 12 l108 (.dead 5)))))))))))
noncomputable def d1208 : Cert := (.split 5 1 l65 (.split 5 2 l423 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l403 (.split 5 8 l404 (.split 5 9 l193 (.split 5 10 l424 (.split 5 11 l405 (.split 5 12 l425 (.dead 5)))))))))))
noncomputable def d1221 : Cert := (.split 8 0 l123 (.split 8 3 l124 (.split 8 4 l125 (.split 8 5 l126 (.split 8 6 l388 (.split 8 7 l127 (.split 8 9 l533 (.split 8 10 l371 (.split 8 11 l129 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1237 : Cert := (.split 3 0 l469 (.split 3 1 l393 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 l394 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 l395 (.split 3 10 l474 (.split 3 12 l396 (.dead 3)))))))))))
noncomputable def d1270 : Cert := (.split 12 0 l514 (.split 12 1 l462 (.split 12 2 l198 (.split 12 3 l540 (.split 12 4 l28 (.split 12 7 l199 (.split 12 8 l200 (.split 12 9 l201 (.split 12 10 l29 (.split 12 11 (.leaf [2,10,12,11] [4,5,6,1,3] 2 0) (.dead 12)))))))))))
noncomputable def d1277 : Cert := (.split 6 2 l194 (.split 6 3 l539 (.split 6 4 l12 (.split 6 5 d1270 (.split 6 7 l195 (.split 6 8 l196 (.split 6 9 l197 (.split 6 10 l13 (.split 6 11 (.leaf [2,10,12,6,11] [4,5,0,7,1,3] 2 0) (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d1278 : Cert := (.split 11 0 l109 (.split 11 1 l110 (.split 11 2 (.leaf [2,3,11] [4,5,12] 0 1) (.split 11 3 l535 (.split 11 6 l111 (.split 11 7 (.leaf [2,3,11,7] [4,5,12] 0 1) (.split 11 8 (.leaf [2,3,11,8] [4,5,12] 0 1) (.split 11 9 l204 (.split 11 10 (.leaf [2,3,11,10] [4,5,12] 1 1) (.split 11 12 d1277 (.dead 11)))))))))))
noncomputable def d1279 : Cert := (.split 3 0 l469 (.split 3 1 l99 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 l100 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 (.leaf [2,3,9] [4,5,12] 0 1) (.split 3 10 l474 (.split 3 12 d1278 (.dead 3)))))))))))
noncomputable def d1280 : Cert := (.split 5 1 l65 (.split 5 2 d1221 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l403 (.split 5 8 l404 (.split 5 9 l193 (.split 5 10 d1237 (.split 5 11 l405 (.split 5 12 d1279 (.dead 5)))))))))))
noncomputable def d1288 : Cert := (.split 4 0 d1208 (.split 4 1 l229 (.split 4 2 d1280 (.split 4 3 l187 (.split 4 6 l230 (.split 4 7 l231 (.split 4 8 l232 (.split 4 9 l191 (.split 4 10 l11 (.split 4 11 l192 (.dead 4)))))))))))
noncomputable def d1289 : Cert := (.split 10 0 l22 (.split 10 1 d1160 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 d1193 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l143 (.split 10 11 l27 (.split 10 12 d1288 (.dead 10)))))))))))
noncomputable def d1303 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1312 : Cert := (.split 8 0 l257 (.split 8 3 d1303 (.split 8 4 l258 (.split 8 5 l259 (.split 8 6 l260 (.split 8 7 l261 (.split 8 9 l483 (.split 8 10 l263 (.split 8 11 l264 (.split 8 12 l265 (.dead 8)))))))))))
noncomputable def d1327 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1336 : Cert := (.split 8 0 l286 (.split 8 3 d1327 (.split 8 4 l287 (.split 8 5 l288 (.split 8 6 l388 (.split 8 7 l289 (.split 8 9 l496 (.split 8 10 l371 (.split 8 11 l292 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1347 : Cert := (.split 10 0 l22 (.split 10 1 l362 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l381 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 l402 (.dead 10)))))))))))
noncomputable def d1355 : Cert := (.split 5 1 l490 (.split 5 2 d1336 (.split 5 3 d1347 (.split 5 4 l87 (.split 5 7 (.leaf [2,3,6,0,8] [4,5,7,1] 0 1) (.split 5 8 (.leaf [2,3,6,0,7] [4,5,8,1] 0 1) (.split 5 9 l551 (.split 5 10 l394 (.split 5 11 l437 (.split 5 12 l100 (.dead 5)))))))))))
noncomputable def d1398 : Cert := (.split 8 0 l319 (.split 8 3 l124 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l533 (.split 8 10 l375 (.split 8 11 l325 (.split 8 12 l465 (.dead 8)))))))))))
noncomputable def d1407 : Cert := (.split 5 1 l507 (.split 5 2 d1398 (.split 5 3 l402 (.split 5 4 l94 (.split 5 7 (.leaf [2,3,12,6,0,8] [4,5,7,1] 0 1) (.split 5 8 (.leaf [2,3,12,6,0,7] [4,5,8,1] 0 1) (.split 5 9 l559 (.split 5 10 l399 (.split 5 11 l452 (.split 5 12 l111 (.dead 5)))))))))))
noncomputable def d1413 : Cert := (.split 11 0 l213 (.split 11 1 l460 (.split 11 2 l543 (.split 11 3 l544 (.split 11 6 d1407 (.split 11 7 l545 (.split 11 8 l546 (.split 11 9 l461 (.split 11 10 l547 (.split 11 12 l569 (.dead 11)))))))))))
noncomputable def d1421 : Cert := (.split 4 0 l568 (.split 4 1 l502 (.split 4 2 d1413 (.split 4 3 l187 (.split 4 6 l503 (.split 4 7 l504 (.split 4 8 l505 (.split 4 9 l506 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d1422 : Cert := (.split 10 0 l22 (.split 10 1 l81 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l185 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 d1421 (.dead 10)))))))))))
noncomputable def d1423 : Cert := (.split 12 0 l514 (.split 12 1 l462 (.split 12 2 (.leaf [2,3,12] [4,5,6,1] 0 1) (.split 12 3 l540 (.split 12 4 l28 (.split 12 7 (.leaf [2,3,12,7] [4,5,6,1] 0 1) (.split 12 8 (.leaf [2,3,12,8] [4,5,6,1] 0 1) (.split 12 9 (.leaf [2,3,12,9] [4,5,6,1] 0 1) (.split 12 10 l29 (.split 12 11 d1422 (.dead 12)))))))))))
noncomputable def d1440 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l212 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1449 : Cert := (.split 8 0 l319 (.split 8 3 d1440 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 (.leaf [2,3,11,1] [4,5,0,8,6] 0 2) (.split 8 7 l322 (.split 8 9 (.leaf [2,3,12,6,1] [4,5,0,8,9,11] 0 0) (.split 8 10 l374 (.split 8 11 l325 (.split 8 12 (.leaf [2,3,11,1] [4,5,0,8,12] 0 1) (.dead 8)))))))))))
noncomputable def d1458 : Cert := (.split 11 0 l213 (.split 11 1 d1449 (.split 11 2 l543 (.split 11 3 l544 (.split 11 6 (.leaf [2,3,11,6] [4,5,0,7,1] 2 1) (.split 11 7 l545 (.split 11 8 l546 (.split 11 9 l214 (.split 11 10 l547 (.split 11 12 (.leaf [2,3,11,12,6] [4,5,0,7,1] 2 1) (.dead 11)))))))))))
noncomputable def d1460 : Cert := (.split 6 2 (.leaf [2,3,12,6] [4,5,0,7,1] 0 1) (.split 6 3 l539 (.split 6 4 l12 (.split 6 5 d1423 (.split 6 7 (.leaf [2,3,12,6,7] [4,5,0,8,1] 0 1) (.split 6 8 (.leaf [2,3,12,6,8] [4,5,0,7,1] 0 1) (.split 6 9 (.leaf [2,3,12,6,9] [4,5,0,7,1] 0 1) (.split 6 10 l13 (.split 6 11 d1458 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d1461 : Cert := (.split 3 0 l469 (.split 3 1 d1312 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 d1355 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 (.leaf [2,3,9] [4,5,6,1] 0 1) (.split 3 10 l474 (.split 3 12 d1460 (.dead 3)))))))))))
noncomputable def d1478 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1487 : Cert := (.split 8 0 l257 (.split 8 3 d1478 (.split 8 4 l258 (.split 8 5 l259 (.split 8 6 l260 (.split 8 7 l261 (.split 8 9 l483 (.split 8 10 l263 (.split 8 11 l264 (.split 8 12 l265 (.dead 8)))))))))))
noncomputable def d1502 : Cert := (.split 10 0 l22 (.split 10 1 l76 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l173 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l124 (.dead 10)))))))))))
noncomputable def d1511 : Cert := (.split 8 0 l286 (.split 8 3 d1502 (.split 8 4 l287 (.split 8 5 l288 (.split 8 6 l388 (.split 8 7 l289 (.split 8 9 l496 (.split 8 10 l371 (.split 8 11 l292 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1522 : Cert := (.split 10 0 l22 (.split 10 1 l362 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l381 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 l402 (.dead 10)))))))))))
noncomputable def d1530 : Cert := (.split 5 1 l490 (.split 5 2 d1511 (.split 5 3 d1522 (.split 5 4 l87 (.split 5 7 (.leaf [2,3,6,0,8] [4,5,7,1,11] 0 0) (.split 5 8 (.leaf [2,3,6,0,7] [4,5,8,1,11] 0 0) (.split 5 9 l551 (.split 5 10 l394 (.split 5 11 l437 (.split 5 12 l100 (.dead 5)))))))))))
noncomputable def d1573 : Cert := (.split 8 0 l319 (.split 8 3 l124 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l533 (.split 8 10 l375 (.split 8 11 l325 (.split 8 12 l465 (.dead 8)))))))))))
noncomputable def d1582 : Cert := (.split 5 1 l507 (.split 5 2 d1573 (.split 5 3 l402 (.split 5 4 l94 (.split 5 7 l582 (.split 5 8 l583 (.split 5 9 l559 (.split 5 10 l399 (.split 5 11 l452 (.split 5 12 l111 (.dead 5)))))))))))
noncomputable def d1588 : Cert := (.split 11 0 (.leaf [2,3,11,0,7] [4,5,6] 0 1) (.split 11 1 l460 (.split 11 2 (.leaf [2,3,11] [4,5,6] 0 1) (.split 11 3 (.leaf [2,3,11] [4,5,6] 1 1) (.split 11 6 d1582 (.split 11 7 (.leaf [2,3,11,7] [4,5,6] 0 1) (.split 11 8 (.leaf [2,3,11,8] [4,5,6] 0 1) (.split 11 9 l461 (.split 11 10 (.leaf [2,3,11,10] [4,5,6] 1 1) (.split 11 12 l569 (.dead 11)))))))))))
noncomputable def d1596 : Cert := (.split 4 0 l568 (.split 4 1 l502 (.split 4 2 d1588 (.split 4 3 l187 (.split 4 6 l503 (.split 4 7 l504 (.split 4 8 l505 (.split 4 9 l506 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d1597 : Cert := (.split 10 0 l22 (.split 10 1 l81 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l185 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 d1596 (.dead 10)))))))))))
noncomputable def d1598 : Cert := (.split 12 0 l514 (.split 12 1 l462 (.split 12 2 l327 (.split 12 3 l540 (.split 12 4 l28 (.split 12 7 l329 (.split 12 8 l330 (.split 12 9 l331 (.split 12 10 l29 (.split 12 11 d1597 (.dead 12)))))))))))
noncomputable def d1636 : Cert := (.split 8 0 l319 (.split 8 3 l124 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l533 (.split 8 10 l371 (.split 8 11 l325 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1654 : Cert := (.split 11 0 l593 (.split 11 1 l110 (.split 11 2 l594 (.split 11 3 l535 (.split 11 6 l595 (.split 11 7 l596 (.split 11 8 l597 (.split 11 9 l204 (.split 11 10 l598 (.split 11 12 l599 (.dead 11)))))))))))
noncomputable def d1655 : Cert := (.split 5 1 l507 (.split 5 2 d1636 (.split 5 3 l402 (.split 5 4 l91 (.split 5 7 l582 (.split 5 8 l583 (.split 5 9 l559 (.split 5 10 l396 (.split 5 11 l452 (.split 5 12 d1654 (.dead 5)))))))))))
noncomputable def d1673 : Cert := (.split 8 0 l319 (.split 8 3 l269 (.split 8 4 l320 (.split 8 5 l321 (.split 8 6 l388 (.split 8 7 l322 (.split 8 9 l533 (.split 8 10 l371 (.split 8 11 l325 (.split 8 12 l412 (.dead 8)))))))))))
noncomputable def d1691 : Cert := (.split 11 0 l593 (.split 11 1 l110 (.split 11 2 l594 (.split 11 3 l535 (.split 11 6 l595 (.split 11 7 l596 (.split 11 8 l597 (.split 11 9 l204 (.split 11 10 l598 (.split 11 12 l599 (.dead 11)))))))))))
noncomputable def d1692 : Cert := (.split 5 1 l507 (.split 5 2 d1673 (.split 5 3 l446 (.split 5 4 l91 (.split 5 7 l582 (.split 5 8 l583 (.split 5 9 l559 (.split 5 10 l396 (.split 5 11 l452 (.split 5 12 d1691 (.dead 5)))))))))))
noncomputable def d1693 : Cert := (.split 2 0 l6 (.split 2 1 l466 (.split 2 4 d1655 (.split 2 5 l7 (.split 2 6 l463 (.split 2 7 l8 (.split 2 8 l9 (.split 2 9 l242 (.split 2 11 l10 (.split 2 12 d1692 (.dead 2)))))))))))
noncomputable def d1701 : Cert := (.split 4 0 l427 (.split 4 1 l502 (.split 4 2 d1693 (.split 4 3 l187 (.split 4 6 l503 (.split 4 7 l504 (.split 4 8 l505 (.split 4 9 l506 (.split 4 10 l11 (.split 4 11 l312 (.dead 4)))))))))))
noncomputable def d1702 : Cert := (.split 10 0 l22 (.split 10 1 l81 (.split 10 2 l23 (.split 10 5 l24 (.split 10 6 l185 (.split 10 7 l25 (.split 10 8 l26 (.split 10 9 l246 (.split 10 11 l27 (.split 10 12 d1701 (.dead 10)))))))))))
noncomputable def d1703 : Cert := (.split 12 0 l514 (.split 12 1 l468 (.split 12 2 l327 (.split 12 3 l540 (.split 12 4 l28 (.split 12 7 l329 (.split 12 8 l330 (.split 12 9 l331 (.split 12 10 l29 (.split 12 11 d1702 (.dead 12)))))))))))
noncomputable def d1705 : Cert := (.split 6 2 (.leaf [2,3,12,6] [4,5,0,7,1,11] 0 0) (.split 6 3 l539 (.split 6 4 l12 (.split 6 5 d1598 (.split 6 7 (.leaf [2,3,12,6,7] [4,5,0,8,1,11] 0 0) (.split 6 8 (.leaf [2,3,12,6,8] [4,5,0,7,1,11] 0 0) (.split 6 9 l318 (.split 6 10 l13 (.split 6 11 d1703 (.split 6 12 l14 (.dead 6)))))))))))
noncomputable def d1706 : Cert := (.split 3 0 l469 (.split 3 1 d1487 (.split 3 2 l470 (.split 3 5 l471 (.split 3 6 d1530 (.split 3 7 l472 (.split 3 8 l473 (.split 3 9 l245 (.split 3 10 l474 (.split 3 12 d1705 (.dead 3)))))))))))
noncomputable def d1708 : Cert := (.split 1 0 d1138 (.split 1 3 d1289 (.split 1 4 l0 (.split 1 5 d1461 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 10 l4 (.split 1 11 d1706 (.split 1 12 l5 (.dead 1)))))))))))
noncomputable def d1710 : Cert := (.split 9 0 d400 (.split 9 1 (.leaf [2,3,11,5,0,7] [4,12,6,1,9] 0 3) (.split 9 4 (.leaf [2,3,11,5,0,7] [4,12,6,1,9] 0 0) (.split 9 5 d1023 (.split 9 6 (.leaf [2,3,11,5,0,7] [4,12,6,1,9] 0 2) (.split 9 7 (.leaf [2,3,11,5,0,8] [4,12,6,1,9,7] 0 3) (.split 9 8 (.leaf [2,3,11,5,0,7] [4,12,6,1,9,8] 0 3) (.split 9 10 (.leaf [2,3,11,5,0,7] [4,12,6,1,9,10] 0 0) (.split 9 11 d1708 (.split 9 12 (.leaf [2,3,11,5,0,7] [4,12,6,1,9] 0 1) (.dead 9)))))))))))
noncomputable def cert : Cert := d1710

set_option maxRecDepth 100000 in
theorem ok : chkTop 13 NN 2 4 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29843_aux

theorem PEqualNP.Outside.L_lib_29843 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29843_aux.sound 13 PEqualNP.Outside.L_lib_29843_aux.NN 2 4 PEqualNP.Outside.L_lib_29843_aux.arcs PEqualNP.Outside.L_lib_29843_aux.cert (by decide) PEqualNP.Outside.L_lib_29843_aux.ok
