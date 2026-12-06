import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29797_aux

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

def NN : List (List ℕ) := [[1, 9], [2, 3], [5, 6], [2, 11], [0, 1], [6, 7], [7, 12], [8, 13], [0, 4], [1, 10], [1, 2], [2, 5], [7, 8], [0, 8]]

def arcs : List ℕ := [1,9,34,35,69,70,98,107,128,129,166,167,199,204,232,237,256,260,289,298,321,322,354,357,391,392,416,424]

noncomputable def l0 : Cert := (.leaf [3,11,5,7,13,0] [4,1,2,6,12,8] 0 0)
noncomputable def l1 : Cert := (.leaf [3,11,5,7,13,0] [4,1,2,6,12,8] 2 0)
noncomputable def l2 : Cert := (.leaf [3,11,5,7,13,0] [4,1,2,6,12,8] 3 0)
noncomputable def l3 : Cert := (.leaf [3,11,5,7,13,0] [4,1,2,6,12,8] 1 0)
noncomputable def l4 : Cert := (.leaf [3,11,5,7,13,0] [4,1,2,6,12,8] 4 0)
noncomputable def l5 : Cert := (.leaf [3,2,5,7,8,0,9,10] [4,1] 1 0)
noncomputable def l6 : Cert := (.leaf [3,2,5,7,13,0,9,10] [4,1,6,12,8] 1 0)
noncomputable def l7 : Cert := (.leaf [3,2,5,7,13,0,9,10] [4,1,8] 1 0)
noncomputable def l8 : Cert := (.leaf [3,2,5,7,13,0,9,10] [4,1,12,8] 1 0)
noncomputable def l9 : Cert := (.leaf [3,1] [4,0,9,10,2,5,7,8] 0 1)
noncomputable def l10 : Cert := (.leaf [3,11,5,7,13,0,1] [4,2,6,12,8] 0 0)
noncomputable def l11 : Cert := (.leaf [3,2,5,7,13,0,1] [4,6,12,8] 1 0)
noncomputable def l12 : Cert := (.leaf [3,2,5,7,13,0,1] [4,8] 1 0)
noncomputable def l13 : Cert := (.leaf [3,11,5,7,13,0,1] [4,9,10,2,6,12,8] 0 0)
noncomputable def l14 : Cert := (.leaf [3,11,5,7,13,0,1] [4,10,2,6,12,8] 0 0)
noncomputable def l15 : Cert := (.leaf [3,2,5,7,13,0,1] [4,12,8] 1 0)
noncomputable def l16 : Cert := (.leaf [3,11,5,1] [4,0,9,10,2,6,7,8] 0 1)
noncomputable def l17 : Cert := (.leaf [3,11,5] [4,1,2,6,7,8] 0 0)
noncomputable def l18 : Cert := (.leaf [3,11,5] [4,1,2,6,7,8] 1 0)
noncomputable def l19 : Cert := (.leaf [3,11,5,7,1] [4,0,9,10,2,6,12,8] 0 1)
noncomputable def l20 : Cert := (.leaf [3,11,5,7] [4,1,2,6,12,8] 0 0)
noncomputable def l21 : Cert := (.leaf [3,11,5,7] [4,1,2,6,12,8] 2 0)
noncomputable def l22 : Cert := (.leaf [3,11,5,7] [4,1,2,6,12,8] 1 0)
noncomputable def l23 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 5 0)
noncomputable def l24 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 0 0)
noncomputable def l25 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 2 0)
noncomputable def l26 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 3 0)
noncomputable def l27 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 1 0)
noncomputable def l28 : Cert := (.leaf [3,11,5,7,13,0,9] [4,1,2,6,12,8] 4 0)
noncomputable def l36 : Cert := (.leaf [3,11,1] [4,0,9,10,2,5,7,8] 0 1)
noncomputable def l37 : Cert := (.leaf [3,11] [4,1,2,5,7,8] 0 0)
noncomputable def l38 : Cert := (.leaf [3,11,5,7,13,1] [4,0,9,10,2,6,12,8] 0 1)
noncomputable def l39 : Cert := (.leaf [3,11,5,7,13] [4,1,2,6,12,8] 0 0)
noncomputable def l40 : Cert := (.leaf [3,11,5,7,13] [4,1,2,6,12,8] 2 0)
noncomputable def l41 : Cert := (.leaf [3,11,5,7,13] [4,1,2,6,12,8] 3 0)
noncomputable def l42 : Cert := (.leaf [3,11,5,7,13] [4,1,2,6,12,8] 1 0)
noncomputable def l73 : Cert := (.leaf [3,2,5,7,8,9,1] [4,0] 1 0)
noncomputable def l74 : Cert := (.leaf [3,2,5,7,8,9,1] [4,0,10] 1 0)
noncomputable def l75 : Cert := (.leaf [3,2,5,7,8,9,10] [4,0,1] 1 1)
noncomputable def l80 : Cert := (.leaf [3,2,5,7,8,0] [4,1,9] 1 1)
noncomputable def l81 : Cert := (.leaf [3,2,6,7,8,0] [4,1,9] 2 1)
noncomputable def l82 : Cert := (.leaf [3,2,5,7,8,0] [4,1,9] 4 1)
noncomputable def l83 : Cert := (.leaf [3,2,6,12,8,0] [4,1,9] 3 1)
noncomputable def l90 : Cert := (.leaf [3,2,5,7,8,0] [4,1,10] 1 1)
noncomputable def l91 : Cert := (.leaf [3,2,6,7,8,0] [4,1,10] 2 1)
noncomputable def l92 : Cert := (.leaf [3,2,5,7,8,0] [4,1,10] 4 1)
noncomputable def l93 : Cert := (.leaf [3,2,6,12,8,0] [4,1,10] 3 1)
noncomputable def l99 : Cert := (.leaf [3,2,5,7,8,10] [4,0,1] 1 1)
noncomputable def l102 : Cert := (.leaf [3,2,5,7,8,10] [4,1,9] 1 1)
noncomputable def l105 : Cert := (.leaf [3,2,5,7,8,10] [4,0,9] 1 0)
noncomputable def l106 : Cert := (.leaf [3,2,5,7,8,0,9] [4,1,10] 1 1)
noncomputable def l107 : Cert := (.leaf [3,2,6,7,8,0,9] [4,1,10] 2 1)
noncomputable def l108 : Cert := (.leaf [3,2,5,7,8,0,9] [4,1,10] 4 1)
noncomputable def l109 : Cert := (.leaf [3,2,6,12,8,0,9] [4,1,10] 3 1)
noncomputable def l159 : Cert := (.leaf [3,2,5,7,8] [4,0,1] 1 1)
noncomputable def l160 : Cert := (.leaf [3,2,5,7,8] [4,1,9] 1 1)
noncomputable def l161 : Cert := (.leaf [3,2,5,7,8] [4,1,10] 1 1)
noncomputable def l167 : Cert := (.leaf [3,2,5,7,8] [4,0,9] 1 0)
noncomputable def l370 : Cert := (.leaf [3,2,5,7] [4,0,9,10,8] 1 1)
noncomputable def l371 : Cert := (.leaf [3,2,6,7] [4,0,9,10,8] 2 1)
noncomputable def l372 : Cert := (.leaf [3,2,5,7,12] [4,0,9,10,8] 3 1)
noncomputable def l373 : Cert := (.leaf [3,2,6,12,1] [4,0,9,10,8] 1 1)
noncomputable def l374 : Cert := (.leaf [3,2,6,12] [4,0,9,10,8] 1 1)
noncomputable def l375 : Cert := (.leaf [3,2,6,12] [4,0,9,10,8] 0 1)
noncomputable def l376 : Cert := (.leaf [3,11,5,7,8,0,9,10] [4,1,2,6,12] 4 0)
noncomputable def l377 : Cert := (.leaf [3,2,5,6,12] [4,0,9,10,8] 2 1)
noncomputable def l378 : Cert := (.leaf [3,2,6,12] [4,0,9,10,8] 2 1)
noncomputable def l379 : Cert := (.leaf [3,2,6,12,11] [4,0,9,10,8] 1 1)
noncomputable def l383 : Cert := (.leaf [3,2,6,12,8,0,9,10] [4,1,5,7,13] 1 0)
noncomputable def l384 : Cert := (.leaf [3,2,6,12,8,0,9,10] [4,1,7,13] 1 0)
noncomputable def l385 : Cert := (.leaf [3,2,6,12,8,0,9,10] [4,1,11,5,7,13] 1 0)
noncomputable def l386 : Cert := (.leaf [3,2,5,7,8,0,9,10] [4,1,13] 1 0)
noncomputable def l405 : Cert := (.leaf [3,11,0,9,10,8] [4,1,2,5,7,13] 2 0)
noncomputable def l406 : Cert := (.leaf [3,11,6,12,8,0,9,10] [4,1,2,5,7,13] 4 0)
noncomputable def l407 : Cert := (.leaf [3,11,8,0,9,10] [4,1,2,5,7,13] 2 0)
noncomputable def l408 : Cert := (.leaf [3,11,9,10,8,0] [4,1,2,5,7,13] 2 0)
noncomputable def l409 : Cert := (.leaf [3,11,10,8,0,9] [4,1,2,5,7,13] 2 0)
noncomputable def l410 : Cert := (.leaf [3,11,12,8,0,9,10] [4,1,2,5,7,13] 3 0)
noncomputable def l411 : Cert := (.leaf [3,11,5,7,8,0,9,10] [4,1,2,6,12,13] 4 0)
noncomputable def l416 : Cert := (.leaf [3,2,6,9,10] [4,0,1] 1 1)
noncomputable def l418 : Cert := (.leaf [3,2,5,7,9,10] [4,0,1] 1 1)
noncomputable def l419 : Cert := (.leaf [3,2,5,7,10] [4,0,1] 1 1)
noncomputable def l420 : Cert := (.leaf [3,2,5,7,8] [4,0,1] 0 1)
noncomputable def l421 : Cert := (.leaf [3,2,5,7,8] [4,0,1] 2 1)
noncomputable def l422 : Cert := (.leaf [3,2,6,7,8] [4,0,1] 2 1)
noncomputable def l423 : Cert := (.leaf [3,2,5,7,8] [4,0,1] 3 1)
noncomputable def l424 : Cert := (.leaf [3,11,5,7,8] [4,0,1] 1 1)
noncomputable def l425 : Cert := (.leaf [3,2,6,12,8] [4,0,1] 3 1)
noncomputable def l426 : Cert := (.leaf [3,2,5,7,8,13] [4,0,1] 4 1)
noncomputable def l427 : Cert := (.leaf [3,2,6,12,9,10] [4,0,1] 1 1)
noncomputable def l428 : Cert := (.leaf [3,2,6,12,10] [4,0,1] 1 1)
noncomputable def l429 : Cert := (.leaf [3,2,5,7,8,1] [4,0] 1 0)
noncomputable def l430 : Cert := (.leaf [3,11,5,7,8,1] [4,0,9,10,2,6] 0 1)
noncomputable def l431 : Cert := (.leaf [3,2,5,7,8,1] [4,0,9] 1 0)
noncomputable def l432 : Cert := (.leaf [3,11,5,7,8,1] [4,0,9,10,2,6,12] 0 1)
noncomputable def l433 : Cert := (.leaf [3,2,5,7,8,0,10] [4,1,9] 1 1)
noncomputable def l434 : Cert := (.leaf [3,2,5,7,8] [4,1,9] 0 1)
noncomputable def l435 : Cert := (.leaf [3,2,5,7,8] [4,1,9] 2 1)
noncomputable def l436 : Cert := (.leaf [3,2,6,7,8] [4,1,9] 2 1)
noncomputable def l437 : Cert := (.leaf [3,2,5,7,8] [4,1,9] 3 1)
noncomputable def l438 : Cert := (.leaf [3,11,5,7,8] [4,1,9] 1 1)
noncomputable def l439 : Cert := (.leaf [3,2,6,12,8] [4,1,9] 3 1)
noncomputable def l440 : Cert := (.leaf [3,2,5,7,8,13] [4,1,9] 4 1)
noncomputable def l444 : Cert := (.leaf [3,2,5,7,8] [4,1,10] 0 1)
noncomputable def l445 : Cert := (.leaf [3,2,5,7,8] [4,1,10] 2 1)
noncomputable def l446 : Cert := (.leaf [3,2,6,7,8] [4,1,10] 2 1)
noncomputable def l447 : Cert := (.leaf [3,2,5,7,8] [4,1,10] 3 1)
noncomputable def l448 : Cert := (.leaf [3,11,5,7,8] [4,1,10] 1 1)
noncomputable def l449 : Cert := (.leaf [3,2,6,12,8] [4,1,10] 3 1)
noncomputable def l450 : Cert := (.leaf [3,2,5,7,8,13] [4,1,10] 4 1)
noncomputable def l452 : Cert := (.leaf [3,2,5,7,10] [4,0,9] 1 0)
noncomputable def l453 : Cert := (.leaf [3,2,6,12,10] [4,0,9] 1 0)
noncomputable def l456 : Cert := (.leaf [3,11,5,7,8,9,10] [4,0,1,2,6,12] 4 1)
noncomputable def l459 : Cert := (.leaf [3,2,5,7,9,1] [4,0,10,8] 1 1)
noncomputable def l460 : Cert := (.leaf [3,2,6,12,9,1] [4,0,10,8] 1 1)
noncomputable def l462 : Cert := (.leaf [3,11,5,13,0,9,10,8] [4,1,2,6,7] 4 0)
noncomputable def l464 : Cert := (.leaf [3,11,5,13,8,1] [4,0,9,10,2,6,7] 0 1)
noncomputable def l465 : Cert := (.leaf [3,11,5,13,8,9,10] [4,0,1,2,6,7] 4 1)
noncomputable def l496 : Cert := (.leaf [3,2,5,7] [4,0,9,10,12,8] 1 1)
noncomputable def l497 : Cert := (.leaf [3,2,6,7] [4,0,9,10,12,8] 2 1)
noncomputable def l500 : Cert := (.leaf [3,2,6,0,9,10] [4,1,5,7,8] 1 0)
noncomputable def l501 : Cert := (.leaf [3,2,6,0,9,10] [4,1,7,8] 1 0)
noncomputable def l502 : Cert := (.leaf [3,2,6,0,9,10] [4,1,11,5,7,8] 1 0)
noncomputable def l503 : Cert := (.leaf [3,2,6,0,9,10] [4,1,13,8] 1 0)
noncomputable def l508 : Cert := (.leaf [3,11,5,7,9,10,12] [4,0,1,2,6] 3 1)
noncomputable def l509 : Cert := (.leaf [3,11,5,7,10,12] [4,0,1,2,6] 3 1)
noncomputable def l510 : Cert := (.leaf [3,11,5,7,12] [4,0,1,2,6] 3 1)
noncomputable def l511 : Cert := (.leaf [3,11,5,7,8] [4,0,1,2,6] 0 1)
noncomputable def l512 : Cert := (.leaf [3,11,5,7,8] [4,0,1,2,6] 2 1)
noncomputable def l513 : Cert := (.leaf [3,11,5,7,8] [4,0,1,2,6] 3 1)
noncomputable def l514 : Cert := (.leaf [3,11,5,7,8,9,10,12] [4,0,1,2,6] 3 1)
noncomputable def l515 : Cert := (.leaf [3,11,5,7,8,10,12] [4,0,1,2,6] 3 1)
noncomputable def l516 : Cert := (.leaf [3,11,5,7,8] [4,0,1,2,6] 1 1)
noncomputable def l517 : Cert := (.leaf [3,11,5,7,8,12] [4,0,1,2,6] 3 1)
noncomputable def l518 : Cert := (.leaf [3,11,5,7,8,13] [4,0,1,2,6] 4 1)
noncomputable def l580 : Cert := (.leaf [3,2,6,9,10] [4,1,5,7,8] 1 0)
noncomputable def l581 : Cert := (.leaf [3,2,6,9,10] [4,1,7,8] 1 0)
noncomputable def l582 : Cert := (.leaf [3,2,6,9,10] [4,1,11,5,7,8] 1 0)
noncomputable def l583 : Cert := (.leaf [3,2,6,9,10] [4,0,1,13] 1 1)
noncomputable def d25 : Cert := (.split 0 2 l80 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l81 (.split 0 7 l2 (.split 0 8 l82 (.split 0 10 l74 (.split 0 11 l3 (.split 0 12 l83 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d37 : Cert := (.split 0 2 l90 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l91 (.split 0 7 l2 (.split 0 8 l92 (.split 0 10 l74 (.split 0 11 l3 (.split 0 12 l93 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d41 : Cert := (.split 1 0 l75 (.split 1 4 l5 (.split 1 5 (.leaf [3,2,6,12,8,9,10] [4,0,1,5,7,13] 1 1) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,6,12,8,9,10] [4,0,1,7,13] 1 1) (.split 1 8 l7 (.split 1 9 d25 (.split 1 10 d37 (.split 1 11 (.leaf [3,2,6,12,8,9,10] [4,0,1,11,5,7,13] 1 1) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,5,7,8,9,10] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d60 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 l105 (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 l108 (.split 9 11 l27 (.split 9 12 l109 (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d64 : Cert := (.split 1 0 l99 (.split 1 4 l5 (.split 1 5 (.leaf [3,2,6,12,8,10] [4,0,1,5,7,13] 1 1) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,6,12,8,10] [4,0,1,7,13] 1 1) (.split 1 8 l7 (.split 1 9 l102 (.split 1 10 d60 (.split 1 11 (.leaf [3,2,6,12,8,10] [4,0,1,11,5,7,13] 1 1) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,5,7,8,10] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d68 : Cert := (.split 8 1 (.leaf [3,2,5,7,8,1] [4,0,9,10] 1 0) (.split 8 2 (.leaf [3,2,5,7,8] [4,0,9,10] 1 0) (.split 8 3 (.leaf [3,2,5,7,8] [4,0,9,10] 0 0) (.split 8 5 (.leaf [3,2,5,7,8] [4,0,9,10] 2 0) (.split 8 6 (.leaf [3,2,6,7,8] [4,0,9,10] 2 0) (.split 8 7 (.leaf [3,2,5,7,8] [4,0,9,10] 3 0) (.split 8 9 d41 (.split 8 10 d64 (.split 8 11 (.leaf [3,11,5,7,8] [4,0,9,10] 1 0) (.split 8 12 (.leaf [3,2,6,12,8] [4,0,9,10] 3 0) (.split 8 13 (.leaf [3,2,5,7,8,13] [4,0,9,10] 4 0) (.dead 8))))))))))))
noncomputable def d83 : Cert := (.split 1 0 l159 (.split 1 4 l5 (.split 1 5 (.leaf [3,2,0,9,10] [4,1,5,7,8] 1 0) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,0,9,10] [4,1,7,8] 1 0) (.split 1 8 l7 (.split 1 9 l160 (.split 1 10 l161 (.split 1 11 (.leaf [3,2,0,9,10] [4,1,11,5,7,8] 1 0) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,0,9,10] [4,1,13,8] 1 0) (.dead 1))))))))))))
noncomputable def d93 : Cert := (.split 8 1 (.leaf [3,11,5,7,8,1] [4,0,9,10,2] 0 1) (.split 8 2 d83 (.split 8 3 (.leaf [3,11,5,7,8] [4,0,1,2] 0 1) (.split 8 5 (.leaf [3,11,5,7,8] [4,0,1,2] 2 1) (.split 8 6 (.leaf [3,11,5,6,7,8] [4,0,1,2] 3 1) (.split 8 7 (.leaf [3,11,5,7,8] [4,0,1,2] 3 1) (.split 8 9 (.leaf [3,11,5,6,7,8,9,10] [4,0,1,2] 3 1) (.split 8 10 (.leaf [3,11,5,6,7,8,10] [4,0,1,2] 3 1) (.split 8 11 (.leaf [3,11,5,7,8] [4,0,1,2] 1 1) (.split 8 12 (.leaf [3,11,5,6,12,8] [4,0,1,2] 4 1) (.split 8 13 (.leaf [3,11,5,7,8,13] [4,0,1,2] 4 1) (.dead 8))))))))))))
noncomputable def d103 : Cert := (.split 4 2 l10 (.split 4 3 d93 (.split 4 5 (.leaf [3,2,0,1] [4,5,7,8] 1 0) (.split 4 6 l11 (.split 4 7 (.leaf [3,2,0,1] [4,7,8] 1 0) (.split 4 8 l12 (.split 4 9 l13 (.split 4 10 l14 (.split 4 11 (.leaf [3,2,0,1] [4,11,5,7,8] 1 0) (.split 4 12 l15 (.split 4 13 (.leaf [3,2,0,1] [4,13,8] 1 0) (.dead 4))))))))))))
noncomputable def d120 : Cert := (.split 1 0 (.leaf [3,2,6,12] [4,0,1] 1 1) (.split 1 4 l5 (.split 1 5 (.leaf [3,2,7,13,0,9,10] [4,1,5,6,12,8] 1 0) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,6,12] [4,1,7,8] 1 0) (.split 1 8 l7 (.split 1 9 (.leaf [3,2,6,12] [4,1,9] 1 1) (.split 1 10 (.leaf [3,2,6,12] [4,1,10] 1 1) (.split 1 11 (.leaf [3,2,7,13,0,9,10] [4,1,11,5,6,12,8] 1 0) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,6,12] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d133 : Cert := (.split 8 1 (.leaf [3,11,5,6,12,8,1] [4,0,9,10,2,7,13] 0 1) (.split 8 2 (.leaf [3,2,5,7,8] [4,0,9,10,6,12] 1 0) (.split 8 3 (.leaf [3,11,5,6,12,8] [4,0,1,2,7,13] 0 1) (.split 8 5 (.leaf [3,11,5,6,12,8] [4,0,1,2,7,13] 2 1) (.split 8 6 (.leaf [3,11,5,6,12,8] [4,0,1,2,7,13] 3 1) (.split 8 7 (.leaf [3,2,7,8] [4,0,9,10,6,12] 2 0) (.split 8 9 (.leaf [3,11,5,6,12,8,9,10] [4,0,1,2,7,13] 3 1) (.split 8 10 (.leaf [3,11,5,6,12,8,10] [4,0,1,2,7,13] 3 1) (.split 8 11 (.leaf [3,11,5,6,12,8] [4,0,1,2,7,13] 1 1) (.split 8 12 (.leaf [3,11,5,6,12,8] [4,0,1,2,7,13] 4 1) (.split 8 13 (.leaf [3,2,7,8,13] [4,0,9,10,6,12] 3 0) (.dead 8))))))))))))
noncomputable def d140 : Cert := (.split 12 0 (.leaf [3,11,5,6,12,0,9,10] [4,1,2,7,8] 3 0) (.split 12 1 (.leaf [3,11,5,6,12,1] [4,0,9,10,2,7,8] 0 1) (.split 12 2 d120 (.split 12 3 (.leaf [3,11,5,6,12] [4,1,2,7,8] 0 0) (.split 12 4 d133 (.split 12 5 (.leaf [3,11,5,6,12] [4,1,2,7,8] 2 0) (.split 12 6 (.leaf [3,11,5,6,12] [4,1,2,7,8] 3 0) (.split 12 9 (.leaf [3,11,5,6,12,9,10] [4,1,2,7,8] 3 0) (.split 12 10 (.leaf [3,11,5,6,12,10] [4,1,2,7,8] 3 0) (.split 12 11 (.leaf [3,11,5,6,12] [4,1,2,7,8] 1 0) (.split 12 13 (.leaf [3,11,5,6,12,13,0,9,10] [4,1,2,7,8] 3 0) (.dead 12))))))))))))
noncomputable def d153 : Cert := (.split 1 0 (.leaf [3,2,9,10] [4,0,1] 1 1) (.split 1 4 l5 (.split 1 5 (.leaf [3,2,9,10] [4,1,5,7,8] 1 0) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,9,10] [4,1,7,8] 1 0) (.split 1 8 l7 (.split 1 9 l80 (.split 1 10 l90 (.split 1 11 (.leaf [3,2,9,10] [4,1,11,5,7,8] 1 0) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,9,10] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d164 : Cert := (.split 0 2 d153 (.split 0 3 l0 (.split 0 4 (.leaf [3,2,9,1] [4,0] 1 0) (.split 0 5 l1 (.split 0 6 (.leaf [3,2,9,1] [4,0,6,7,8] 1 1) (.split 0 7 l2 (.split 0 8 (.leaf [3,2,9,1] [4,0,8] 1 1) (.split 0 10 (.leaf [3,2,9,1] [4,0,10,6,7,8] 1 1) (.split 0 11 l3 (.split 0 12 (.leaf [3,2,9,1] [4,0,12,8] 1 1) (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d183 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 (.leaf [3,2,10] [4,0,9] 1 0) (.split 9 5 l25 (.split 9 6 (.leaf [3,2,10] [4,0,9,6,7,8] 1 1) (.split 9 7 l26 (.split 9 8 (.leaf [3,2,10] [4,0,9,8] 1 1) (.split 9 11 l27 (.split 9 12 (.leaf [3,2,10] [4,0,9,12,8] 1 1) (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d187 : Cert := (.split 1 0 (.leaf [3,2,10] [4,0,1] 1 1) (.split 1 4 l5 (.split 1 5 (.leaf [3,2,10] [4,1,5,7,8] 1 0) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,10] [4,1,7,8] 1 0) (.split 1 8 l7 (.split 1 9 (.leaf [3,2,10] [4,1,9] 1 1) (.split 1 10 d183 (.split 1 11 (.leaf [3,2,10] [4,1,11,5,7,8] 1 0) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,10] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d205 : Cert := (.split 8 1 (.leaf [3,11,5,7,8,1] [4,0,9,10,2,13] 0 1) (.split 8 2 (.leaf [3,2,13,8] [4,0,9,10,6,7] 1 0) (.split 8 3 (.leaf [3,11,5,7,8] [4,0,1,2,13] 0 1) (.split 8 5 (.leaf [3,11,5,7,8] [4,0,1,2,13] 2 1) (.split 8 6 (.leaf [3,11,5,6,7,8] [4,0,1,2,13] 3 1) (.split 8 7 (.leaf [3,11,5,7,8] [4,0,1,2,13] 3 1) (.split 8 9 (.leaf [3,11,5,6,7,8,9,10] [4,0,1,2,13] 3 1) (.split 8 10 (.leaf [3,11,5,6,7,8,10] [4,0,1,2,13] 3 1) (.split 8 11 (.leaf [3,11,5,7,8] [4,0,1,2,13] 1 1) (.split 8 12 (.leaf [3,11,5,6,12,8] [4,0,1,2,13] 4 1) (.split 8 13 (.leaf [3,2,13,8] [4,0,9,10,6,7] 2 0) (.dead 8))))))))))))
noncomputable def d212 : Cert := (.split 7 0 (.leaf [3,11,5,6,7,0,9,10] [4,1,2,13,8] 3 0) (.split 7 1 l19 (.split 7 2 (.leaf [3,2,5,7] [4,0,9,10,6,12,8] 1 1) (.split 7 3 l20 (.split 7 4 d205 (.split 7 5 l21 (.split 7 6 (.leaf [3,11,5,6,7] [4,0,1,2,13] 3 1) (.split 7 9 (.leaf [3,11,5,6,7,9,10] [4,0,1,2,13] 3 1) (.split 7 10 (.leaf [3,11,5,6,7,10] [4,0,1,2,13] 3 1) (.split 7 11 l22 (.split 7 12 (.leaf [3,11,5,7,12] [4,0,1,2,13] 3 1) (.dead 7))))))))))))
noncomputable def d213 : Cert := (.split 2 0 d103 (.split 2 1 (.leaf [3,2,1] [4,0,9,10,6,7,8] 1 1) (.split 2 3 (.leaf [3,2] [4,0,9,10,6,7,8] 0 1) (.split 2 4 (.leaf [3,11,5,6,7,8,0,9,10] [4,1,2] 3 0) (.split 2 7 d140 (.split 2 8 (.leaf [3,11,5,6,7,13,0,9,10] [4,1,2,8] 3 0) (.split 2 9 d164 (.split 2 10 d187 (.split 2 11 (.leaf [3,2,11] [4,0,9,10,6,7,8] 1 1) (.split 2 12 (.leaf [3,11,5,6,7,13,0,9,10] [4,1,2,12,8] 3 0) (.split 2 13 d212 (.dead 2))))))))))))
noncomputable def d239 : Cert := (.split 12 0 l432 (.split 12 1 l373 (.split 12 2 l374 (.split 12 3 l375 (.split 12 4 l376 (.split 12 5 l377 (.split 12 6 l378 (.split 12 9 l427 (.split 12 10 l428 (.split 12 11 l379 (.split 12 13 l411 (.dead 12))))))))))))
noncomputable def d250 : Cert := (.split 8 1 d239 (.split 8 2 l159 (.split 8 3 l420 (.split 8 5 l421 (.split 8 6 l422 (.split 8 7 l423 (.split 8 9 l75 (.split 8 10 l99 (.split 8 11 l424 (.split 8 12 l425 (.split 8 13 l426 (.dead 8))))))))))))
noncomputable def d269 : Cert := (.split 8 1 l429 (.split 8 2 l160 (.split 8 3 l434 (.split 8 5 l435 (.split 8 6 l436 (.split 8 7 l437 (.split 8 9 l73 (.split 8 10 l102 (.split 8 11 l438 (.split 8 12 l439 (.split 8 13 l440 (.dead 8))))))))))))
noncomputable def d278 : Cert := (.split 0 2 l80 (.split 0 3 l0 (.split 0 4 d269 (.split 0 5 l1 (.split 0 6 l81 (.split 0 7 l2 (.split 0 8 l82 (.split 0 10 l433 (.split 0 11 l3 (.split 0 12 l83 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d306 : Cert := (.split 12 0 l456 (.split 12 1 l373 (.split 12 2 l374 (.split 12 3 l375 (.split 12 4 l376 (.split 12 5 l377 (.split 12 6 l378 (.split 12 9 l460 (.split 12 10 l453 (.split 12 11 l379 (.split 12 13 l411 (.dead 12))))))))))))
noncomputable def d310 : Cert := (.split 0 2 l90 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l91 (.split 0 7 l2 (.split 0 8 l92 (.split 0 10 d306 (.split 0 11 l3 (.split 0 12 l93 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d315 : Cert := (.split 8 1 l431 (.split 8 2 l167 (.split 8 3 l444 (.split 8 5 l445 (.split 8 6 l446 (.split 8 7 l447 (.split 8 9 d310 (.split 8 10 l105 (.split 8 11 l448 (.split 8 12 l449 (.split 8 13 l450 (.dead 8))))))))))))
noncomputable def d323 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 d315 (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 l108 (.split 9 11 l27 (.split 9 12 l109 (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d327 : Cert := (.split 1 0 d250 (.split 1 4 l5 (.split 1 5 l383 (.split 1 6 l6 (.split 1 7 l384 (.split 1 8 l7 (.split 1 9 d278 (.split 1 10 d323 (.split 1 11 l385 (.split 1 12 l8 (.split 1 13 l386 (.dead 1))))))))))))
noncomputable def d339 : Cert := (.split 12 0 l432 (.split 12 1 l373 (.split 12 2 l374 (.split 12 3 l375 (.split 12 4 l376 (.split 12 5 l377 (.split 12 6 l378 (.split 12 9 l427 (.split 12 10 l428 (.split 12 11 l379 (.split 12 13 l411 (.dead 12))))))))))))
noncomputable def d350 : Cert := (.split 8 1 d339 (.split 8 2 l159 (.split 8 3 l420 (.split 8 5 l421 (.split 8 6 l422 (.split 8 7 l423 (.split 8 9 l75 (.split 8 10 l99 (.split 8 11 l424 (.split 8 12 l425 (.split 8 13 l426 (.dead 8))))))))))))
noncomputable def d369 : Cert := (.split 8 1 l429 (.split 8 2 l160 (.split 8 3 l434 (.split 8 5 l435 (.split 8 6 l436 (.split 8 7 l437 (.split 8 9 l73 (.split 8 10 l102 (.split 8 11 l438 (.split 8 12 l439 (.split 8 13 l440 (.dead 8))))))))))))
noncomputable def d378 : Cert := (.split 0 2 l80 (.split 0 3 l0 (.split 0 4 d369 (.split 0 5 l1 (.split 0 6 l81 (.split 0 7 l2 (.split 0 8 l82 (.split 0 10 l433 (.split 0 11 l3 (.split 0 12 l83 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d406 : Cert := (.split 12 0 l456 (.split 12 1 l373 (.split 12 2 l374 (.split 12 3 l375 (.split 12 4 l376 (.split 12 5 l377 (.split 12 6 l378 (.split 12 9 l460 (.split 12 10 l453 (.split 12 11 l379 (.split 12 13 l411 (.dead 12))))))))))))
noncomputable def d410 : Cert := (.split 0 2 l90 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l91 (.split 0 7 l2 (.split 0 8 l92 (.split 0 10 d406 (.split 0 11 l3 (.split 0 12 l93 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d415 : Cert := (.split 8 1 l431 (.split 8 2 l167 (.split 8 3 l444 (.split 8 5 l445 (.split 8 6 l446 (.split 8 7 l447 (.split 8 9 d410 (.split 8 10 l105 (.split 8 11 l448 (.split 8 12 l449 (.split 8 13 l450 (.dead 8))))))))))))
noncomputable def d423 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 d415 (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 l108 (.split 9 11 l27 (.split 9 12 l109 (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d427 : Cert := (.split 1 0 d350 (.split 1 4 l5 (.split 1 5 l383 (.split 1 6 l6 (.split 1 7 l384 (.split 1 8 l7 (.split 1 9 d378 (.split 1 10 d423 (.split 1 11 l385 (.split 1 12 l8 (.split 1 13 l386 (.dead 1))))))))))))
noncomputable def d435 : Cert := (.split 3 0 (.leaf [3,0,9,10,8] [4,1,2,5,7,13] 1 0) (.split 3 1 l9 (.split 3 4 d327 (.split 3 5 d427 (.split 3 6 (.leaf [3,6,12,8,0,9,10] [4,1,2,5,7,13] 3 0) (.split 3 7 (.leaf [3,7,8,0,9,10] [4,1,2,5] 2 0) (.split 3 8 (.leaf [3,8,0,9,10] [4,1,2,5,7,13] 1 0) (.split 3 9 (.leaf [3,9,10,8,0] [4,1,2,5,7,13] 1 0) (.split 3 10 (.leaf [3,10,8,0,9] [4,1,2,5,7,13] 1 0) (.split 3 12 (.leaf [3,12,8,0,9,10] [4,1,2,5,7,13] 2 0) (.split 3 13 (.leaf [3,13,0,9,10,8] [4,1,2,5] 2 0) (.dead 3))))))))))))
noncomputable def d443 : Cert := (.split 11 0 l405 (.split 11 1 l36 (.split 11 3 l37 (.split 11 4 d435 (.split 11 6 l406 (.split 11 7 (.leaf [3,11,7,8,0,9,10] [4,1,2,5] 3 0) (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l409 (.split 11 12 l410 (.split 11 13 (.leaf [3,11,13,0,9,10,8] [4,1,2,5] 3 0) (.dead 11))))))))))))
noncomputable def d463 : Cert := (.split 8 1 l464 (.split 8 2 l159 (.split 8 3 l420 (.split 8 5 l421 (.split 8 6 l422 (.split 8 7 l423 (.split 8 9 l75 (.split 8 10 l99 (.split 8 11 l424 (.split 8 12 l425 (.split 8 13 l426 (.dead 8))))))))))))
noncomputable def d474 : Cert := (.split 7 0 d463 (.split 7 1 l19 (.split 7 2 l370 (.split 7 3 l20 (.split 7 4 l462 (.split 7 5 l21 (.split 7 6 l371 (.split 7 9 l418 (.split 7 10 l419 (.split 7 11 l22 (.split 7 12 l372 (.dead 7))))))))))))
noncomputable def d493 : Cert := (.split 8 1 l429 (.split 8 2 l160 (.split 8 3 l434 (.split 8 5 l435 (.split 8 6 l436 (.split 8 7 l437 (.split 8 9 l73 (.split 8 10 l102 (.split 8 11 l438 (.split 8 12 l439 (.split 8 13 l440 (.dead 8))))))))))))
noncomputable def d502 : Cert := (.split 0 2 l80 (.split 0 3 l0 (.split 0 4 d493 (.split 0 5 l1 (.split 0 6 l81 (.split 0 7 l2 (.split 0 8 l82 (.split 0 10 l433 (.split 0 11 l3 (.split 0 12 l83 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d530 : Cert := (.split 7 0 l465 (.split 7 1 l19 (.split 7 2 l370 (.split 7 3 l20 (.split 7 4 l462 (.split 7 5 l21 (.split 7 6 l371 (.split 7 9 l459 (.split 7 10 l452 (.split 7 11 l22 (.split 7 12 l372 (.dead 7))))))))))))
noncomputable def d534 : Cert := (.split 0 2 l90 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l91 (.split 0 7 l2 (.split 0 8 l92 (.split 0 10 d530 (.split 0 11 l3 (.split 0 12 l93 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d539 : Cert := (.split 8 1 l431 (.split 8 2 l167 (.split 8 3 l444 (.split 8 5 l445 (.split 8 6 l446 (.split 8 7 l447 (.split 8 9 d534 (.split 8 10 l105 (.split 8 11 l448 (.split 8 12 l449 (.split 8 13 l450 (.dead 8))))))))))))
noncomputable def d547 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 d539 (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 l108 (.split 9 11 l27 (.split 9 12 l109 (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d551 : Cert := (.split 1 0 d474 (.split 1 4 l5 (.split 1 5 l383 (.split 1 6 l6 (.split 1 7 l384 (.split 1 8 l7 (.split 1 9 d502 (.split 1 10 d547 (.split 1 11 l385 (.split 1 12 l8 (.split 1 13 l386 (.dead 1))))))))))))
noncomputable def d569 : Cert := (.split 8 1 l464 (.split 8 2 l159 (.split 8 3 l420 (.split 8 5 l421 (.split 8 6 l422 (.split 8 7 l423 (.split 8 9 l465 (.split 8 10 l99 (.split 8 11 l424 (.split 8 12 l425 (.split 8 13 l426 (.dead 8))))))))))))
noncomputable def d580 : Cert := (.split 7 0 d569 (.split 7 1 l19 (.split 7 2 l370 (.split 7 3 l20 (.split 7 4 l462 (.split 7 5 l21 (.split 7 6 l371 (.split 7 9 l418 (.split 7 10 l419 (.split 7 11 l22 (.split 7 12 l372 (.dead 7))))))))))))
noncomputable def d599 : Cert := (.split 8 1 l429 (.split 8 2 l160 (.split 8 3 l434 (.split 8 5 l435 (.split 8 6 l436 (.split 8 7 l437 (.split 8 9 l73 (.split 8 10 l102 (.split 8 11 l438 (.split 8 12 l439 (.split 8 13 l440 (.dead 8))))))))))))
noncomputable def d608 : Cert := (.split 0 2 l80 (.split 0 3 l0 (.split 0 4 d599 (.split 0 5 l1 (.split 0 6 l81 (.split 0 7 l2 (.split 0 8 l82 (.split 0 10 l433 (.split 0 11 l3 (.split 0 12 l83 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d636 : Cert := (.split 7 0 l465 (.split 7 1 l19 (.split 7 2 l370 (.split 7 3 l20 (.split 7 4 l462 (.split 7 5 l21 (.split 7 6 l371 (.split 7 9 l459 (.split 7 10 l452 (.split 7 11 l22 (.split 7 12 l372 (.dead 7))))))))))))
noncomputable def d640 : Cert := (.split 0 2 l90 (.split 0 3 l0 (.split 0 4 l73 (.split 0 5 l1 (.split 0 6 l91 (.split 0 7 l2 (.split 0 8 l92 (.split 0 10 d636 (.split 0 11 l3 (.split 0 12 l93 (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d645 : Cert := (.split 8 1 l431 (.split 8 2 l167 (.split 8 3 l444 (.split 8 5 l445 (.split 8 6 l446 (.split 8 7 l447 (.split 8 9 d640 (.split 8 10 l105 (.split 8 11 l448 (.split 8 12 l449 (.split 8 13 l450 (.dead 8))))))))))))
noncomputable def d653 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 d645 (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 l108 (.split 9 11 l27 (.split 9 12 l109 (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d657 : Cert := (.split 1 0 d580 (.split 1 4 l5 (.split 1 5 l383 (.split 1 6 l6 (.split 1 7 l384 (.split 1 8 l7 (.split 1 9 d608 (.split 1 10 d653 (.split 1 11 l385 (.split 1 12 l8 (.split 1 13 l386 (.dead 1))))))))))))
noncomputable def d658 : Cert := (.split 11 0 l405 (.split 11 1 l36 (.split 11 3 l37 (.split 11 4 d551 (.split 11 6 l406 (.split 11 7 (.leaf [3,11,7,8,0,9,10] [4,1,2,5,13] 3 0) (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l409 (.split 11 12 l410 (.split 11 13 d657 (.dead 11))))))))))))
noncomputable def d659 : Cert := (.split 5 0 (.leaf [3,11,5,0,9,10,8] [4,1,2,6,7,13] 3 0) (.split 5 1 l16 (.split 5 2 (.leaf [3,2,5] [4,0,9,10,8] 1 1) (.split 5 3 l17 (.split 5 4 d443 (.split 5 8 (.leaf [3,11,5,8,0,9,10] [4,1,2,6,7,13] 3 0) (.split 5 9 (.leaf [3,11,5,9,10,8,0] [4,1,2,6,7,13] 3 0) (.split 5 10 (.leaf [3,11,5,10,8,0,9] [4,1,2,6,7,13] 3 0) (.split 5 11 l18 (.split 5 12 (.leaf [3,11,5,12,8,0,9,10] [4,1,2,6,7,13] 4 0) (.split 5 13 d658 (.dead 5))))))))))))
noncomputable def d669 : Cert := (.split 4 2 l10 (.split 4 3 d659 (.split 4 5 (.leaf [3,2,6,12,8,0,1] [4,5,7,13] 1 0) (.split 4 6 l11 (.split 4 7 (.leaf [3,2,6,12,8,0,1] [4,7,13] 1 0) (.split 4 8 l12 (.split 4 9 l13 (.split 4 10 l14 (.split 4 11 (.leaf [3,2,6,12,8,0,1] [4,11,5,7,13] 1 0) (.split 4 12 l15 (.split 4 13 (.leaf [3,2,5,7,8,0,1] [4,13] 1 0) (.dead 4))))))))))))
noncomputable def d684 : Cert := (.split 0 2 (.leaf [3,11,5,7,13,9,1] [4,0,2,6,12,8] 0 1) (.split 0 3 l0 (.split 0 4 (.leaf [3,2,5,7,13,9,1] [4,0] 1 0) (.split 0 5 l1 (.split 0 6 (.leaf [3,2,5,7,13,9,1] [4,0,6,12,8] 1 1) (.split 0 7 l2 (.split 0 8 (.leaf [3,2,5,7,13,9,1] [4,0,8] 1 1) (.split 0 10 (.leaf [3,2,5,7,13,9,1] [4,0,10,8] 1 1) (.split 0 11 l3 (.split 0 12 (.leaf [3,2,5,7,13,9,1] [4,0,12,8] 1 1) (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d696 : Cert := (.split 9 0 l23 (.split 9 2 (.leaf [3,11,5,7,13,10,1] [4,0,9,2,6,12,8] 0 1) (.split 9 3 l24 (.split 9 4 (.leaf [3,2,5,7,13,10] [4,0,9] 1 0) (.split 9 5 l25 (.split 9 6 (.leaf [3,2,5,7,13,10] [4,0,9,6,12,8] 1 1) (.split 9 7 l26 (.split 9 8 (.leaf [3,2,5,7,13,10] [4,0,9,8] 1 1) (.split 9 11 l27 (.split 9 12 (.leaf [3,2,5,7,13,10] [4,0,9,12,8] 1 1) (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d699 : Cert := (.split 13 1 l38 (.split 13 2 (.leaf [3,2,5,7,13] [4,0,9,10,8] 1 1) (.split 13 3 l39 (.split 13 4 d669 (.split 13 5 l40 (.split 13 6 (.leaf [3,2,6,7,13] [4,0,9,10,8] 2 1) (.split 13 7 l41 (.split 13 9 d684 (.split 13 10 d696 (.split 13 11 l42 (.split 13 12 (.leaf [3,2,5,7,13,12] [4,0,9,10,8] 3 1) (.dead 13))))))))))))
noncomputable def d727 : Cert := (.split 1 0 l159 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l160 (.split 1 10 l161 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d741 : Cert := (.split 1 0 l422 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l436 (.split 1 10 l446 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d748 : Cert := (.split 8 1 l430 (.split 8 2 d727 (.split 8 3 l511 (.split 8 5 l512 (.split 8 6 d741 (.split 8 7 l513 (.split 8 9 l514 (.split 8 10 l515 (.split 8 11 l516 (.split 8 12 l517 (.split 8 13 l518 (.dead 8))))))))))))
noncomputable def d764 : Cert := (.split 1 0 l159 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l160 (.split 1 10 l161 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d778 : Cert := (.split 1 0 l422 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l436 (.split 1 10 l446 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d785 : Cert := (.split 8 1 l430 (.split 8 2 d764 (.split 8 3 l511 (.split 8 5 l512 (.split 8 6 d778 (.split 8 7 l513 (.split 8 9 l514 (.split 8 10 l515 (.split 8 11 l516 (.split 8 12 l517 (.split 8 13 l518 (.dead 8))))))))))))
noncomputable def d792 : Cert := (.split 7 0 d748 (.split 7 1 l19 (.split 7 2 l496 (.split 7 3 l20 (.split 7 4 d785 (.split 7 5 l21 (.split 7 6 l497 (.split 7 9 l508 (.split 7 10 l509 (.split 7 11 l22 (.split 7 12 l510 (.dead 7))))))))))))
noncomputable def d805 : Cert := (.split 1 0 l159 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l160 (.split 1 10 l161 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d819 : Cert := (.split 1 0 l422 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l436 (.split 1 10 l446 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d826 : Cert := (.split 8 1 l430 (.split 8 2 d805 (.split 8 3 l511 (.split 8 5 l512 (.split 8 6 d819 (.split 8 7 l513 (.split 8 9 l514 (.split 8 10 l515 (.split 8 11 l516 (.split 8 12 l517 (.split 8 13 l518 (.dead 8))))))))))))
noncomputable def d842 : Cert := (.split 1 0 l159 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l160 (.split 1 10 l161 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d856 : Cert := (.split 1 0 l422 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l436 (.split 1 10 l446 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d863 : Cert := (.split 8 1 l430 (.split 8 2 d842 (.split 8 3 l511 (.split 8 5 l512 (.split 8 6 d856 (.split 8 7 l513 (.split 8 9 l514 (.split 8 10 l515 (.split 8 11 l516 (.split 8 12 l517 (.split 8 13 l518 (.dead 8))))))))))))
noncomputable def d870 : Cert := (.split 7 0 d826 (.split 7 1 l19 (.split 7 2 l496 (.split 7 3 l20 (.split 7 4 d863 (.split 7 5 l21 (.split 7 6 l497 (.split 7 9 l508 (.split 7 10 l509 (.split 7 11 l22 (.split 7 12 l510 (.dead 7))))))))))))
noncomputable def d878 : Cert := (.split 3 0 (.leaf [3,0,9,10,12,8] [4,1,2,5,7,13] 1 0) (.split 3 1 l9 (.split 3 4 d792 (.split 3 5 d870 (.split 3 6 (.leaf [3,6,0,9,10,12,8] [4,1,2,5,7,13] 2 0) (.split 3 7 (.leaf [3,7,8,0,9,10,12] [4,1,2,5] 1 0) (.split 3 8 (.leaf [3,8,0,9,10,12] [4,1,2,5,7,13] 1 0) (.split 3 9 (.leaf [3,9,10,12,8,0] [4,1,2,5,7,13] 1 0) (.split 3 10 (.leaf [3,10,12,8,0,9] [4,1,2,5,7,13] 1 0) (.split 3 12 (.leaf [3,12,8,0,9,10] [4,1,2,5,7,13] 1 0) (.split 3 13 (.leaf [3,13,0,9,10,12,7] [4,1,2,5] 1 0) (.dead 3))))))))))))
noncomputable def d886 : Cert := (.split 11 0 (.leaf [3,11,0,9,10,12,8] [4,1,2,5,7,13] 2 0) (.split 11 1 l36 (.split 11 3 l37 (.split 11 4 d878 (.split 11 6 (.leaf [3,11,6,0,9,10,12,8] [4,1,2,5,7,13] 3 0) (.split 11 7 (.leaf [3,11,7,8,0,9,10,12] [4,1,2,5] 2 0) (.split 11 8 (.leaf [3,11,8,0,9,10,12] [4,1,2,5,7,13] 2 0) (.split 11 9 (.leaf [3,11,9,10,12,8,0] [4,1,2,5,7,13] 2 0) (.split 11 10 (.leaf [3,11,10,12,8,0,9] [4,1,2,5,7,13] 2 0) (.split 11 12 (.leaf [3,11,12,8,0,9,10] [4,1,2,5,7,13] 2 0) (.split 11 13 (.leaf [3,11,13,0,9,10,12,7] [4,1,2,5] 2 0) (.dead 11))))))))))))
noncomputable def d907 : Cert := (.split 1 0 l422 (.split 1 4 l5 (.split 1 5 l500 (.split 1 6 l6 (.split 1 7 l501 (.split 1 8 l7 (.split 1 9 l436 (.split 1 10 l446 (.split 1 11 l502 (.split 1 12 l8 (.split 1 13 l503 (.dead 1))))))))))))
noncomputable def d914 : Cert := (.split 8 1 l464 (.split 8 2 (.leaf [3,2,5,13,8] [4,0,9,10,12,7] 1 1) (.split 8 3 l511 (.split 8 5 l512 (.split 8 6 d907 (.split 8 7 l513 (.split 8 9 l514 (.split 8 10 l515 (.split 8 11 l516 (.split 8 12 l517 (.split 8 13 l518 (.dead 8))))))))))))
noncomputable def d925 : Cert := (.split 7 0 d914 (.split 7 1 l19 (.split 7 2 l496 (.split 7 3 l20 (.split 7 4 (.leaf [3,11,5,13,0,9,10,12,8] [4,1,2,6,7] 4 0) (.split 7 5 l21 (.split 7 6 l497 (.split 7 9 l508 (.split 7 10 l509 (.split 7 11 l22 (.split 7 12 l510 (.dead 7))))))))))))
noncomputable def d926 : Cert := (.split 5 0 (.leaf [3,11,5,0,9,10,12,8] [4,1,2,6,7,13] 3 0) (.split 5 1 l16 (.split 5 2 (.leaf [3,2,5] [4,0,9,10,12,8] 1 1) (.split 5 3 l17 (.split 5 4 d886 (.split 5 8 (.leaf [3,11,5,8,0,9,10,12] [4,1,2,6,7,13] 3 0) (.split 5 9 (.leaf [3,11,5,9,10,12,8,0] [4,1,2,6,7,13] 3 0) (.split 5 10 (.leaf [3,11,5,10,12,8,0,9] [4,1,2,6,7,13] 3 0) (.split 5 11 l18 (.split 5 12 (.leaf [3,11,5,12,8,0,9,10] [4,1,2,6,7,13] 3 0) (.split 5 13 d925 (.dead 5))))))))))))
noncomputable def d934 : Cert := (.split 13 1 l38 (.split 13 2 (.leaf [3,2,5,7,13] [4,0,9,10,12,8] 1 1) (.split 13 3 l39 (.split 13 4 d926 (.split 13 5 l40 (.split 13 6 (.leaf [3,2,6,7,13] [4,0,9,10,12,8] 2 1) (.split 13 7 l41 (.split 13 9 (.leaf [3,11,5,7,13,9,10,12] [4,0,1,2,6] 3 1) (.split 13 10 (.leaf [3,11,5,7,13,10,12] [4,0,1,2,6] 3 1) (.split 13 11 l42 (.split 13 12 (.leaf [3,11,5,7,13,12] [4,0,1,2,6] 3 1) (.dead 13))))))))))))
noncomputable def d944 : Cert := (.split 4 2 l10 (.split 4 3 d934 (.split 4 5 (.leaf [3,2,6,0,1] [4,5,7,8] 1 0) (.split 4 6 l11 (.split 4 7 (.leaf [3,2,6,0,1] [4,7,8] 1 0) (.split 4 8 l12 (.split 4 9 l13 (.split 4 10 l14 (.split 4 11 (.leaf [3,2,6,0,1] [4,11,5,7,8] 1 0) (.split 4 12 l15 (.split 4 13 (.leaf [3,2,6,0,1] [4,13,8] 1 0) (.dead 4))))))))))))
noncomputable def d963 : Cert := (.split 1 0 l416 (.split 1 4 l5 (.split 1 5 l580 (.split 1 6 l6 (.split 1 7 l581 (.split 1 8 l7 (.split 1 9 l80 (.split 1 10 l90 (.split 1 11 l582 (.split 1 12 l8 (.split 1 13 l583 (.dead 1))))))))))))
noncomputable def d978 : Cert := (.split 1 0 l416 (.split 1 4 l5 (.split 1 5 l580 (.split 1 6 l6 (.split 1 7 l581 (.split 1 8 l7 (.split 1 9 l81 (.split 1 10 l91 (.split 1 11 l582 (.split 1 12 l8 (.split 1 13 l583 (.dead 1))))))))))))
noncomputable def d985 : Cert := (.split 0 2 d963 (.split 0 3 l0 (.split 0 4 (.leaf [3,2,6,9,1] [4,0] 1 0) (.split 0 5 l1 (.split 0 6 d978 (.split 0 7 l2 (.split 0 8 (.leaf [3,2,6,9,1] [4,0,8] 1 1) (.split 0 10 (.leaf [3,2,6,9,1] [4,0,10,12,8] 1 1) (.split 0 11 l3 (.split 0 12 (.leaf [3,2,6,9,1] [4,0,12,8] 1 1) (.split 0 13 l4 (.dead 0))))))))))))
noncomputable def d995 : Cert := (.split 4 2 l10 (.split 4 3 d985 (.split 4 5 (.leaf [3,2,6,9,1] [4,5,7,8] 1 0) (.split 4 6 l11 (.split 4 7 (.leaf [3,2,6,9,1] [4,7,8] 1 0) (.split 4 8 l12 (.split 4 9 l13 (.split 4 10 l14 (.split 4 11 (.leaf [3,2,6,9,1] [4,11,5,7,8] 1 0) (.split 4 12 l15 (.split 4 13 (.leaf [3,2,6,9,1] [4,13,8] 1 0) (.dead 4))))))))))))
noncomputable def d1014 : Cert := (.split 9 0 l23 (.split 9 2 l106 (.split 9 3 l24 (.split 9 4 (.leaf [3,2,6,10] [4,0,9] 1 0) (.split 9 5 l25 (.split 9 6 l107 (.split 9 7 l26 (.split 9 8 (.leaf [3,2,6,10] [4,0,9,8] 1 1) (.split 9 11 l27 (.split 9 12 (.leaf [3,2,6,10] [4,0,9,12,8] 1 1) (.split 9 13 l28 (.dead 9))))))))))))
noncomputable def d1018 : Cert := (.split 1 0 (.leaf [3,2,6,10] [4,0,1] 1 1) (.split 1 4 l5 (.split 1 5 (.leaf [3,2,6,10] [4,1,5,7,8] 1 0) (.split 1 6 l6 (.split 1 7 (.leaf [3,2,6,10] [4,1,7,8] 1 0) (.split 1 8 l7 (.split 1 9 (.leaf [3,2,6,10] [4,1,9] 1 1) (.split 1 10 d1014 (.split 1 11 (.leaf [3,2,6,10] [4,1,11,5,7,8] 1 0) (.split 1 12 l8 (.split 1 13 (.leaf [3,2,6,10] [4,0,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d1035 : Cert := (.split 8 1 (.leaf [3,11,5,7,8,1] [4,0,9,10,2,6,13] 0 1) (.split 8 2 (.leaf [3,2,6,13,8] [4,0,9,10,12,7] 1 0) (.split 8 3 (.leaf [3,11,5,7,8] [4,0,1,2,6,13] 0 1) (.split 8 5 (.leaf [3,11,5,7,8] [4,0,1,2,6,13] 2 1) (.split 8 6 (.leaf [3,2,6,13,8] [4,0,9,10,12,7] 2 0) (.split 8 7 (.leaf [3,11,5,7,8] [4,0,1,2,6,13] 3 1) (.split 8 9 (.leaf [3,11,5,7,8,9,10,12] [4,0,1,2,6,13] 3 1) (.split 8 10 (.leaf [3,11,5,7,8,10,12] [4,0,1,2,6,13] 3 1) (.split 8 11 (.leaf [3,11,5,7,8] [4,0,1,2,6,13] 1 1) (.split 8 12 (.leaf [3,11,5,7,8,12] [4,0,1,2,6,13] 3 1) (.split 8 13 (.leaf [3,2,6,13,8] [4,0,9,10,12,7] 3 0) (.dead 8))))))))))))
noncomputable def d1042 : Cert := (.split 7 0 (.leaf [3,11,5,7,0,9,10,12] [4,1,2,6,13,8] 3 0) (.split 7 1 l19 (.split 7 2 l496 (.split 7 3 l20 (.split 7 4 d1035 (.split 7 5 l21 (.split 7 6 l497 (.split 7 9 (.leaf [3,11,5,7,9,10,12] [4,0,1,2,6,13] 3 1) (.split 7 10 (.leaf [3,11,5,7,10,12] [4,0,1,2,6,13] 3 1) (.split 7 11 l22 (.split 7 12 (.leaf [3,11,5,7,12] [4,0,1,2,6,13] 3 1) (.dead 7))))))))))))
noncomputable def d1043 : Cert := (.split 6 0 d944 (.split 6 1 (.leaf [3,2,6,1] [4,0,9,10,12,8] 1 1) (.split 6 2 (.leaf [3,2,6] [4,0,9,10,12,8] 1 1) (.split 6 3 (.leaf [3,2,6] [4,0,9,10,12,8] 0 1) (.split 6 4 (.leaf [3,11,5,7,8,0,9,10,12] [4,1,2,6] 3 0) (.split 6 5 (.leaf [3,2,5,6] [4,0,9,10,12,8] 2 1) (.split 6 8 (.leaf [3,11,5,7,13,0,9,10,12] [4,1,2,6,8] 3 0) (.split 6 9 d995 (.split 6 10 d1018 (.split 6 11 (.leaf [3,2,6,11] [4,0,9,10,12,8] 1 1) (.split 6 13 d1042 (.dead 6))))))))))))
noncomputable def d1045 : Cert := (.split 10 0 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 5 0) (.split 10 3 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 0 0) (.split 10 4 d68 (.split 10 5 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 2 0) (.split 10 6 d213 (.split 10 7 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 3 0) (.split 10 8 d699 (.split 10 9 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 6 0) (.split 10 11 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 1 0) (.split 10 12 d1043 (.split 10 13 (.leaf [3,11,5,7,13,0,9,10] [4,1,2,6,12,8] 4 0) (.dead 10))))))))))))
noncomputable def cert : Cert := d1045

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 3 4 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29797_aux

theorem PEqualNP.Outside.L_lib_29797 : let N : List (List ℕ) := [[1, 9], [2, 3], [5, 6], [2, 11], [0, 1], [6, 7], [7, 12], [8, 13], [0, 4], [1, 10], [1, 2], [2, 5], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29797_aux.sound 14 PEqualNP.Outside.L_lib_29797_aux.NN 3 4 PEqualNP.Outside.L_lib_29797_aux.arcs PEqualNP.Outside.L_lib_29797_aux.cert (by decide) PEqualNP.Outside.L_lib_29797_aux.ok
