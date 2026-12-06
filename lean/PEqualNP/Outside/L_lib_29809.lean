import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29809_aux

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

def NN : List (List ℕ) := [[2, 6], [3, 4], [1, 3], [4, 10], [5, 11], [7, 12], [2, 8], [0, 2], [1, 9], [1, 2], [4, 5], [5, 7], [7, 13], [0, 7]]

def arcs : List ℕ := [2,6,35,36,65,67,100,106,133,139,167,172,194,200,224,226,257,265,289,290,324,325,357,359,391,397,416,423]

noncomputable def l8 : Cert := (.leaf [1,3,10,5,12,13,0,6,8] [7,2,4,11] 0 0)
noncomputable def l9 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2] 0 0)
noncomputable def l10 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,9] 0 1)
noncomputable def l11 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,11] 0 0)
noncomputable def l12 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3] 0 1)
noncomputable def l13 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3] 0 0)
noncomputable def l14 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,9] 0 1)
noncomputable def l15 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,11] 0 0)
noncomputable def l16 : Cert := (.leaf [1,4,0,6,8] [7,2,3,10,5] 0 0)
noncomputable def l17 : Cert := (.leaf [1,4] [7,2,3,10,5] 0 0)
noncomputable def l18 : Cert := (.leaf [1,4,6,8] [7,2,3,10,5] 0 0)
noncomputable def l19 : Cert := (.leaf [1,4,8] [7,2,3,10,5] 0 0)
noncomputable def l20 : Cert := (.leaf [1,4,9] [7,2,3,10,5] 0 0)
noncomputable def l21 : Cert := (.leaf [1,4,12,13,0,6,8] [7,2,3,10,5] 0 0)
noncomputable def l22 : Cert := (.leaf [1,4,13,0,6,8] [7,2,3,10,5] 0 0)
noncomputable def l23 : Cert := (.leaf [1,3,10,5,12,13,0,2] [7,4,11] 0 0)
noncomputable def l24 : Cert := (.leaf [1,4,5,12,13,0,2] [7,11] 0 0)
noncomputable def l25 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,10] 0 1)
noncomputable def l26 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,10] 0 2)
noncomputable def l27 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,10] 0 0)
noncomputable def l28 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,10,9] 0 1)
noncomputable def l29 : Cert := (.leaf [1,4,5,12,13,0,6,8] [7,2,3,10,11] 0 0)
noncomputable def l81 : Cert := (.leaf [1,4,11,2] [7,0,3,10,5] 0 0)
noncomputable def l82 : Cert := (.leaf [1,4,11,2] [7,0,5] 0 0)
noncomputable def l83 : Cert := (.leaf [1,4,11,2] [7,0] 0 0)
noncomputable def l84 : Cert := (.leaf [1,4,11,2] [7,0,10,5] 0 0)
noncomputable def l85 : Cert := (.leaf [1,4,11,2] [7,0,12] 0 0)
noncomputable def l86 : Cert := (.leaf [1,4,11,2] [7,0,13] 0 1)
noncomputable def l87 : Cert := (.leaf [1,4,11,2] [7,0,6] 0 1)
noncomputable def l88 : Cert := (.leaf [1,4,11,2] [7,0,6,3,10,5] 0 0)
noncomputable def l89 : Cert := (.leaf [1,4,11,2] [7,0,6,5] 0 0)
noncomputable def l90 : Cert := (.leaf [1,4,11,2] [7,0,6] 0 0)
noncomputable def l91 : Cert := (.leaf [1,4,11,2] [7,0,6,10,5] 0 0)
noncomputable def l92 : Cert := (.leaf [1,4,11,2] [7,0,6,12] 0 0)
noncomputable def l93 : Cert := (.leaf [1,4,11,2] [7,0,6,13] 0 1)
noncomputable def l94 : Cert := (.leaf [1,4,11,2] [7,3,10,5] 0 0)
noncomputable def l95 : Cert := (.leaf [1,4,11,2] [7,5] 0 0)
noncomputable def l96 : Cert := (.leaf [1,4,11,2] [7,10,5] 0 0)
noncomputable def l97 : Cert := (.leaf [1,4,11,2] [7,12] 0 0)
noncomputable def l98 : Cert := (.leaf [1,4,11,2] [7,13] 0 0)
noncomputable def l99 : Cert := (.leaf [1,4,11,2] [7,0,6,8] 0 1)
noncomputable def l100 : Cert := (.leaf [1,4,11,2] [7,0,6,8,3,10,5] 0 0)
noncomputable def l101 : Cert := (.leaf [1,4,11,2] [7,0,6,8,5] 0 0)
noncomputable def l102 : Cert := (.leaf [1,4,11,2] [7,0,6,8] 0 2)
noncomputable def l103 : Cert := (.leaf [1,4,11,2] [7,0,6,8] 0 0)
noncomputable def l104 : Cert := (.leaf [1,4,11,2] [7,0,6,8,10,5] 0 0)
noncomputable def l105 : Cert := (.leaf [1,4,11,2] [7,0,6,8,12] 0 0)
noncomputable def l106 : Cert := (.leaf [1,4,11,2] [7,0,6,8,13] 0 1)
noncomputable def l116 : Cert := (.leaf [1,3] [7,0,6,8,9,4,5] 0 0)
noncomputable def l117 : Cert := (.leaf [1,3,10,5] [7,0,6,8,9,4,11] 0 0)
noncomputable def l118 : Cert := (.leaf [1,3,10,5,2] [7,0,6,8,9,4,11] 0 0)
noncomputable def l119 : Cert := (.leaf [1,3,10,5] [7,0,6,8,9,4,11] 1 0)
noncomputable def l120 : Cert := (.leaf [1,3,10,5] [7,0,6,8,9,4,11] 2 0)
noncomputable def l124 : Cert := (.leaf [1,3,10] [7,0,6,8,9,4,5] 0 0)
noncomputable def l125 : Cert := (.leaf [1,3,10,5,12] [7,0,6,8,9,4,11] 0 0)
noncomputable def l126 : Cert := (.leaf [1,3,10,5,12,2] [7,0,6,8,9,4,11] 0 0)
noncomputable def l127 : Cert := (.leaf [1,3,10,5,12] [7,0,6,8,9,4,11] 1 0)
noncomputable def l128 : Cert := (.leaf [1,3,10,5,12] [7,0,6,8,9,4,11] 3 0)
noncomputable def l129 : Cert := (.leaf [1,3,10,5,12] [7,0,6,8,9,4,11] 2 0)
noncomputable def l130 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,4,11] 0 0)
noncomputable def l131 : Cert := (.leaf [1,3,10,5,12,13,2] [7,0,6,8,9,4,11] 0 0)
noncomputable def l132 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,4,11] 1 0)
noncomputable def l133 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,4,11] 3 0)
noncomputable def l134 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,4,11] 2 0)
noncomputable def l135 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,4,11] 4 0)
noncomputable def l136 : Cert := (.leaf [1,4,2] [7,0,11] 0 0)
noncomputable def l137 : Cert := (.leaf [1,4,2] [7,0,6,11] 0 0)
noncomputable def l140 : Cert := (.leaf [1,4,5,12,13,0,6] [7,2,3,10,8] 0 1)
noncomputable def l143 : Cert := (.leaf [1,4,5,12,13,0] [7,2,3,10,6] 0 1)
noncomputable def l157 : Cert := (.leaf [1,4,5,12,13] [7,0,2,3,10] 1 1)
noncomputable def l159 : Cert := (.leaf [1,4,5,12,13,8] [7,0,2,3,10] 0 1)
noncomputable def l160 : Cert := (.leaf [1,4,5,12,13,9] [7,0,2,3,10] 0 1)
noncomputable def l161 : Cert := (.leaf [1,4,5,12,13,11] [7,0,2,3,10] 2 1)
noncomputable def l163 : Cert := (.leaf [1,4,5,0] [7,2,3,10,12] 0 0)
noncomputable def l164 : Cert := (.leaf [1,4,5] [7,2,3,10,12] 1 0)
noncomputable def l166 : Cert := (.leaf [1,4,5,8] [7,2,3,10,12] 0 0)
noncomputable def l167 : Cert := (.leaf [1,4,5,9] [7,2,3,10,12] 0 0)
noncomputable def l168 : Cert := (.leaf [1,4,5,11] [7,2,3,10,12] 2 0)
noncomputable def l169 : Cert := (.leaf [1,4,5,13,0] [7,2,3,10,12] 0 0)
noncomputable def l171 : Cert := (.leaf [1,3,10,12,13,11,2] [7,0,6,8,9,4,5] 0 0)
noncomputable def l180 : Cert := (.leaf [1,4,5,12,0] [7,2,3,10,13] 0 0)
noncomputable def l181 : Cert := (.leaf [1,4,5,12] [7,2,3,10,13] 1 0)
noncomputable def l183 : Cert := (.leaf [1,4,5,12,8] [7,2,3,10,13] 0 0)
noncomputable def l184 : Cert := (.leaf [1,4,5,12,9] [7,2,3,10,13] 0 0)
noncomputable def l185 : Cert := (.leaf [1,4,5,12,11] [7,2,3,10,13] 2 0)
noncomputable def l186 : Cert := (.leaf [1,3,10,13,11,2] [7,0,6,8,9,4,5] 0 0)
noncomputable def l190 : Cert := (.leaf [1,3,10,5,8] [7,0,4,11] 0 0)
noncomputable def l191 : Cert := (.leaf [1,3,10,5,9] [7,0,4,11] 0 0)
noncomputable def l192 : Cert := (.leaf [1,3,10,6] [7,0,4,5] 0 0)
noncomputable def l194 : Cert := (.leaf [1,3,10,5,12,8] [7,0,4,11] 0 0)
noncomputable def l195 : Cert := (.leaf [1,3,10,5,12,9] [7,0,4,11] 0 0)
noncomputable def l197 : Cert := (.leaf [1,3,10,5,12,13,8] [7,0,4,11] 0 0)
noncomputable def l198 : Cert := (.leaf [1,3,10,5,12,13,9] [7,0,4,11] 0 0)
noncomputable def l202 : Cert := (.leaf [1,4,5,0] [7,2,3,10,12] 1 0)
noncomputable def l203 : Cert := (.leaf [1,4,5,13] [7,2,3,10,12] 1 0)
noncomputable def l207 : Cert := (.leaf [1,4,5,12,0] [7,2,3,10,13] 1 0)
noncomputable def l221 : Cert := (.leaf [1,4,5,0,6] [7,2,3,10,12] 0 0)
noncomputable def l222 : Cert := (.leaf [1,4,5,13,0,6] [7,2,3,10,12] 0 0)
noncomputable def l224 : Cert := (.leaf [1,4,5,12,0,6] [7,2,3,10,13] 0 0)
noncomputable def l228 : Cert := (.leaf [1,3,10,5,8] [7,0,9,4,11] 0 0)
noncomputable def l231 : Cert := (.leaf [1,3,10,5,12,8] [7,0,9,4,11] 0 0)
noncomputable def l233 : Cert := (.leaf [1,3,10,5,12,13,8] [7,0,9,4,11] 0 0)
noncomputable def l236 : Cert := (.leaf [1,3,10,5,8] [7,0,6,4,11] 0 0)
noncomputable def l237 : Cert := (.leaf [1,3,10,5,9] [7,0,6,4,11] 0 0)
noncomputable def l238 : Cert := (.leaf [1,3,10,8] [7,0,6,4,5] 0 0)
noncomputable def l239 : Cert := (.leaf [1,3,10,5,12,8] [7,0,6,4,11] 0 0)
noncomputable def l240 : Cert := (.leaf [1,3,10,5,12,9] [7,0,6,4,11] 0 0)
noncomputable def l241 : Cert := (.leaf [1,3,10,5,12,13,8] [7,0,6,4,11] 0 0)
noncomputable def l242 : Cert := (.leaf [1,3,10,5,12,13,9] [7,0,6,4,11] 0 0)
noncomputable def l245 : Cert := (.leaf [1,4,5,12,13] [7,2,3,10,6] 1 1)
noncomputable def l247 : Cert := (.leaf [1,4,5,0,6] [7,2,3,10,12] 1 0)
noncomputable def l248 : Cert := (.leaf [1,4,5,6] [7,2,3,10,12] 1 0)
noncomputable def l253 : Cert := (.leaf [1,4,5,12,0,6] [7,2,3,10,13] 1 0)
noncomputable def l254 : Cert := (.leaf [1,4,5,12,6] [7,2,3,10,13] 1 0)
noncomputable def l255 : Cert := (.leaf [1,3,10,5,12,13,6,2] [7,0,4,11] 0 0)
noncomputable def l256 : Cert := (.leaf [1,3,10,5,12,13,6,2] [7,0,8,9,4,11] 0 0)
noncomputable def l257 : Cert := (.leaf [1,3,10,5,12,13,6,2] [7,0,9,4,11] 0 0)
noncomputable def l265 : Cert := (.leaf [1,4,5,12,13,11] [7,2,3,10,6] 2 1)
noncomputable def l268 : Cert := (.leaf [1,3,10,5,8] [7,0,6,9,4,11] 0 0)
noncomputable def l269 : Cert := (.leaf [1,3,10,8] [7,0,6,9,4,5] 0 0)
noncomputable def l270 : Cert := (.leaf [1,3,10,5,12,8] [7,0,6,9,4,11] 0 0)
noncomputable def l271 : Cert := (.leaf [1,3,10,5,12,13,8] [7,0,6,9,4,11] 0 0)
noncomputable def l274 : Cert := (.leaf [1,4,5,12,13,6,8] [7,0,2,3,10] 0 1)
noncomputable def l275 : Cert := (.leaf [1,4,5,6,8] [7,2,3,10,12] 0 0)
noncomputable def l277 : Cert := (.leaf [1,4,5,12,6,8] [7,2,3,10,13] 0 0)
noncomputable def l279 : Cert := (.leaf [1,3,10,5,6,2] [7,0,4,11] 0 0)
noncomputable def l280 : Cert := (.leaf [1,3,10,6,2] [7,0,4,5] 0 0)
noncomputable def l281 : Cert := (.leaf [1,3,10,5,12,6,2] [7,0,4,11] 0 0)
noncomputable def l283 : Cert := (.leaf [1,3,10,5,6,2] [7,0,8,9,4,11] 0 0)
noncomputable def l284 : Cert := (.leaf [1,3,10,6,2] [7,0,8,9,4,5] 0 0)
noncomputable def l285 : Cert := (.leaf [1,3,10,5,12,6,2] [7,0,8,9,4,11] 0 0)
noncomputable def l290 : Cert := (.leaf [1,4,5,13,0,8] [7,2,3,10,12] 0 0)
noncomputable def l294 : Cert := (.leaf [1,3,10,5,6,2] [7,0,9,4,11] 0 0)
noncomputable def l295 : Cert := (.leaf [1,3,10,6,2] [7,0,9,4,5] 0 0)
noncomputable def l296 : Cert := (.leaf [1,3,10,5,12,6,2] [7,0,9,4,11] 0 0)
noncomputable def l301 : Cert := (.leaf [1,4,5,13,0,9] [7,2,3,10,12] 0 0)
noncomputable def l305 : Cert := (.leaf [1,3,4] [7,0,2] 1 1)
noncomputable def l306 : Cert := (.leaf [1,3,4] [7,2,5] 1 0)
noncomputable def l307 : Cert := (.leaf [1,3,4] [7,2,6] 1 1)
noncomputable def l309 : Cert := (.leaf [1,3,4] [7,2,10,5] 1 0)
noncomputable def l310 : Cert := (.leaf [1,3,4] [7,2,12] 1 0)
noncomputable def l311 : Cert := (.leaf [1,3,4] [7,2,13] 1 0)
noncomputable def l313 : Cert := (.leaf [1,3,10,5,11] [7,0,6,8,9,4] 3 0)
noncomputable def l314 : Cert := (.leaf [1,3,10,5,12,11] [7,0,6,8,9,4] 3 0)
noncomputable def l315 : Cert := (.leaf [1,3,10,5,12,13,11] [7,0,6,8,9,4] 3 0)
noncomputable def l316 : Cert := (.leaf [1,3,10,6] [7,0,11] 0 0)
noncomputable def l327 : Cert := (.leaf [1,4,5,12,13,8] [7,2,3,10,6] 0 1)
noncomputable def l328 : Cert := (.leaf [1,4,5,12,13,9] [7,2,3,10,6] 0 1)
noncomputable def l331 : Cert := (.leaf [1,4,5,0,6,8] [7,2,3,10,12] 0 0)
noncomputable def l333 : Cert := (.leaf [1,4,5,12,0,6,8] [7,2,3,10,13] 0 0)
noncomputable def l334 : Cert := (.leaf [1,4,5,12,13,6,2] [7,0,11] 0 0)
noncomputable def l342 : Cert := (.leaf [1,4,5,13,9] [7,2,3,10,12] 0 0)
noncomputable def l346 : Cert := (.leaf [1,4,5,8] [7,0,6,11] 0 0)
noncomputable def l347 : Cert := (.leaf [1,4,5,9] [7,0,6,11] 0 0)
noncomputable def l348 : Cert := (.leaf [1,3,10,8] [7,0,6,11] 0 0)
noncomputable def l350 : Cert := (.leaf [1,4,5,12,8] [7,0,6,11] 0 0)
noncomputable def l351 : Cert := (.leaf [1,4,5,12,9] [7,0,6,11] 0 0)
noncomputable def l353 : Cert := (.leaf [1,4,5,12,13,8] [7,0,6,11] 0 0)
noncomputable def l354 : Cert := (.leaf [1,4,5,12,13,9] [7,0,6,11] 0 0)
noncomputable def l362 : Cert := (.leaf [1,4,10] [7,0,2,3] 1 1)
noncomputable def l363 : Cert := (.leaf [1,4,10] [7,2,3,5] 1 0)
noncomputable def l364 : Cert := (.leaf [1,4,10] [7,2,3,6] 1 1)
noncomputable def l366 : Cert := (.leaf [1,4,10] [7,2,3,12] 1 0)
noncomputable def l367 : Cert := (.leaf [1,4,10] [7,2,3,13] 1 0)
noncomputable def l369 : Cert := (.leaf [1,3,10,5,9] [7,0,6,8,4,11] 0 0)
noncomputable def l370 : Cert := (.leaf [1,3,10,5,12,9] [7,0,6,8,4,11] 0 0)
noncomputable def l371 : Cert := (.leaf [1,3,10,5,12,13,9] [7,0,6,8,4,11] 0 0)
noncomputable def l374 : Cert := (.leaf [1,4,5,12,13,0,6] [7,2,3,10,8,9] 0 1)
noncomputable def l387 : Cert := (.leaf [1,4,5,12,13,0] [7,2,3,10,8,9] 0 1)
noncomputable def l388 : Cert := (.leaf [1,4,5,12,13,8] [7,0,11] 0 0)
noncomputable def l398 : Cert := (.leaf [1,4,5] [7,0,6,8,11] 1 0)
noncomputable def l399 : Cert := (.leaf [1,4,5,9] [7,0,6,8,11] 0 0)
noncomputable def l400 : Cert := (.leaf [1,4,5,12] [7,0,6,8,11] 1 0)
noncomputable def l401 : Cert := (.leaf [1,4,5,12,9] [7,0,6,8,11] 0 0)
noncomputable def l403 : Cert := (.leaf [1,4,5,12,13,9] [7,0,6,8,11] 0 0)
noncomputable def l408 : Cert := (.leaf [1,4,5] [7,0,6,8,9,11] 0 0)
noncomputable def l409 : Cert := (.leaf [1,4,5,2] [7,0,6,8,9,11] 0 0)
noncomputable def l410 : Cert := (.leaf [1,3,4,5] [7,0,6,8,9,11] 1 0)
noncomputable def l411 : Cert := (.leaf [1,4,5] [7,0,6,8,9,11] 1 0)
noncomputable def l412 : Cert := (.leaf [1,3,10,5] [7,0,6,8,9,11] 2 0)
noncomputable def l416 : Cert := (.leaf [1,3,10] [7,0,6,8,9,11] 0 0)
noncomputable def l417 : Cert := (.leaf [1,4,5,12] [7,0,6,8,9,11] 0 0)
noncomputable def l418 : Cert := (.leaf [1,4,5,12,2] [7,0,6,8,9,11] 0 0)
noncomputable def l419 : Cert := (.leaf [1,3,4,5,12] [7,0,6,8,9,11] 1 0)
noncomputable def l420 : Cert := (.leaf [1,4,5,12] [7,0,6,8,9,11] 1 0)
noncomputable def l421 : Cert := (.leaf [1,4,5,12] [7,0,6,8,9,11] 2 0)
noncomputable def l422 : Cert := (.leaf [1,3,10,5,12] [7,0,6,8,9,11] 2 0)
noncomputable def l423 : Cert := (.leaf [1,4,5,12,13] [7,0,6,8,9,11] 0 0)
noncomputable def l424 : Cert := (.leaf [1,4,5,12,13,2] [7,0,6,8,9,11] 0 0)
noncomputable def l425 : Cert := (.leaf [1,3,4,5,12,13] [7,0,6,8,9,11] 1 0)
noncomputable def l426 : Cert := (.leaf [1,4,5,12,13] [7,0,6,8,9,11] 1 0)
noncomputable def l427 : Cert := (.leaf [1,4,5,12,13] [7,0,6,8,9,11] 2 0)
noncomputable def l428 : Cert := (.leaf [1,3,10,5,12,13] [7,0,6,8,9,11] 2 0)
noncomputable def l429 : Cert := (.leaf [1,4,5,12,13] [7,0,6,8,9,11] 3 0)
noncomputable def l430 : Cert := (.leaf [1,3,10,6] [7,0,8,9,11] 0 0)
noncomputable def l440 : Cert := (.leaf [1,4,5,8] [7,0,6,9,11] 0 0)
noncomputable def l441 : Cert := (.leaf [1,3,10,8] [7,0,6,9,11] 0 0)
noncomputable def l442 : Cert := (.leaf [1,4,5,12,8] [7,0,6,9,11] 0 0)
noncomputable def l443 : Cert := (.leaf [1,4,5,12,13,8] [7,0,6,9,11] 0 0)
noncomputable def l444 : Cert := (.leaf [1,4,5,12,13,6,2] [7,0,8,9,11] 0 0)
noncomputable def l445 : Cert := (.leaf [1,4,5,12,13,6,2] [7,0,9,11] 0 0)
noncomputable def l447 : Cert := (.leaf [1,4,5,13,11] [7,2,3,10,12] 2 0)
noncomputable def l448 : Cert := (.leaf [1,3,10,5,11] [7,0,6,8,4] 3 0)
noncomputable def l449 : Cert := (.leaf [1,3,10,5,12,11] [7,0,6,8,4] 3 0)
noncomputable def l451 : Cert := (.leaf [1,4,5,12,13,8] [7,0,9,11] 0 0)
noncomputable def l452 : Cert := (.leaf [1,4,5,6] [7,0,8,9,11] 0 0)
noncomputable def l453 : Cert := (.leaf [1,4,5,12,6] [7,0,8,9,11] 0 0)
noncomputable def d12 : Cert := (.split 9 0 (.leaf [1,2] [7,0,6,8,9] 0 1) (.split 9 3 (.leaf [1,2] [7,0,6,8,9,3,4,5] 0 0) (.split 9 4 (.leaf [1,2] [7,0,6,8,9,4,5] 0 0) (.split 9 5 (.leaf [1,2] [7,0,6,8,9,5] 0 0) (.split 9 6 (.leaf [1,2] [7,0,6,8,9] 0 2) (.split 9 7 (.leaf [1,2] [7,0,6,8,9] 0 0) (.split 9 8 (.leaf [1,2] [7,0,6,8,9] 0 3) (.split 9 10 (.leaf [1,2] [7,0,6,8,9,10,5] 0 0) (.split 9 11 (.leaf [1,2] [7,0,6,8,9,11] 0 0) (.split 9 12 (.leaf [1,2] [7,0,6,8,9,12] 0 0) (.split 9 13 (.leaf [1,2] [7,0,6,8,9,13] 0 1) (.dead 9))))))))))))
noncomputable def d34 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 (.leaf [1,4,5,12,13,6] [7,0,2,3,10] 0 1) (.split 13 8 l159 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d54 : Cert := (.split 5 0 l163 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 (.leaf [1,4,5,6] [7,2,3,10,12] 0 0) (.split 5 8 l166 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d66 : Cert := (.split 12 0 l180 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 (.leaf [1,4,5,12,6] [7,2,3,10,13] 0 0) (.split 12 8 l183 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d67 : Cert := (.split 10 0 d34 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d54 (.split 10 13 d66 (.dead 10))))))))))))
noncomputable def d92 : Cert := (.split 5 0 l202 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 (.leaf [1,3,10,5,6] [7,0,4,11] 0 0) (.split 5 8 l190 (.split 5 9 l191 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d104 : Cert := (.split 12 0 l207 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 (.leaf [1,3,10,5,12,6] [7,0,4,11] 0 0) (.split 12 8 l194 (.split 12 9 l195 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d105 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l192 (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d92 (.split 10 13 d104 (.dead 10))))))))))))
noncomputable def d122 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l192 (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d124 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d105 (.split 13 5 l133 (.split 13 6 (.leaf [1,3,10,5,12,13,6] [7,0,4,11] 0 0) (.split 13 8 l197 (.split 13 9 l198 (.split 13 10 l134 (.split 13 11 d122 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d138 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 (.leaf [1,3,10,5,12,13,6] [7,0,8,9,4,11] 0 0) (.split 13 8 l159 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d158 : Cert := (.split 5 0 l221 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 (.leaf [1,3,10,5,6] [7,0,8,9,4,11] 0 0) (.split 5 8 l166 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d170 : Cert := (.split 12 0 l224 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 (.leaf [1,3,10,5,12,6] [7,0,8,9,4,11] 0 0) (.split 12 8 l183 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d171 : Cert := (.split 10 0 d138 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 (.leaf [1,3,10,6] [7,0,8,9,4,5] 0 0) (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d158 (.split 10 13 d170 (.dead 10))))))))))))
noncomputable def d183 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 (.leaf [1,3,10,5,12,13,6] [7,0,9,4,11] 0 0) (.split 13 8 l233 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d203 : Cert := (.split 5 0 l221 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 (.leaf [1,3,10,5,6] [7,0,9,4,11] 0 0) (.split 5 8 l228 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d215 : Cert := (.split 12 0 l224 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 (.leaf [1,3,10,5,12,6] [7,0,9,4,11] 0 0) (.split 12 8 l231 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d216 : Cert := (.split 10 0 d183 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 (.leaf [1,3,10,6] [7,0,9,4,5] 0 0) (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d203 (.split 10 13 d215 (.dead 10))))))))))))
noncomputable def d221 : Cert := (.split 0 1 d67 (.split 0 3 l81 (.split 0 4 d124 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d171 (.split 0 9 d216 (.split 0 10 l84 (.split 0 11 l136 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d246 : Cert := (.split 5 0 l247 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l248 (.split 5 8 l236 (.split 5 9 l237 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d258 : Cert := (.split 12 0 l253 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l254 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d259 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d246 (.split 10 13 d258 (.dead 10))))))))))))
noncomputable def d281 : Cert := (.split 5 0 l247 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l248 (.split 5 8 l236 (.split 5 9 l237 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d293 : Cert := (.split 12 0 l253 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l254 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d294 : Cert := (.split 10 0 (.leaf [1,4,5,12,13,6] [7,0,2,3,10] 1 1) (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d281 (.split 10 13 d293 (.dead 10))))))))))))
noncomputable def d305 : Cert := (.split 0 1 d294 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l136 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d320 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d322 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d259 (.split 13 5 l133 (.split 13 6 d305 (.split 13 8 l241 (.split 13 9 l242 (.split 13 10 l134 (.split 13 11 d320 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d336 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l271 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d356 : Cert := (.split 5 0 l163 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d368 : Cert := (.split 12 0 l180 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d369 : Cert := (.split 10 0 d336 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d356 (.split 10 13 d368 (.dead 10))))))))))))
noncomputable def d394 : Cert := (.split 5 0 l202 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l279 (.split 5 8 l268 (.split 5 9 l191 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d406 : Cert := (.split 12 0 l207 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l281 (.split 12 8 l270 (.split 12 9 l195 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d407 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l280 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d394 (.split 10 13 d406 (.dead 10))))))))))))
noncomputable def d424 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l280 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d426 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d407 (.split 13 5 l133 (.split 13 6 l255 (.split 13 8 l271 (.split 13 9 l198 (.split 13 10 l134 (.split 13 11 d424 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d440 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l271 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d460 : Cert := (.split 5 0 (.leaf [1,4,5,0,8] [7,2,3,10,12] 0 0) (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l283 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d472 : Cert := (.split 12 0 (.leaf [1,4,5,12,0,8] [7,2,3,10,13] 0 0) (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l285 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d473 : Cert := (.split 10 0 d440 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l284 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d460 (.split 10 13 d472 (.dead 10))))))))))))
noncomputable def d485 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l271 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d505 : Cert := (.split 5 0 (.leaf [1,4,5,0,9] [7,2,3,10,12] 0 0) (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l294 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l301 (.dead 5))))))))))))
noncomputable def d517 : Cert := (.split 12 0 (.leaf [1,4,5,12,0,9] [7,2,3,10,13] 0 0) (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l296 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d518 : Cert := (.split 10 0 d485 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l295 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d505 (.split 10 13 d517 (.dead 10))))))))))))
noncomputable def d523 : Cert := (.split 0 1 d369 (.split 0 3 l81 (.split 0 4 d426 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d473 (.split 0 9 d518 (.split 0 10 l84 (.split 0 11 l136 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d528 : Cert := (.split 6 0 l87 (.split 6 1 d221 (.split 6 3 l88 (.split 6 4 d322 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 d523 (.split 6 10 l91 (.split 6 11 l137 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d540 : Cert := (.split 2 0 l305 (.split 2 4 l8 (.split 2 5 l306 (.split 2 6 l307 (.split 2 7 l9 (.split 2 8 (.leaf [1,3,4] [7,2,8] 1 1) (.split 2 9 l10 (.split 2 10 l309 (.split 2 11 l11 (.split 2 12 l310 (.split 2 13 l311 (.dead 2))))))))))))
noncomputable def d554 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l159 (.split 13 9 l160 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d569 : Cert := (.split 0 1 l143 (.split 0 3 l81 (.split 0 4 l280 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l284 (.split 0 9 l295 (.split 0 10 l84 (.split 0 11 l316 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d585 : Cert := (.split 5 0 l221 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d597 : Cert := (.split 12 0 l224 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d598 : Cert := (.split 10 0 d554 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 d569 (.split 10 7 l27 (.split 10 8 l140 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d585 (.split 10 13 d597 (.dead 10))))))))))))
noncomputable def d623 : Cert := (.split 5 0 l247 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l236 (.split 5 9 l237 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d635 : Cert := (.split 12 0 l253 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d636 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d623 (.split 10 13 d635 (.dead 10))))))))))))
noncomputable def d658 : Cert := (.split 5 0 l247 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l236 (.split 5 9 l237 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d670 : Cert := (.split 12 0 l253 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d671 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d658 (.split 10 13 d670 (.dead 10))))))))))))
noncomputable def d682 : Cert := (.split 0 1 d671 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 (.leaf [1,4,5,12,13,6] [7,0,11] 1 0) (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d688 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d636 (.split 13 5 l133 (.split 13 6 d682 (.split 13 8 l241 (.split 13 9 l242 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d714 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d726 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d727 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d714 (.split 10 13 d726 (.dead 10))))))))))))
noncomputable def d749 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d761 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d762 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d749 (.split 10 13 d761 (.dead 10))))))))))))
noncomputable def d773 : Cert := (.split 0 1 d762 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d795 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l167 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l342 (.dead 5))))))))))))
noncomputable def d807 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l184 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d808 : Cert := (.split 10 0 l160 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l328 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d795 (.split 10 13 d807 (.dead 10))))))))))))
noncomputable def d812 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d727 (.split 13 5 l133 (.split 13 6 d773 (.split 13 8 l271 (.split 13 9 d808 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d839 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 (.leaf [1,4,5] [7,0,6,11] 1 0) (.split 5 6 l275 (.split 5 8 l346 (.split 5 9 l347 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d851 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 (.leaf [1,4,5,12] [7,0,6,11] 1 0) (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l350 (.split 12 9 l351 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d852 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l348 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d839 (.split 10 13 d851 (.dead 10))))))))))))
noncomputable def d863 : Cert := (.split 0 1 d852 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d869 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 (.leaf [1,4,5,12,13] [7,0,6,11] 1 0) (.split 13 5 l133 (.split 13 6 d863 (.split 13 8 l353 (.split 13 9 l354 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d872 : Cert := (.split 6 0 l87 (.split 6 1 d598 (.split 6 3 l88 (.split 6 4 d688 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 d812 (.split 6 10 l91 (.split 6 11 d869 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d886 : Cert := (.split 3 0 l362 (.split 3 1 l116 (.split 3 2 l12 (.split 3 5 l363 (.split 3 6 l364 (.split 3 7 l13 (.split 3 8 (.leaf [1,4,10] [7,2,3,8] 1 1) (.split 3 9 l14 (.split 3 11 l15 (.split 3 12 l366 (.split 3 13 l367 (.dead 3))))))))))))
noncomputable def d889 : Cert := (.split 4 0 l16 (.split 4 1 l17 (.split 4 2 d528 (.split 4 3 d540 (.split 4 6 l18 (.split 4 7 d872 (.split 4 8 l19 (.split 4 9 l20 (.split 4 10 d886 (.split 4 12 l21 (.split 4 13 l22 (.dead 4))))))))))))
noncomputable def d905 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l159 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d925 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d937 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d938 : Cert := (.split 10 0 d905 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d925 (.split 10 13 d937 (.dead 10))))))))))))
noncomputable def d963 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l279 (.split 5 8 l190 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d975 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l281 (.split 12 8 l194 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d976 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l280 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d963 (.split 10 13 d975 (.dead 10))))))))))))
noncomputable def d993 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l280 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d995 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d976 (.split 13 5 l133 (.split 13 6 l255 (.split 13 8 l197 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 d993 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1009 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 l157 (.split 13 5 l133 (.split 13 6 l274 (.split 13 8 l159 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 l161 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1029 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l283 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d1041 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l285 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1042 : Cert := (.split 10 0 d1009 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l284 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1029 (.split 10 13 d1041 (.dead 10))))))))))))
noncomputable def d1066 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l294 (.split 5 8 l228 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l301 (.dead 5))))))))))))
noncomputable def d1078 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l296 (.split 12 8 l231 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1079 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l295 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1066 (.split 10 13 d1078 (.dead 10))))))))))))
noncomputable def d1096 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l295 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d1098 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d1079 (.split 13 5 l133 (.split 13 6 l257 (.split 13 8 l233 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 d1096 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1103 : Cert := (.split 0 1 d938 (.split 0 3 l81 (.split 0 4 d995 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d1042 (.split 0 9 d1098 (.split 0 10 l84 (.split 0 11 l136 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1128 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l236 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d1140 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l239 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1141 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1128 (.split 10 13 d1140 (.dead 10))))))))))))
noncomputable def d1163 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l236 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1175 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l239 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1176 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1163 (.split 10 13 d1175 (.dead 10))))))))))))
noncomputable def d1187 : Cert := (.split 0 1 d1176 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1202 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 l238 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d1204 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d1141 (.split 13 5 l133 (.split 13 6 d1187 (.split 13 8 l241 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 d1202 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1230 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d1242 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1243 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1230 (.split 10 13 d1242 (.dead 10))))))))))))
noncomputable def d1265 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l268 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1277 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l270 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1278 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1265 (.split 10 13 d1277 (.dead 10))))))))))))
noncomputable def d1289 : Cert := (.split 0 1 d1278 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1304 : Cert := (.split 10 0 l161 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 l269 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 l171 (.split 10 13 l186 (.dead 10))))))))))))
noncomputable def d1306 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d1243 (.split 13 5 l133 (.split 13 6 d1289 (.split 13 8 l271 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 d1304 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1311 : Cert := (.split 6 0 l87 (.split 6 1 d1103 (.split 6 3 l88 (.split 6 4 d1204 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 d1306 (.split 6 10 l91 (.split 6 11 l137 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d1323 : Cert := (.split 2 0 l305 (.split 2 4 l8 (.split 2 5 l306 (.split 2 6 l307 (.split 2 7 l9 (.split 2 8 (.leaf [1,3,4] [7,2,8,9] 1 1) (.split 2 9 l10 (.split 2 10 l309 (.split 2 11 l11 (.split 2 12 l310 (.split 2 13 l311 (.dead 2))))))))))))
noncomputable def d1348 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l203 (.dead 5))))))))))))
noncomputable def d1360 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1361 : Cert := (.split 10 0 l157 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l245 (.split 10 7 l27 (.split 10 8 (.leaf [1,4,5,12,13] [7,2,3,10,8,9] 1 1) (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1348 (.split 10 13 d1360 (.dead 10))))))))))))
noncomputable def d1383 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1395 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1396 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1383 (.split 10 13 d1395 (.dead 10))))))))))))
noncomputable def d1407 : Cert := (.split 0 1 d1396 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1429 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d1441 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1442 : Cert := (.split 10 0 l159 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1429 (.split 10 13 d1441 (.dead 10))))))))))))
noncomputable def d1467 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l164 (.split 5 6 l283 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d1479 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l181 (.split 12 5 l128 (.split 12 6 l285 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1480 : Cert := (.split 10 0 l159 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1467 (.split 10 13 d1479 (.dead 10))))))))))))
noncomputable def d1486 : Cert := (.split 0 1 d1442 (.split 0 3 l81 (.split 0 4 l197 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d1480 (.split 0 9 l233 (.split 0 10 l84 (.split 0 11 l388 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1496 : Cert := (.split 6 0 l87 (.split 6 1 d1486 (.split 6 3 l88 (.split 6 4 l241 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 l271 (.split 6 10 l91 (.split 6 11 l353 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d1501 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 d1361 (.split 13 5 l133 (.split 13 6 d1407 (.split 13 8 d1496 (.split 13 9 l371 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1515 : Cert := (.split 3 0 l362 (.split 3 1 l116 (.split 3 2 l12 (.split 3 5 l363 (.split 3 6 l364 (.split 3 7 l13 (.split 3 8 (.leaf [1,4,10] [7,2,3,8,9] 1 1) (.split 3 9 l14 (.split 3 11 l15 (.split 3 12 l366 (.split 3 13 l367 (.dead 3))))))))))))
noncomputable def d1518 : Cert := (.split 4 0 l16 (.split 4 1 l17 (.split 4 2 d1311 (.split 4 3 d1323 (.split 4 6 l18 (.split 4 7 d1501 (.split 4 8 l19 (.split 4 9 l20 (.split 4 10 d1515 (.split 4 12 l21 (.split 4 13 l22 (.dead 4))))))))))))
noncomputable def d1553 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l398 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1565 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l400 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1566 : Cert := (.split 10 0 l274 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1553 (.split 10 13 d1565 (.dead 10))))))))))))
noncomputable def d1577 : Cert := (.split 0 1 d1566 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l256 (.split 0 9 l257 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1599 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l398 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d1611 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l400 (.split 12 5 l128 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1612 : Cert := (.split 10 0 l159 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1599 (.split 10 13 d1611 (.dead 10))))))))))))
noncomputable def d1637 : Cert := (.split 5 0 l331 (.split 5 1 l117 (.split 5 2 l118 (.split 5 3 l119 (.split 5 4 l398 (.split 5 6 l283 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l120 (.split 5 11 l313 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d1649 : Cert := (.split 12 0 l333 (.split 12 1 l125 (.split 12 2 l126 (.split 12 3 l127 (.split 12 4 l400 (.split 12 5 l128 (.split 12 6 l285 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l129 (.split 12 11 l314 (.dead 12))))))))))))
noncomputable def d1650 : Cert := (.split 10 0 l159 (.split 10 1 l124 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1637 (.split 10 13 d1649 (.dead 10))))))))))))
noncomputable def d1656 : Cert := (.split 0 1 d1612 (.split 0 3 l81 (.split 0 4 l197 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d1650 (.split 0 9 l233 (.split 0 10 l84 (.split 0 11 l388 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1666 : Cert := (.split 6 0 l87 (.split 6 1 d1656 (.split 6 3 l88 (.split 6 4 l241 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 l271 (.split 6 10 l91 (.split 6 11 l353 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d1671 : Cert := (.split 13 1 l130 (.split 13 2 l131 (.split 13 3 l132 (.split 13 4 (.leaf [1,4,5,12,13] [7,0,6,8,11] 1 0) (.split 13 5 l133 (.split 13 6 d1577 (.split 13 8 d1666 (.split 13 9 l403 (.split 13 10 l134 (.split 13 11 l315 (.split 13 12 l135 (.dead 13))))))))))))
noncomputable def d1677 : Cert := (.split 4 0 l16 (.split 4 1 l17 (.split 4 2 (.leaf [1,4,2] [7,0,6,8,11] 0 0) (.split 4 3 (.leaf [1,3,4] [7,0,6,8,11] 1 0) (.split 4 6 l18 (.split 4 7 d1671 (.split 4 8 l19 (.split 4 9 l20 (.split 4 10 (.leaf [1,4,10] [7,0,6,8,11] 1 0) (.split 4 12 l21 (.split 4 13 l22 (.dead 4))))))))))))
noncomputable def d1680 : Cert := (.split 8 0 l99 (.split 8 2 d889 (.split 8 3 l100 (.split 8 4 d1518 (.split 8 5 l101 (.split 8 6 l102 (.split 8 7 l103 (.split 8 10 l104 (.split 8 11 d1677 (.split 8 12 l105 (.split 8 13 l106 (.dead 8))))))))))))
noncomputable def d1691 : Cert := (.split 7 1 d1680 (.split 7 3 l94 (.split 7 4 l23 (.split 7 5 l95 (.split 7 6 (.leaf [1,3,10,5,12,13,0,2] [7,6,8,9,4,11] 0 0) (.split 7 8 (.leaf [1,3,10,5,12,13,0,2] [7,8,9,4,11] 0 0) (.split 7 9 (.leaf [1,3,10,5,12,13,0,2] [7,9,4,11] 0 0) (.split 7 10 l96 (.split 7 11 l24 (.split 7 12 l97 (.split 7 13 l98 (.dead 7))))))))))))
noncomputable def d1715 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 l274 (.split 13 8 l159 (.split 13 9 l160 (.split 13 10 l428 (.split 13 11 l161 (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d1730 : Cert := (.split 0 1 l143 (.split 0 3 l81 (.split 0 4 l280 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l430 (.split 0 9 (.leaf [1,3,10,6] [7,0,9,11] 0 0) (.split 0 10 l84 (.split 0 11 l316 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1746 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l167 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d1758 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l184 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1759 : Cert := (.split 10 0 d1715 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 d1730 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1746 (.split 10 13 d1758 (.dead 10))))))))))))
noncomputable def d1786 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l236 (.split 5 9 l237 (.split 5 10 l412 (.split 5 11 (.leaf [1,3,10,5,11] [7,0,6,4] 3 0) (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1798 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l239 (.split 12 9 l240 (.split 12 10 l422 (.split 12 11 (.leaf [1,3,10,5,12,11] [7,0,6,4] 3 0) (.dead 12))))))))))))
noncomputable def d1799 : Cert := (.split 10 0 l274 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1786 (.split 10 13 d1798 (.dead 10))))))))))))
noncomputable def d1810 : Cert := (.split 0 1 d1799 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 (.leaf [1,4,5,12,13,6] [7,0,8,9,11] 1 0) (.split 0 9 (.leaf [1,4,5,12,13,6] [7,0,9,11] 1 0) (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1816 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 d1810 (.split 13 8 l241 (.split 13 9 l242 (.split 13 10 l428 (.split 13 11 (.leaf [1,3,10,5,12,13,11] [7,0,6,4] 3 0) (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d1844 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l440 (.split 5 9 l167 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1856 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l442 (.split 12 9 l184 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1857 : Cert := (.split 10 0 l274 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l441 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1844 (.split 10 13 d1856 (.dead 10))))))))))))
noncomputable def d1868 : Cert := (.split 0 1 d1857 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l444 (.split 0 9 l445 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d1890 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l440 (.split 5 9 l167 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l342 (.dead 5))))))))))))
noncomputable def d1902 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l442 (.split 12 9 l184 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1903 : Cert := (.split 10 0 l160 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l328 (.split 10 7 l27 (.split 10 8 l441 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1890 (.split 10 13 d1902 (.dead 10))))))))))))
noncomputable def d1925 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l440 (.split 5 9 l167 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l447 (.dead 5))))))))))))
noncomputable def d1937 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l442 (.split 12 9 l184 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1938 : Cert := (.split 10 0 l161 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 l441 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1925 (.split 10 13 d1937 (.dead 10))))))))))))
noncomputable def d1940 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 d1868 (.split 13 8 l443 (.split 13 9 d1903 (.split 13 10 l428 (.split 13 11 d1938 (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d1967 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l346 (.split 5 9 l347 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d1979 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l350 (.split 12 9 l351 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d1980 : Cert := (.split 10 0 l274 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d1967 (.split 10 13 d1979 (.dead 10))))))))))))
noncomputable def d1991 : Cert := (.split 0 1 d1980 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l444 (.split 0 9 l445 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d2015 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l346 (.split 5 9 l347 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l447 (.dead 5))))))))))))
noncomputable def d2027 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l350 (.split 12 9 l351 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d2028 : Cert := (.split 10 0 l161 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 l348 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2015 (.split 10 13 d2027 (.dead 10))))))))))))
noncomputable def d2030 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 d1991 (.split 13 8 l353 (.split 13 9 l354 (.split 13 10 l428 (.split 13 11 d2028 (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d2033 : Cert := (.split 6 0 l87 (.split 6 1 d1759 (.split 6 3 l88 (.split 6 4 d1816 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 d1940 (.split 6 10 l91 (.split 6 11 d2030 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d2060 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l412 (.split 5 11 l448 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d2072 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l422 (.split 12 11 l449 (.dead 12))))))))))))
noncomputable def d2073 : Cert := (.split 10 0 l274 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2060 (.split 10 13 d2072 (.dead 10))))))))))))
noncomputable def d2084 : Cert := (.split 0 1 d2073 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l444 (.split 0 9 l445 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d2106 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l412 (.split 5 11 l448 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d2118 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l422 (.split 12 11 l449 (.dead 12))))))))))))
noncomputable def d2119 : Cert := (.split 10 0 l159 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2106 (.split 10 13 d2118 (.dead 10))))))))))))
noncomputable def d2144 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l452 (.split 5 8 l166 (.split 5 9 l369 (.split 5 10 l412 (.split 5 11 l448 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d2156 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l453 (.split 12 8 l183 (.split 12 9 l370 (.split 12 10 l422 (.split 12 11 l449 (.dead 12))))))))))))
noncomputable def d2157 : Cert := (.split 10 0 l159 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l430 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2144 (.split 10 13 d2156 (.dead 10))))))))))))
noncomputable def d2163 : Cert := (.split 0 1 d2119 (.split 0 3 l81 (.split 0 4 l197 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d2157 (.split 0 9 l451 (.split 0 10 l84 (.split 0 11 l388 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d2173 : Cert := (.split 6 0 l87 (.split 6 1 d2163 (.split 6 3 l88 (.split 6 4 l241 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 l443 (.split 6 10 l91 (.split 6 11 l353 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d2178 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 d2084 (.split 13 8 d2173 (.split 13 9 l371 (.split 13 10 l428 (.split 13 11 (.leaf [1,3,10,5,12,13,11] [7,0,6,8,4] 3 0) (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d2208 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l169 (.dead 5))))))))))))
noncomputable def d2220 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d2221 : Cert := (.split 10 0 l274 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l143 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2208 (.split 10 13 d2220 (.dead 10))))))))))))
noncomputable def d2232 : Cert := (.split 0 1 d2221 (.split 0 3 l81 (.split 0 4 l255 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 l444 (.split 0 9 l445 (.split 0 10 l84 (.split 0 11 l334 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d2254 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l222 (.dead 5))))))))))))
noncomputable def d2266 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d2267 : Cert := (.split 10 0 l159 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l327 (.split 10 7 l27 (.split 10 8 l387 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2254 (.split 10 13 d2266 (.dead 10))))))))))))
noncomputable def d2292 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l452 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l290 (.dead 5))))))))))))
noncomputable def d2304 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l453 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d2305 : Cert := (.split 10 0 l159 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l430 (.split 10 7 l27 (.split 10 8 l374 (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2292 (.split 10 13 d2304 (.dead 10))))))))))))
noncomputable def d2311 : Cert := (.split 0 1 d2267 (.split 0 3 l81 (.split 0 4 l197 (.split 0 5 l82 (.split 0 7 l83 (.split 0 8 d2305 (.split 0 9 l451 (.split 0 10 l84 (.split 0 11 l388 (.split 0 12 l85 (.split 0 13 l86 (.dead 0))))))))))))
noncomputable def d2321 : Cert := (.split 6 0 l87 (.split 6 1 d2311 (.split 6 3 l88 (.split 6 4 l241 (.split 6 5 l89 (.split 6 7 l90 (.split 6 9 l443 (.split 6 10 l91 (.split 6 11 l353 (.split 6 12 l92 (.split 6 13 l93 (.dead 6))))))))))))
noncomputable def d2344 : Cert := (.split 5 0 l331 (.split 5 1 l408 (.split 5 2 l409 (.split 5 3 l410 (.split 5 4 l411 (.split 5 6 l275 (.split 5 8 l166 (.split 5 9 l399 (.split 5 10 l412 (.split 5 11 l168 (.split 5 13 l447 (.dead 5))))))))))))
noncomputable def d2356 : Cert := (.split 12 0 l333 (.split 12 1 l417 (.split 12 2 l418 (.split 12 3 l419 (.split 12 4 l420 (.split 12 5 l421 (.split 12 6 l277 (.split 12 8 l183 (.split 12 9 l401 (.split 12 10 l422 (.split 12 11 l185 (.dead 12))))))))))))
noncomputable def d2357 : Cert := (.split 10 0 l161 (.split 10 1 l416 (.split 10 2 l25 (.split 10 3 l26 (.split 10 6 l265 (.split 10 7 l27 (.split 10 8 (.leaf [1,4,5,12,13,11] [7,2,3,10,8,9] 2 1) (.split 10 9 l28 (.split 10 11 l29 (.split 10 12 d2344 (.split 10 13 d2356 (.dead 10))))))))))))
noncomputable def d2359 : Cert := (.split 13 1 l423 (.split 13 2 l424 (.split 13 3 l425 (.split 13 4 l426 (.split 13 5 l427 (.split 13 6 d2232 (.split 13 8 d2321 (.split 13 9 l403 (.split 13 10 l428 (.split 13 11 d2357 (.split 13 12 l429 (.dead 13))))))))))))
noncomputable def d2362 : Cert := (.split 8 0 l99 (.split 8 2 d2033 (.split 8 3 l100 (.split 8 4 d2178 (.split 8 5 l101 (.split 8 6 l102 (.split 8 7 l103 (.split 8 10 l104 (.split 8 11 d2359 (.split 8 12 l105 (.split 8 13 l106 (.dead 8))))))))))))
noncomputable def d2373 : Cert := (.split 7 1 d2362 (.split 7 3 l94 (.split 7 4 l23 (.split 7 5 l95 (.split 7 6 (.leaf [1,4,5,12,13,0,2] [7,6,8,9,11] 0 0) (.split 7 8 (.leaf [1,4,5,12,13,0,2] [7,8,9,11] 0 0) (.split 7 9 (.leaf [1,4,5,12,13,0,2] [7,9,11] 0 0) (.split 7 10 l96 (.split 7 11 l24 (.split 7 12 l97 (.split 7 13 l98 (.dead 7))))))))))))
noncomputable def d2379 : Cert := (.split 4 0 l16 (.split 4 1 l17 (.split 4 2 (.leaf [1,4,2] [7,0,6,8,9,11] 0 0) (.split 4 3 (.leaf [1,3,4] [7,0,6,8,9,11] 1 0) (.split 4 6 l18 (.split 4 7 d2373 (.split 4 8 l19 (.split 4 9 l20 (.split 4 10 (.leaf [1,4,10] [7,0,6,8,9,11] 1 0) (.split 4 12 l21 (.split 4 13 l22 (.dead 4))))))))))))
noncomputable def d2382 : Cert := (.split 9 0 (.leaf [1,4,11,2] [7,0,6,8,9] 0 1) (.split 9 3 (.leaf [1,4,11,2] [7,0,6,8,9,3,10,5] 0 0) (.split 9 4 d1691 (.split 9 5 (.leaf [1,4,11,2] [7,0,6,8,9,5] 0 0) (.split 9 6 (.leaf [1,4,11,2] [7,0,6,8,9] 0 2) (.split 9 7 (.leaf [1,4,11,2] [7,0,6,8,9] 0 0) (.split 9 8 (.leaf [1,4,11,2] [7,0,6,8,9] 0 3) (.split 9 10 (.leaf [1,4,11,2] [7,0,6,8,9,10,5] 0 0) (.split 9 11 d2379 (.split 9 12 (.leaf [1,4,11,2] [7,0,6,8,9,12] 0 0) (.split 9 13 (.leaf [1,4,11,2] [7,0,6,8,9,13] 0 1) (.dead 9))))))))))))
noncomputable def d2394 : Cert := (.split 2 0 (.leaf [1,3,4,11] [7,0,2] 1 1) (.split 2 4 l8 (.split 2 5 (.leaf [1,3,4,11] [7,2,5] 1 0) (.split 2 6 (.leaf [1,3,4,11] [7,2,6] 1 1) (.split 2 7 l9 (.split 2 8 (.leaf [1,3,4,11] [7,2,8,9] 1 1) (.split 2 9 l10 (.split 2 10 (.leaf [1,3,4,11] [7,2,10,5] 1 0) (.split 2 11 l11 (.split 2 12 (.leaf [1,3,4,11] [7,2,12] 1 0) (.split 2 13 (.leaf [1,3,4,11] [7,2,13] 1 0) (.dead 2))))))))))))
noncomputable def d2417 : Cert := (.split 3 0 (.leaf [1,4,11,10] [7,0,2,3] 1 1) (.split 3 1 (.leaf [1,3] [7,2,10,5] 0 0) (.split 3 2 l12 (.split 3 5 (.leaf [1,4,11,10] [7,2,3,5] 1 0) (.split 3 6 (.leaf [1,4,11,10] [7,2,3,6] 1 1) (.split 3 7 l13 (.split 3 8 (.leaf [1,4,11,10] [7,2,3,8,9] 1 1) (.split 3 9 l14 (.split 3 11 l15 (.split 3 12 (.leaf [1,4,11,10] [7,2,3,12] 1 0) (.split 3 13 (.leaf [1,4,11,10] [7,2,3,13] 1 0) (.dead 3))))))))))))
noncomputable def d2421 : Cert := (.split 2 0 (.leaf [1,4,11,10] [7,0,2] 1 1) (.split 2 4 l8 (.split 2 5 (.leaf [1,4,11,10] [7,2,5] 1 0) (.split 2 6 (.leaf [1,4,11,10] [7,2,6] 1 1) (.split 2 7 l9 (.split 2 8 (.leaf [1,4,11,10] [7,2,8,9] 1 1) (.split 2 9 l10 (.split 2 10 d2417 (.split 2 11 l11 (.split 2 12 (.leaf [1,4,11,10] [7,2,12] 1 0) (.split 2 13 (.leaf [1,4,11,10] [7,2,13] 1 0) (.dead 2))))))))))))
noncomputable def d2424 : Cert := (.split 11 0 (.leaf [1,4,11,0,6,8] [7,2,3,10,5] 0 0) (.split 11 1 (.leaf [1,4,11] [7,2,3,10,5] 0 0) (.split 11 2 d2382 (.split 11 3 d2394 (.split 11 4 (.leaf [1,4,11] [7,2,3,10,5] 1 0) (.split 11 6 (.leaf [1,4,11,6,8] [7,2,3,10,5] 0 0) (.split 11 8 (.leaf [1,4,11,8] [7,2,3,10,5] 0 0) (.split 11 9 (.leaf [1,4,11,9] [7,2,3,10,5] 0 0) (.split 11 10 d2421 (.split 11 12 (.leaf [1,4,11,12,13,0,6,8] [7,2,3,10,5] 0 0) (.split 11 13 (.leaf [1,4,11,13,0,6,8] [7,2,3,10,5] 0 0) (.dead 11))))))))))))
noncomputable def d2439 : Cert := (.split 4 0 l16 (.split 4 1 l17 (.split 4 2 (.leaf [1,11,5,12,13,0,6,8] [7,2,3,4] 0 1) (.split 4 3 (.leaf [1,11,5,12,13,0,6,8] [7,2,3,4] 0 2) (.split 4 6 l18 (.split 4 7 (.leaf [1,11,5,12,13,0,6,8] [7,2,3,4] 0 0) (.split 4 8 l19 (.split 4 9 l20 (.split 4 10 (.leaf [1,11,5,12,13,0,6,8] [7,2,3,4,10] 0 3) (.split 4 12 l21 (.split 4 13 l22 (.dead 4))))))))))))
noncomputable def d2442 : Cert := (.split 1 0 (.leaf [1,0,6,8] [7,2,3,4,5] 0 0) (.split 1 2 d12 (.split 1 5 (.leaf [1,5,12,13,0,6,8] [7,2,3,4,11] 0 0) (.split 1 6 (.leaf [1,6,8] [7,2,3,4,5] 0 0) (.split 1 7 d2424 (.split 1 8 (.leaf [1,8] [7,2,3,4,5] 0 0) (.split 1 9 (.leaf [1,9] [7,2,3,4,5] 0 0) (.split 1 10 (.leaf [1,10,5,12,13,0,6,8] [7,2,3,4,11] 0 0) (.split 1 11 d2439 (.split 1 12 (.leaf [1,12,13,0,6,8] [7,2,3,4,5] 0 0) (.split 1 13 (.leaf [1,13,0,6,8] [7,2,3,4,5] 0 0) (.dead 1))))))))))))
noncomputable def cert : Cert := d2442

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 1 7 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29809_aux

theorem PEqualNP.Outside.L_lib_29809 : let N : List (List ℕ) := [[2, 6], [3, 4], [1, 3], [4, 10], [5, 11], [7, 12], [2, 8], [0, 2], [1, 9], [1, 2], [4, 5], [5, 7], [7, 13], [0, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29809_aux.sound 14 PEqualNP.Outside.L_lib_29809_aux.NN 1 7 PEqualNP.Outside.L_lib_29809_aux.arcs PEqualNP.Outside.L_lib_29809_aux.cert (by decide) PEqualNP.Outside.L_lib_29809_aux.ok
