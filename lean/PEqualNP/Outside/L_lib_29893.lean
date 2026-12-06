import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29893_aux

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

def NN : List (List ℕ) := [[1, 2], [2, 9], [3, 11], [4, 12], [5, 13], [7, 14], [4, 5], [8, 15], [0, 2], [3, 10], [2, 3], [3, 4], [4, 6], [5, 7], [7, 8], [0, 8]]

def arcs : List ℕ := [1,2,34,41,67,75,100,108,133,141,167,174,196,197,232,239,256,258,291,298,322,323,355,356,388,390,421,423,455,456,480,488]

noncomputable def l0 : Cert := (.leaf [1,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l1 : Cert := (.leaf [1,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0)
noncomputable def l2 : Cert := (.leaf [1,7,15,0] [6,4,5,14,8,2,3] 0 1)
noncomputable def l3 : Cert := (.leaf [1,11,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0)
noncomputable def l4 : Cert := (.leaf [1,13,7,15,0] [6,4,5,14,8,2,3] 0 1)
noncomputable def l5 : Cert := (.leaf [1,15,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l6 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2] 0 1)
noncomputable def l7 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2] 0 0)
noncomputable def l8 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2] 0 3)
noncomputable def l9 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,10] 0 4)
noncomputable def l10 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,12] 0 0)
noncomputable def l11 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2] 0 2)
noncomputable def l12 : Cert := (.leaf [1,9,3,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l13 : Cert := (.leaf [1,9,3] [6,4,5,7,8,2,11] 0 1)
noncomputable def l14 : Cert := (.leaf [1,9,3,7,15,0] [6,4,5,14,8,2,11] 0 1)
noncomputable def l15 : Cert := (.leaf [1,9,3] [6,4,5,7,8,2,11] 1 1)
noncomputable def l16 : Cert := (.leaf [1,9,3,10] [6,4,5,7,8,2,11] 2 1)
noncomputable def l17 : Cert := (.leaf [1,9,3,13,7,15,0] [6,4,5,14,8,2,11] 0 1)
noncomputable def l18 : Cert := (.leaf [1,9,3,15,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l19 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,3,12] 1 0)
noncomputable def l20 : Cert := (.leaf [1,2,3,4,13,7,8] [6,5] 1 0)
noncomputable def l21 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,9,3,12] 1 0)
noncomputable def l22 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,10,3,12] 1 0)
noncomputable def l23 : Cert := (.leaf [1,2,3,4,13,7,8] [6,5,12] 1 0)
noncomputable def l24 : Cert := (.leaf [1,2,11,4,5,7,8] [6,3,12] 1 0)
noncomputable def l25 : Cert := (.leaf [1,2,11,4,5,7,8] [6,9,3,12] 1 0)
noncomputable def l26 : Cert := (.leaf [1,2,11,4,5,7,8] [6,10,3,12] 1 0)
noncomputable def l27 : Cert := (.leaf [1,2,3,4,5,7,8] [6,12] 1 0)
noncomputable def l28 : Cert := (.leaf [1,2,11,4,13,7,15,0] [6,5,14,8,3,12] 0 0)
noncomputable def l29 : Cert := (.leaf [1,2,3,4,13,7,15,0] [6,5,14,8] 0 1)
noncomputable def l30 : Cert := (.leaf [1,2,3,4,13,7,15,0] [6,5,14,8] 0 0)
noncomputable def l31 : Cert := (.leaf [1,2,11,4,13,7,15,0] [6,5,14,8,9,3,12] 0 0)
noncomputable def l32 : Cert := (.leaf [1,2,11,4,13,7,15,0] [6,5,14,8,10,3,12] 0 0)
noncomputable def l33 : Cert := (.leaf [1,2,3,4,13,7,15,0] [6,5,14,8,12] 0 0)
noncomputable def l34 : Cert := (.leaf [1,2,3,4,13,7,15,0] [6,5,14,8] 0 2)
noncomputable def l35 : Cert := (.leaf [1,9,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l36 : Cert := (.leaf [1,9] [6,4,5,7,8,2,3] 0 1)
noncomputable def l37 : Cert := (.leaf [1,9,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0)
noncomputable def l38 : Cert := (.leaf [1,9,7,15,0] [6,4,5,14,8,2,3] 0 1)
noncomputable def l39 : Cert := (.leaf [1,9,11,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0)
noncomputable def l40 : Cert := (.leaf [1,9,13,7,15,0] [6,4,5,14,8,2,3] 0 1)
noncomputable def l41 : Cert := (.leaf [1,9,15,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l50 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11] 0 4)
noncomputable def l51 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11] 0 1)
noncomputable def l52 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11] 0 0)
noncomputable def l53 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11] 0 3)
noncomputable def l54 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11,10] 0 4)
noncomputable def l55 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11,12] 0 0)
noncomputable def l56 : Cert := (.leaf [1,9,3,4,13,7,15,0] [6,5,14,8,2,11] 0 2)
noncomputable def l57 : Cert := (.leaf [1,9,3,12,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l58 : Cert := (.leaf [1,9,3,12] [6,4,5,7,8,2,11] 0 1)
noncomputable def l59 : Cert := (.leaf [1,9,3,12] [6,4,5,7,8,2,11] 2 1)
noncomputable def l60 : Cert := (.leaf [1,9,3,12,7,15,0] [6,4,5,14,8,2,11] 0 1)
noncomputable def l61 : Cert := (.leaf [1,9,3,12] [6,4,5,7,8,2,11] 1 1)
noncomputable def l62 : Cert := (.leaf [1,9,3,12,10] [6,4,5,7,8,2,11] 2 1)
noncomputable def l63 : Cert := (.leaf [1,9,3,12,13,7,15,0] [6,4,5,14,8,2,11] 0 1)
noncomputable def l64 : Cert := (.leaf [1,9,3,12,15,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l65 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,14,3,12] 1 0)
noncomputable def l66 : Cert := (.leaf [1,2,3,4,13,7,8] [6,5,14] 1 1)
noncomputable def l67 : Cert := (.leaf [1,2,3,4,13,7,8] [6,5,14] 1 0)
noncomputable def l68 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,14,9,3,12] 1 0)
noncomputable def l69 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,14,10,3,12] 1 0)
noncomputable def l70 : Cert := (.leaf [1,2,3,4,13,7,8] [6,5,14,12] 1 0)
noncomputable def l92 : Cert := (.leaf [1,9,10,5,14,8] [6,4,13,7,15,0,2,3] 0 1)
noncomputable def l115 : Cert := (.leaf [1,9,3,12,8,0] [6,4,5,14,2,11] 0 1)
noncomputable def l130 : Cert := (.leaf [1,2,3,12] [6,5,7] 1 1)
noncomputable def l133 : Cert := (.leaf [1,2,3,12] [6,5,7,14] 1 2)
noncomputable def l134 : Cert := (.leaf [1,2,3,12] [6,4,5,7,8] 1 1)
noncomputable def l135 : Cert := (.leaf [1,2,3,12] [6,5,7,8] 1 2)
noncomputable def l136 : Cert := (.leaf [1,2,3,12] [6,4,5,7,8,11] 1 1)
noncomputable def l137 : Cert := (.leaf [1,2,3,12] [6,4,13,7,8] 1 2)
noncomputable def l138 : Cert := (.leaf [1,2,3,12] [6,5,7,8,15] 1 3)
noncomputable def l139 : Cert := (.leaf [1,2,3,12] [6,5,7,15] 1 1)
noncomputable def l142 : Cert := (.leaf [1,2,3,12] [6,5,7,15,14] 1 2)
noncomputable def l152 : Cert := (.leaf [1,2,3,12,5,14] [6,4,13,7,8] 1 1)
noncomputable def l153 : Cert := (.leaf [1,2,3,12,5,14] [6,4,13,7,8] 1 3)
noncomputable def l154 : Cert := (.leaf [1,2,3,12,5,14] [6,4,13,7,8,11] 1 1)
noncomputable def l155 : Cert := (.leaf [1,2,3,12,5,14] [6,4,13,7,8] 1 2)
noncomputable def l156 : Cert := (.leaf [1,2,3,12,5,14] [6,4,13,7,8,15] 1 4)
noncomputable def l159 : Cert := (.leaf [1,2,3,12,11] [6,4,5,7,8,0] 2 1)
noncomputable def l160 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,0] 2 1)
noncomputable def l161 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,0] 2 0)
noncomputable def l162 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,0] 2 2)
noncomputable def l166 : Cert := (.leaf [1,2,3,12,11] [6,4,13,7,8,0] 2 2)
noncomputable def l167 : Cert := (.leaf [1,2,3,12,11] [6,5,14,8,0] 2 2)
noncomputable def l168 : Cert := (.leaf [1,2,3,12,11] [6,5,7,15,0] 2 3)
noncomputable def l171 : Cert := (.leaf [1,9,3,12,11] [6,5,7,8,2] 2 2)
noncomputable def l173 : Cert := (.leaf [1,9,3,12,11] [6,5,7,8,2,15] 2 3)
noncomputable def l180 : Cert := (.leaf [1,2,3,12,11] [6,4,5,7,8] 2 1)
noncomputable def l181 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8] 2 2)
noncomputable def l182 : Cert := (.leaf [1,2,3,12,11] [6,4,13,7,8] 2 2)
noncomputable def l183 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,15] 2 3)
noncomputable def l188 : Cert := (.leaf [1,2] [6,4,5,7,8,11] 0 1)
noncomputable def l189 : Cert := (.leaf [1,2,9,10] [6,4,5,7,8,11] 1 1)
noncomputable def l203 : Cert := (.leaf [1,2,3,12,14] [6,5,7,8,0] 1 3)
noncomputable def l209 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,10,2,11] 0 1)
noncomputable def l210 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,5,2,11] 0 1)
noncomputable def l212 : Cert := (.leaf [1,9,3,12,14,7,15,0] [6,4,5,8,2,11] 0 1)
noncomputable def l219 : Cert := (.leaf [1,2,3,12,14] [6,5,7,8] 1 2)
noncomputable def l222 : Cert := (.leaf [1,2,3,12,14] [6,5,7,8,15] 1 3)
noncomputable def l223 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,13,10,2,11] 0 1)
noncomputable def l242 : Cert := (.leaf [1,2,11,0] [6,4,5,14] 0 1)
noncomputable def l243 : Cert := (.leaf [1,2,11] [6,4,5,14] 0 1)
noncomputable def l244 : Cert := (.leaf [1,2,11,7,8] [6,4,5,14] 1 1)
noncomputable def l245 : Cert := (.leaf [1,2,11,9,10] [6,4,5,14] 1 1)
noncomputable def l246 : Cert := (.leaf [1,2,11,13,7,8] [6,4,5,14] 1 1)
noncomputable def l247 : Cert := (.leaf [1,2,11,15,0] [6,4,5,14] 0 1)
noncomputable def l249 : Cert := (.leaf [1,2,3,12,8] [6,4,5,14] 1 1)
noncomputable def l252 : Cert := (.leaf [1,2,0] [6,4,5,14,11] 0 1)
noncomputable def l253 : Cert := (.leaf [1,2] [6,4,5,14,11] 0 1)
noncomputable def l254 : Cert := (.leaf [1,2,4,13,7,8] [6,5,14,11,3,12] 1 0)
noncomputable def l255 : Cert := (.leaf [1,2,7,8] [6,4,5,14,11] 1 1)
noncomputable def l256 : Cert := (.leaf [1,2,9,10] [6,4,5,14,11] 1 1)
noncomputable def l257 : Cert := (.leaf [1,2,13,7,8] [6,4,5,14,11] 1 1)
noncomputable def l258 : Cert := (.leaf [1,2,15,0] [6,4,5,14,11] 0 1)
noncomputable def l271 : Cert := (.leaf [1,2,3,12,8] [6,4,5,14,11] 1 1)
noncomputable def l281 : Cert := (.leaf [1,2,3,4,0] [6,5,14,13] 0 1)
noncomputable def l282 : Cert := (.leaf [1,2,3,4] [6,5,14,13] 0 1)
noncomputable def l283 : Cert := (.leaf [1,2,3,4,7,8] [6,5,14,13] 1 1)
noncomputable def l285 : Cert := (.leaf [1,2,3,4,10] [6,5,14,13] 1 1)
noncomputable def l286 : Cert := (.leaf [1,2,3,4,15,0] [6,5,14,13] 0 1)
noncomputable def l297 : Cert := (.leaf [1,2,3,12,8] [6,5,14,13] 1 1)
noncomputable def l301 : Cert := (.leaf [1,2,3,12] [6,4] 1 0)
noncomputable def l302 : Cert := (.leaf [1,2,3,12] [6,4,9,10] 1 0)
noncomputable def l303 : Cert := (.leaf [1,2,3,12] [6,4,10] 1 0)
noncomputable def l304 : Cert := (.leaf [1,2,3,12] [6,4,11] 1 1)
noncomputable def l305 : Cert := (.leaf [1,2,3,12] [6,4,5,7] 1 1)
noncomputable def l306 : Cert := (.leaf [1,2,3,12] [6,5,7] 1 0)
noncomputable def l307 : Cert := (.leaf [1,2,3,12] [6,5,7,9,10] 1 0)
noncomputable def l308 : Cert := (.leaf [1,2,3,12] [6,5,7,10] 1 0)
noncomputable def l309 : Cert := (.leaf [1,2,3,12] [6,4,5,7,11] 1 1)
noncomputable def l310 : Cert := (.leaf [1,2,3,12] [6,4,13,7] 1 2)
noncomputable def l311 : Cert := (.leaf [1,2,3,12] [6,4,13] 1 1)
noncomputable def l312 : Cert := (.leaf [1,2,3,12] [6,4,13] 1 0)
noncomputable def l313 : Cert := (.leaf [1,2,3,12] [6,4,13,9,10] 1 0)
noncomputable def l314 : Cert := (.leaf [1,2,3,12] [6,4,13,10] 1 0)
noncomputable def l315 : Cert := (.leaf [1,2,3,12] [6,4,13,11] 1 1)
noncomputable def l316 : Cert := (.leaf [1,2,3,12] [6,4,5,7,15] 1 1)
noncomputable def l317 : Cert := (.leaf [1,2,3,12] [6,5,7,15] 1 0)
noncomputable def l318 : Cert := (.leaf [1,2,3,12] [6,5,7,15] 1 2)
noncomputable def l319 : Cert := (.leaf [1,2,3,12] [6,5,7,15,9,10] 1 0)
noncomputable def l320 : Cert := (.leaf [1,2,3,12] [6,5,7,15,10] 1 0)
noncomputable def l321 : Cert := (.leaf [1,2,3,12] [6,4,5,7,15,11] 1 1)
noncomputable def l322 : Cert := (.leaf [1,2,3,12] [6,4,13,7,15] 1 2)
noncomputable def l326 : Cert := (.leaf [1,9,3,5,14,8] [6,4,13,7,15,0,2,11] 0 1)
noncomputable def l327 : Cert := (.leaf [1,9,3,8] [6,4,5,7,15,0,2,11] 0 1)
noncomputable def l328 : Cert := (.leaf [1,9,3,14,8] [6,4,5,7,15,0,2,11] 0 1)
noncomputable def l332 : Cert := (.leaf [1,2] [6,4,5,7,8,0,3] 0 1)
noncomputable def l333 : Cert := (.leaf [1,2,9,10] [6,4,5,7,8,0,3] 1 1)
noncomputable def l334 : Cert := (.leaf [1,2,11,4] [6,5,7,8,0,3,12] 0 0)
noncomputable def l335 : Cert := (.leaf [1,2,11,4] [6,5,7,8,0,3,12] 1 0)
noncomputable def l336 : Cert := (.leaf [1,2,11,4,8] [6,5,7,15,0,3,12] 0 0)
noncomputable def l337 : Cert := (.leaf [1,2,11,4,14,8] [6,5,7,15,0,3,12] 0 0)
noncomputable def l344 : Cert := (.leaf [1,2,11,4,13,7] [6,5,14,8,0,3,12] 0 0)
noncomputable def l345 : Cert := (.leaf [1,2,11,4,13,7] [6,5,14,8,0,3,12] 1 0)
noncomputable def l346 : Cert := (.leaf [1,2,11] [6,4,5,7,8,0,3] 0 1)
noncomputable def l347 : Cert := (.leaf [1,2,11,9,10] [6,4,5,7,8,0,3] 1 1)
noncomputable def l348 : Cert := (.leaf [1,2,11,4,13] [6,5,7,8,0,3,12] 0 0)
noncomputable def l349 : Cert := (.leaf [1,2,11,4,13] [6,5,7,8,0,3,12] 1 0)
noncomputable def l350 : Cert := (.leaf [1,2,11,4,13,8] [6,5,7,15,0,3,12] 0 0)
noncomputable def l351 : Cert := (.leaf [1,2,11,4,13,14,8] [6,5,7,15,0,3,12] 0 0)
noncomputable def l354 : Cert := (.leaf [1,2,11,4,13,7,15] [6,5,14,8,0,3,12] 0 0)
noncomputable def l356 : Cert := (.leaf [1,2,11,4,5,14] [6,8,0,3,12] 0 0)
noncomputable def l357 : Cert := (.leaf [1,2,0] [6,4,5,7,15,3] 0 1)
noncomputable def l358 : Cert := (.leaf [1,2,11,4,0] [6,5,7,15,3,12] 0 0)
noncomputable def l359 : Cert := (.leaf [1,2,11,0] [6,4,5,7,15,3] 0 1)
noncomputable def l360 : Cert := (.leaf [1,2,11,4,13,0] [6,5,7,15,3,12] 0 0)
noncomputable def l362 : Cert := (.leaf [1,2,3] [6,4,12] 1 1)
noncomputable def l363 : Cert := (.leaf [1,2,3] [6,5,7,12] 1 0)
noncomputable def l365 : Cert := (.leaf [1,2,3] [6,4,13,12] 1 1)
noncomputable def l367 : Cert := (.leaf [1,2,11,4,15,8] [6,5,7,0,3,12] 0 0)
noncomputable def l368 : Cert := (.leaf [1,2,11,15,8] [6,4,5,7,0,3] 0 1)
noncomputable def l369 : Cert := (.leaf [1,2,11,4,13,15,8] [6,5,7,0,3,12] 0 0)
noncomputable def l371 : Cert := (.leaf [1,2,11,7,0] [6,4,13,3] 0 1)
noncomputable def l373 : Cert := (.leaf [1,2,11,13,5,14] [6,4,7,0,3] 0 1)
noncomputable def l377 : Cert := (.leaf [1,2,11,4,15,0] [6,5,7,3,12] 0 0)
noncomputable def l378 : Cert := (.leaf [1,2,11,15,0] [6,4,5,7,3] 0 1)
noncomputable def l379 : Cert := (.leaf [1,2,11,4,13,15,0] [6,5,7,3,12] 0 0)
noncomputable def l381 : Cert := (.leaf [1,2,11,7,8] [6,4,13,3] 0 1)
noncomputable def l382 : Cert := (.leaf [1,9,3,4] [6,5,7,8,2,11,13] 2 1)
noncomputable def l383 : Cert := (.leaf [1,9,3,4,7] [6,5,14,8,2,11,13] 2 1)
noncomputable def l384 : Cert := (.leaf [1,9,3,4,5,14] [6,2,11,13,7,8] 0 1)
noncomputable def l387 : Cert := (.leaf [1,2,11,4,12] [6,5,7,15,3] 1 0)
noncomputable def l390 : Cert := (.leaf [1,2,11,4,13,12] [6,5,7,15,3] 1 0)
noncomputable def l397 : Cert := (.leaf [1,2,3,11] [6,5,7,12] 2 0)
noncomputable def l404 : Cert := (.leaf [1,2,3] [6,5,7,15,12] 1 0)
noncomputable def l406 : Cert := (.leaf [1,2,3,11] [6,5,7,15,12] 2 0)
noncomputable def l407 : Cert := (.leaf [1,2,3,4,0] [6,5,7,15,12] 0 0)
noncomputable def l409 : Cert := (.leaf [1,2,11,0] [6,5,7,15,12] 0 0)
noncomputable def l413 : Cert := (.leaf [1,2,3,4,13,0] [6,5,7,15,12] 0 0)
noncomputable def l428 : Cert := (.leaf [1,2,11,7,8] [6,4,13,12] 0 1)
noncomputable def l440 : Cert := (.leaf [1,2,3] [6,5,7,8,0,12] 1 0)
noncomputable def l441 : Cert := (.leaf [1,2,3,11] [6,5,7,8,0,12] 2 0)
noncomputable def l442 : Cert := (.leaf [1,2,3,4] [6,5,7,8,0,12] 0 0)
noncomputable def l443 : Cert := (.leaf [1,2,3,4] [6,5,7,8,0,12] 1 0)
noncomputable def l444 : Cert := (.leaf [1,2,3,4] [6,5,7,8,0,12] 2 0)
noncomputable def l445 : Cert := (.leaf [1,2,3,4,8] [6,5,7,15,0,12] 0 0)
noncomputable def l446 : Cert := (.leaf [1,2,3,4,14,8] [6,5,7,15,0,12] 0 0)
noncomputable def l453 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0,12] 0 0)
noncomputable def l455 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0,12] 2 0)
noncomputable def l456 : Cert := (.leaf [1,2,11] [6,5,7,8,0,12] 0 0)
noncomputable def l457 : Cert := (.leaf [1,2,11,9,10] [6,5,7,8,0,12] 1 0)
noncomputable def l458 : Cert := (.leaf [1,2,3,4,13] [6,5,7,8,0,12] 0 0)
noncomputable def l459 : Cert := (.leaf [1,2,3,4,13] [6,5,7,8,0,12] 1 0)
noncomputable def l460 : Cert := (.leaf [1,2,3,4,13] [6,5,7,8,0,12] 2 0)
noncomputable def l461 : Cert := (.leaf [1,2,3,4,13,8] [6,5,7,15,0,12] 0 0)
noncomputable def l462 : Cert := (.leaf [1,2,3,4,13,14,8] [6,5,7,15,0,12] 0 0)
noncomputable def l465 : Cert := (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,12] 0 0)
noncomputable def l467 : Cert := (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,12] 2 0)
noncomputable def l473 : Cert := (.leaf [1,9,3,4,7,0] [6,5,14,8,2,11,13] 0 1)
noncomputable def l478 : Cert := (.leaf [1,2,3,4,15,0] [6,5,7,12] 0 0)
noncomputable def l479 : Cert := (.leaf [1,2,11,15,0] [6,5,7,12] 0 0)
noncomputable def l480 : Cert := (.leaf [1,2,3,4,13,15,0] [6,5,7,12] 0 0)
noncomputable def l482 : Cert := (.leaf [1,9,3,4,7,12] [6,5,14,8,2,11,13] 3 1)
noncomputable def l483 : Cert := (.leaf [1,9,3,4,12] [6,5,7,8,2,11,13] 3 1)
noncomputable def l518 : Cert := (.leaf [1,9,3,12,5,14] [6,4,13,7,8,2,11] 0 1)
noncomputable def l535 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7,15,0] 1 1)
noncomputable def l536 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,0] 1 1)
noncomputable def l537 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,0] 1 0)
noncomputable def l538 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,0] 1 2)
noncomputable def l541 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7,15,0,11] 1 1)
noncomputable def l542 : Cert := (.leaf [1,2,3,12,8] [6,4,13,7,15,0] 1 2)
noncomputable def l543 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,0,14] 1 2)
noncomputable def l544 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,0] 1 3)
noncomputable def l545 : Cert := (.leaf [1,9,3,12,8,0] [6,4,2,11] 0 1)
noncomputable def l546 : Cert := (.leaf [1,2,3,12,8] [6,4] 1 0)
noncomputable def l547 : Cert := (.leaf [1,2,3,12,8] [6,4,9,10] 1 0)
noncomputable def l548 : Cert := (.leaf [1,2,3,12,8] [6,4,10] 1 0)
noncomputable def l549 : Cert := (.leaf [1,2,3,12,8] [6,4,11] 1 1)
noncomputable def l550 : Cert := (.leaf [1,9,3,12,8,0] [6,4,5,2,11] 0 1)
noncomputable def l551 : Cert := (.leaf [1,2,3,12,8] [6,4,5] 1 1)
noncomputable def l552 : Cert := (.leaf [1,2,3,12,8] [6,4,5,11] 1 1)
noncomputable def l553 : Cert := (.leaf [1,2,3,12,8] [6,5,13] 1 1)
noncomputable def l554 : Cert := (.leaf [1,9,3,12,8,0] [6,4,5,7,2,11] 0 1)
noncomputable def l555 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7] 1 1)
noncomputable def l556 : Cert := (.leaf [1,2,3,12,8] [6,5,7] 1 1)
noncomputable def l557 : Cert := (.leaf [1,2,3,12,8] [6,5,7] 1 0)
noncomputable def l558 : Cert := (.leaf [1,2,3,12,8] [6,5,7,9,10] 1 0)
noncomputable def l559 : Cert := (.leaf [1,2,3,12,8] [6,5,7,10] 1 0)
noncomputable def l560 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7,11] 1 1)
noncomputable def l561 : Cert := (.leaf [1,2,3,12,8] [6,4,13,7] 1 2)
noncomputable def l562 : Cert := (.leaf [1,2,3,12,8] [6,5,7,14] 1 2)
noncomputable def l564 : Cert := (.leaf [1,9,3,12,8,0] [6,4,13,2,11] 0 1)
noncomputable def l565 : Cert := (.leaf [1,2,3,12,8] [6,4,13] 1 1)
noncomputable def l566 : Cert := (.leaf [1,2,3,12,8] [6,4,13] 1 0)
noncomputable def l567 : Cert := (.leaf [1,2,3,12,8] [6,4,13,9,10] 1 0)
noncomputable def l568 : Cert := (.leaf [1,2,3,12,8] [6,4,13,10] 1 0)
noncomputable def l569 : Cert := (.leaf [1,2,3,12,8] [6,4,13,11] 1 1)
noncomputable def l570 : Cert := (.leaf [1,9,3,12,8,0] [6,4,5,7,15,2,11] 0 1)
noncomputable def l571 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7,15] 1 1)
noncomputable def l572 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15] 1 1)
noncomputable def l573 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15] 1 0)
noncomputable def l574 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15] 1 2)
noncomputable def l575 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,9,10] 1 0)
noncomputable def l576 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,10] 1 0)
noncomputable def l577 : Cert := (.leaf [1,2,3,12,8] [6,4,5,7,15,11] 1 1)
noncomputable def l578 : Cert := (.leaf [1,2,3,12,8] [6,4,13,7,15] 1 2)
noncomputable def l579 : Cert := (.leaf [1,2,3,12,8] [6,5,7,15,14] 1 2)
noncomputable def l580 : Cert := (.leaf [1,2,11,4,8] [6,5,7,15,0,3,12] 1 0)
noncomputable def l581 : Cert := (.leaf [1,2,11,4,14,8] [6,5,7,15,0,3,12] 1 0)
noncomputable def l584 : Cert := (.leaf [1,2,11,4,5,7,8] [6,0,3,12] 1 0)
noncomputable def l585 : Cert := (.leaf [1,2,11,4,5,14,8] [6,7,15,0,3,12] 1 0)
noncomputable def l586 : Cert := (.leaf [1,2,11,4,5,14,8] [6,13,7,15,0,3,12] 1 0)
noncomputable def l587 : Cert := (.leaf [1,2,11,4,5,7,8] [6,15,0,3,12] 1 0)
noncomputable def l588 : Cert := (.leaf [1,2,11,4,13,8] [6,5,7,15,0,3,12] 1 0)
noncomputable def l589 : Cert := (.leaf [1,2,11,4,13,14,8] [6,5,7,15,0,3,12] 1 0)
noncomputable def l592 : Cert := (.leaf [1,5,14] [6,4,13,7,8,0,3] 0 1)
noncomputable def l593 : Cert := (.leaf [1,14] [6,4,5,7,8,0,3] 0 1)
noncomputable def l594 : Cert := (.leaf [1,9,3,5,14] [6,4,13,7,8,2,11] 0 1)
noncomputable def l595 : Cert := (.leaf [1,9,3,14] [6,4,5,7,8,2,11] 0 1)
noncomputable def l596 : Cert := (.leaf [1,9,5,14] [6,4,13,7,8,0,3] 0 1)
noncomputable def l597 : Cert := (.leaf [1,9,14] [6,4,5,7,8,0,3] 0 1)
noncomputable def l598 : Cert := (.leaf [1,2,11,4,5] [6,14,8,0,3,12] 0 0)
noncomputable def l599 : Cert := (.leaf [1,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l600 : Cert := (.leaf [1,12,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l601 : Cert := (.leaf [1,9,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l602 : Cert := (.leaf [1,9,12,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l604 : Cert := (.leaf [1,2,11,4,15,8] [6,5,7,0,3,12] 1 0)
noncomputable def l606 : Cert := (.leaf [1,2,11,15,8] [6,4,5,7,0,3] 1 1)
noncomputable def l607 : Cert := (.leaf [1,2,11,4,13,15,8] [6,5,7,0,3,12] 1 0)
noncomputable def l616 : Cert := (.leaf [1,2,11,7,15,0] [6,4,5,14,8] 0 1)
noncomputable def l619 : Cert := (.leaf [1,2,11,7,8] [6,4,13,12] 1 1)
noncomputable def l622 : Cert := (.leaf [1,2,11,4,13,7,12] [6,5,14,8,0,3] 3 0)
noncomputable def l623 : Cert := (.leaf [1,2,3,8] [6,5,7,12] 1 0)
noncomputable def l632 : Cert := (.leaf [1,2,4,5] [6,11,3,12] 0 0)
noncomputable def l633 : Cert := (.leaf [1,2,7,8] [6,11,3,12] 1 0)
noncomputable def l634 : Cert := (.leaf [1,2,13,5] [6,11,3,12] 0 0)
noncomputable def l635 : Cert := (.leaf [1,2,15,0] [6,11,3,12] 0 0)
noncomputable def l642 : Cert := (.leaf [1,2,11,7,8] [6,4,13,3] 1 1)
noncomputable def l643 : Cert := (.leaf [1,2,3,4] [6,5,7,12] 2 0)
noncomputable def l645 : Cert := (.leaf [1,2,3,4,13] [6,5,7,12] 2 0)
noncomputable def l649 : Cert := (.leaf [1,9,3,4,5] [6,2,11,7,8] 0 1)
noncomputable def l650 : Cert := (.leaf [1,9,3,4,5] [6,2,11,15,0] 0 1)
noncomputable def l651 : Cert := (.leaf [1,9,3,4,5] [6,11,7,8,2] 0 1)
noncomputable def l654 : Cert := (.leaf [1,2,11,4,13,7,15,12] [6,5,14,8,0,3] 3 0)
noncomputable def l655 : Cert := (.leaf [1,2,3,8] [6,5,7,15,12] 1 0)
noncomputable def l657 : Cert := (.leaf [1,2,11,4,5,8] [6,14,7,15,0,3,12] 1 0)
noncomputable def l663 : Cert := (.leaf [1,2,4,5,8] [6,11,3,12] 1 0)
noncomputable def l664 : Cert := (.leaf [1,2,13,5,8] [6,11,3,12] 1 0)
noncomputable def l670 : Cert := (.leaf [1,9,3,4,5,14] [6,2,11,7,8] 0 1)
noncomputable def l671 : Cert := (.leaf [1,9,3,4,5,14] [6,2,11,15,0] 0 1)
noncomputable def l681 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0] 0 3)
noncomputable def l682 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0] 2 3)
noncomputable def l683 : Cert := (.leaf [1,2,3,4,13,7,12] [6,5,14,8,0] 3 3)
noncomputable def l686 : Cert := (.leaf [1,2,3,4,13] [6,5,7,8,0] 0 3)
noncomputable def l689 : Cert := (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0] 0 3)
noncomputable def l690 : Cert := (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0] 2 3)
noncomputable def l691 : Cert := (.leaf [1,2,3,4,13,7,15,12] [6,5,14,8,0] 3 3)
noncomputable def l693 : Cert := (.leaf [1,2,3,8] [6,5,7,15,0,12] 1 0)
noncomputable def l694 : Cert := (.leaf [1,2,3,14,8] [6,5,7,15,0,12] 1 0)
noncomputable def l695 : Cert := (.leaf [1,2,3,4,8] [6,5,7,15,0,12] 1 0)
noncomputable def l696 : Cert := (.leaf [1,2,3,4,14,8] [6,5,7,15,0,12] 1 0)
noncomputable def l703 : Cert := (.leaf [1,2,3,4,13,8] [6,5,7,15,0,12] 1 0)
noncomputable def l704 : Cert := (.leaf [1,2,3,4,13,14,8] [6,5,7,15,0,12] 1 0)
noncomputable def l714 : Cert := (.leaf [1,2,3,4,15,8] [6,5,7,0,12] 1 0)
noncomputable def l716 : Cert := (.leaf [1,2,11,15,8] [6,5,7,0,12] 1 0)
noncomputable def l717 : Cert := (.leaf [1,2,3,4,13,15,8] [6,5,7,0,12] 1 0)
noncomputable def l723 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,0,9,10] 2 0)
noncomputable def l724 : Cert := (.leaf [1,2,3,12,11] [6,5,7,8,0,10] 2 0)
noncomputable def l725 : Cert := (.leaf [1,9,3,12,11] [6,5,7,8,0,2] 2 4)
noncomputable def l726 : Cert := (.leaf [1,9,3,12,11] [6,4,5,7,8,2] 2 1)
noncomputable def l727 : Cert := (.leaf [1,9,3,12,11] [6,4,13,7,8,2] 2 2)
noncomputable def l778 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7,15,0] 1 1)
noncomputable def l779 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,0] 1 1)
noncomputable def l780 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,0] 1 0)
noncomputable def l781 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,0] 1 2)
noncomputable def l784 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7,15,0,11] 1 1)
noncomputable def l785 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13,7,15,0] 1 2)
noncomputable def l786 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,0] 1 3)
noncomputable def l787 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,2,11] 0 1)
noncomputable def l788 : Cert := (.leaf [1,2,3,12,14,8] [6,4] 1 0)
noncomputable def l789 : Cert := (.leaf [1,9,3,12,14,7,15,0] [6,4,8,2,11] 0 1)
noncomputable def l790 : Cert := (.leaf [1,2,3,12,14,8] [6,4,9,10] 1 0)
noncomputable def l791 : Cert := (.leaf [1,2,3,12,14,8] [6,4,11] 1 1)
noncomputable def l795 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,5,7,2,11] 0 1)
noncomputable def l796 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7] 1 1)
noncomputable def l797 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7] 1 1)
noncomputable def l798 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7] 1 0)
noncomputable def l799 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,9,10] 1 0)
noncomputable def l800 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,10] 1 0)
noncomputable def l801 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7,11] 1 1)
noncomputable def l802 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13,7] 1 2)
noncomputable def l803 : Cert := (.leaf [1,9,3,12,14,8] [6,4,5,7,15,0,2,11] 0 1)
noncomputable def l804 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,13,2,11] 0 1)
noncomputable def l805 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13] 1 1)
noncomputable def l806 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13] 1 0)
noncomputable def l807 : Cert := (.leaf [1,9,3,12,14,7,15,0] [6,4,13,8,2,11] 0 1)
noncomputable def l808 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13,9,10] 1 0)
noncomputable def l809 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13,11] 1 1)
noncomputable def l810 : Cert := (.leaf [1,9,3,12,14,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l811 : Cert := (.leaf [1,9,3,12,14] [6,4,5,7,8,2,11] 0 1)
noncomputable def l812 : Cert := (.leaf [1,9,3,12,14,15,0] [6,4,5,7,8,2,11] 0 1)
noncomputable def l813 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,5,7,15,2,11] 0 1)
noncomputable def l814 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7,15] 1 1)
noncomputable def l815 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15] 1 1)
noncomputable def l816 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15] 1 0)
noncomputable def l817 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15] 1 2)
noncomputable def l818 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,9,10] 1 0)
noncomputable def l819 : Cert := (.leaf [1,2,3,12,14,8] [6,5,7,15,10] 1 0)
noncomputable def l820 : Cert := (.leaf [1,2,3,12,14,8] [6,4,5,7,15,11] 1 1)
noncomputable def l821 : Cert := (.leaf [1,2,3,12,14,8] [6,4,13,7,15] 1 2)
noncomputable def l836 : Cert := (.leaf [1,5] [6,4,13,7,8,2,3] 0 1)
noncomputable def l837 : Cert := (.leaf [1,9,3,5] [6,4,13,7,8,2,11] 0 1)
noncomputable def l838 : Cert := (.leaf [1,9,5] [6,4,13,7,8,2,3] 0 1)
noncomputable def l840 : Cert := (.leaf [1,12,14,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l841 : Cert := (.leaf [1,14,8,0] [6,4,5,7,15,3] 0 1)
noncomputable def l845 : Cert := (.leaf [1,2,11,7,8] [6,4,13,15,3] 1 1)
noncomputable def l846 : Cert := (.leaf [1,2,11,13,5] [6,4,7,15,3] 0 1)
noncomputable def l851 : Cert := (.leaf [1,2,11,15,0] [6,5,7,14] 0 2)
noncomputable def l856 : Cert := (.leaf [1,2,11,15,0] [6,4,13,12] 0 1)
noncomputable def l858 : Cert := (.leaf [1,2,11,13,5] [6,4,15,3] 0 1)
noncomputable def l866 : Cert := (.leaf [1,2,0] [6,5,7,15,14] 0 2)
noncomputable def l867 : Cert := (.leaf [1,2,3] [6,5,7,15,14] 1 2)
noncomputable def l868 : Cert := (.leaf [1,2,3,8] [6,5,7,15,14] 1 2)
noncomputable def l869 : Cert := (.leaf [1,2,3,11] [6,5,7,15,14] 2 2)
noncomputable def l870 : Cert := (.leaf [1,2,3,4,0] [6,5,7,15,14] 0 2)
noncomputable def l874 : Cert := (.leaf [1,2,11,0] [6,5,7,15,14] 0 2)
noncomputable def l875 : Cert := (.leaf [1,2,3,4,13,0] [6,5,7,15,14] 0 2)
noncomputable def l876 : Cert := (.leaf [1,2,3,4,13] [6,5,7,15,14] 2 2)
noncomputable def l877 : Cert := (.leaf [1,2,3,4,13,12] [6,5,7,15,14] 3 2)
noncomputable def l879 : Cert := (.leaf [1,9,3,12,14,7] [6,4,13,15,0,2,11] 4 1)
noncomputable def l906 : Cert := (.leaf [1,2,3,12,14,11] [6,5,7,8,0] 2 3)
noncomputable def l907 : Cert := (.leaf [1,9,3,4,13,7,0] [6,5,14,8,2,15] 0 3)
noncomputable def l908 : Cert := (.leaf [1,9,3,12,14,7,0] [6,4,15,8,2,11] 0 1)
noncomputable def l909 : Cert := (.leaf [1,2,3,4,13,7,0] [6,5,14,8,15] 0 3)
noncomputable def l910 : Cert := (.leaf [1,9,3,4,13,7,0] [6,5,14,8,2,11,15] 0 3)
noncomputable def l911 : Cert := (.leaf [1,9,3,12,14,7,0] [6,4,13,15,8,2,11] 0 1)
noncomputable def l915 : Cert := (.leaf [1,2,15,0] [6,5,7,14] 0 2)
noncomputable def l916 : Cert := (.leaf [1,2,3,4,15,0] [6,5,7,14] 0 2)
noncomputable def l917 : Cert := (.leaf [1,9,3,12,14,8,13] [6,4,5,7,15,0,2,11] 4 1)
noncomputable def l918 : Cert := (.leaf [1,2,3,4,13,14] [6,5,7,8,0] 3 3)
noncomputable def l919 : Cert := (.leaf [1,2,3,4,13,14] [6,5,7,8,0] 4 3)
noncomputable def l929 : Cert := (.leaf [1,2,11,13,5] [6,4,7,15,12] 0 1)
noncomputable def l930 : Cert := (.leaf [1,2,11,13,5] [6,4,15,12] 0 1)
noncomputable def l940 : Cert := (.leaf [1,2] [6,5,14,8,0] 0 2)
noncomputable def l941 : Cert := (.leaf [1,2,9,10] [6,5,14,8,0] 1 2)
noncomputable def l945 : Cert := (.leaf [1,2,3,4] [6,5,14,8,0] 0 2)
noncomputable def l946 : Cert := (.leaf [1,2,3,4] [6,5,14,8,0] 2 2)
noncomputable def l947 : Cert := (.leaf [1,2,3,4,12] [6,5,14,8,0] 3 2)
noncomputable def l948 : Cert := (.leaf [1,2,3,4,5] [6,0,14,8] 0 1)
noncomputable def l949 : Cert := (.leaf [1,2,3,4,5] [6,7,8,0,14] 0 1)
noncomputable def l950 : Cert := (.leaf [1,2,3,4,5] [6,8,0,14] 0 1)
noncomputable def l951 : Cert := (.leaf [1,2,3,4,5] [6,13,7,8,0,14] 0 2)
noncomputable def l952 : Cert := (.leaf [1,2,3,4,5] [6,14,8,0] 0 1)
noncomputable def l953 : Cert := (.leaf [1,2,3,4,5] [6,15,0,14,7] 0 1)
noncomputable def l954 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0] 0 2)
noncomputable def l955 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0] 2 2)
noncomputable def l956 : Cert := (.leaf [1,2,3,4,13,7,12] [6,5,14,8,0] 3 2)
noncomputable def l957 : Cert := (.leaf [1,2,11] [6,5,14,8,0] 0 2)
noncomputable def l958 : Cert := (.leaf [1,2,11,9,10] [6,5,14,8,0] 1 2)
noncomputable def l959 : Cert := (.leaf [1,2,3,4,13] [6,5,14,8,0] 0 2)
noncomputable def l960 : Cert := (.leaf [1,2,3,4,13] [6,5,14,8,0] 2 2)
noncomputable def l961 : Cert := (.leaf [1,2,3,4,13,12] [6,5,14,8,0] 3 2)
noncomputable def l962 : Cert := (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0] 0 2)
noncomputable def l965 : Cert := (.leaf [1,9,3,12,14,13] [6,4,5,7,0,2,11] 4 1)
noncomputable def l966 : Cert := (.leaf [1,2,13,5] [6,4,7,0,14] 0 2)
noncomputable def l968 : Cert := (.leaf [1,2,7,0] [6,4,5,14,8,11] 0 1)
noncomputable def l969 : Cert := (.leaf [1,2,13,5] [6,4,14,7,0] 0 2)
noncomputable def l970 : Cert := (.leaf [1,2,11,13,5] [6,4,14,7,0] 0 2)
noncomputable def l972 : Cert := (.leaf [1,9,3,12,14,13] [6,4,5,7,8,2,11] 4 1)
noncomputable def l973 : Cert := (.leaf [1,2,13,5] [6,4,7,14] 0 2)
noncomputable def l974 : Cert := (.leaf [1,2,11,13,5] [6,4,7,14] 0 2)
noncomputable def l976 : Cert := (.leaf [1,2,7,15,0] [6,4,5,14,8,11] 0 1)
noncomputable def l977 : Cert := (.leaf [1,2,13,5] [6,4,14,7] 0 2)
noncomputable def l978 : Cert := (.leaf [1,2,11,13,5] [6,4,14,7] 0 2)
noncomputable def l1001 : Cert := (.leaf [1,9,10,8,0] [6,4,5,2,3] 0 1)
noncomputable def l1002 : Cert := (.leaf [1,9,10,8,0] [6,4,5] 0 1)
noncomputable def l1003 : Cert := (.leaf [1,9,10,8,0] [6,4,5,11] 0 1)
noncomputable def l1004 : Cert := (.leaf [1,9,10,8,0] [6,5,13] 0 1)
noncomputable def l1005 : Cert := (.leaf [1,9,10,8,0] [6,2,3,12] 0 0)
noncomputable def l1006 : Cert := (.leaf [1,9,10,8,0] [6,11,3,12] 0 0)
noncomputable def l1007 : Cert := (.leaf [1,9,10,8,0] [6,4,5,7,2,3] 0 1)
noncomputable def l1008 : Cert := (.leaf [1,9,10,8,0] [6,4,5,7,3] 0 1)
noncomputable def l1009 : Cert := (.leaf [1,9,10,8,0] [6,4,5,7] 0 1)
noncomputable def l1010 : Cert := (.leaf [1,9,10,8,0] [6,5,7] 0 1)
noncomputable def l1011 : Cert := (.leaf [1,9,10,8,0] [6,5,7] 0 0)
noncomputable def l1012 : Cert := (.leaf [1,9,10,8,0] [6,4,5,7,11] 0 1)
noncomputable def l1013 : Cert := (.leaf [1,9,10,8,0] [6,5,7,12] 0 0)
noncomputable def l1014 : Cert := (.leaf [1,9,10,8,0] [6,4,13,7] 0 2)
noncomputable def l1015 : Cert := (.leaf [1,9,10,8,0] [6,5,7,14] 0 2)
noncomputable def l1016 : Cert := (.leaf [1,9,10,8] [6,4,5,7,15,0,2,3] 0 1)
noncomputable def l1017 : Cert := (.leaf [1,9,10,8,0] [6,4,13,2,3] 0 1)
noncomputable def l1018 : Cert := (.leaf [1,9,10,8,0] [6,4,13,3] 0 1)
noncomputable def l1019 : Cert := (.leaf [1,9,10,8,0] [6,4,13] 0 1)
noncomputable def l1020 : Cert := (.leaf [1,9,10,8,0] [6,4,13] 0 0)
noncomputable def l1021 : Cert := (.leaf [1,9,10,8,0] [6,4,13,11] 0 1)
noncomputable def l1022 : Cert := (.leaf [1,9,10,8,0] [6,4,13,12] 0 1)
noncomputable def l1061 : Cert := (.leaf [1,9,3,12,8,0] [6,4,5,7,10,2,11] 0 1)
noncomputable def l1062 : Cert := (.leaf [1,9,3,12,8,0] [6,4,13,10,2,11] 0 1)
noncomputable def l1068 : Cert := (.leaf [1,2,11,4,13,7,15,9,10] [6,5,14,8,0,3,12] 1 0)
noncomputable def l1069 : Cert := (.leaf [1,9,3,4,13,7,15] [6,5,14,8,0] 1 3)
noncomputable def l1071 : Cert := (.leaf [1,9,3,4,13,7,15] [6,5,14,8,0,12] 1 0)
noncomputable def l1073 : Cert := (.leaf [1,8,0] [6,4,5,7,15,9,3] 0 1)
noncomputable def l1082 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,15,9,3,12] 1 0)
noncomputable def l1083 : Cert := (.leaf [1,2,11,4,5,14] [6,7,15,9,3,12] 0 0)
noncomputable def l1084 : Cert := (.leaf [1,2,11,4,5,14] [6,13,7,15,9,3,12] 0 0)
noncomputable def l1085 : Cert := (.leaf [1,2,11,4,5,14] [6,15,9,3,12] 0 0)
noncomputable def l1089 : Cert := (.leaf [1,2,11,4,13,0] [6,5,7,15,9,3,12] 0 0)
noncomputable def l1090 : Cert := (.leaf [1,2,11,4,13] [6,5,7,15,9,3,12] 0 0)
noncomputable def l1091 : Cert := (.leaf [1,2,11,4,13,8] [6,5,7,15,9,3,12] 1 0)
noncomputable def l1092 : Cert := (.leaf [1,2,11,4,13,14] [6,5,7,15,9,3,12] 0 0)
noncomputable def l1095 : Cert := (.leaf [1,2,11,4,13,7,8] [6,5,0,9,3,12] 1 0)
noncomputable def l1096 : Cert := (.leaf [1,2,3,4,5,14] [6,0,9,10,8] 0 1)
noncomputable def l1097 : Cert := (.leaf [1,2,3,4,5,14] [6,8,0,9,10] 0 1)
noncomputable def l1098 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0,9,10] 0 3)
noncomputable def l1099 : Cert := (.leaf [1,2,3,4,5] [6,14,8,0,9,10] 0 2)
noncomputable def l1101 : Cert := (.leaf [1,2,11,4,13,15,8] [6,5,7,0,9,3] 1 0)
noncomputable def l1104 : Cert := (.leaf [1,9,3,4,13] [6,5,7,8] 1 2)
noncomputable def l1110 : Cert := (.leaf [1,9,3,4,13,7] [6,5,14,8,15] 1 3)
noncomputable def l1112 : Cert := (.leaf [1,2,11,4,13,15,0] [6,5,7,9,3] 0 0)
noncomputable def l1114 : Cert := (.leaf [1,9,10,8,4,13] [6,5,7,15,0,2,3] 1 0)
noncomputable def l1115 : Cert := (.leaf [1,9,10,8,11,4,13] [6,5,7,15,0,2,3] 1 0)
noncomputable def l1116 : Cert := (.leaf [1,9,10,8,13] [6,5,7,15,0,2,3] 1 0)
noncomputable def l1121 : Cert := (.leaf [1,2,11,4,13,15,8] [6,5,7,0,9,3,12] 1 0)
noncomputable def l1128 : Cert := (.leaf [1,2,11,4,13,15,0] [6,5,7,9,3,12] 0 0)
noncomputable def l1129 : Cert := (.leaf [1,9,10,8,4,13] [6,5,7,15,0,2,3,12] 1 0)
noncomputable def l1130 : Cert := (.leaf [1,9,10,8,11,4,13] [6,5,7,15,0,2,3,12] 1 0)
noncomputable def l1131 : Cert := (.leaf [1,9,3,8,13] [6,4,5,7,15,0,2,11] 1 1)
noncomputable def l1188 : Cert := (.leaf [1,9,3,4,13] [6,5,7,8,15] 1 3)
noncomputable def l1207 : Cert := (.leaf [1,9,10,14,8,0] [6,2,3,12] 0 0)
noncomputable def l1208 : Cert := (.leaf [1,9,10,14,7,15,0] [6,8,2,3,12] 0 0)
noncomputable def l1209 : Cert := (.leaf [1,9,10,14,8,0] [6,11,3,12] 0 0)
noncomputable def l1210 : Cert := (.leaf [1,9,10,14,8,0] [6,4,5,7,2,3] 0 1)
noncomputable def l1211 : Cert := (.leaf [1,9,10,14,8,0] [6,4,5,7,3] 0 1)
noncomputable def l1212 : Cert := (.leaf [1,9,10,14,8,0] [6,4,5,7] 0 1)
noncomputable def l1213 : Cert := (.leaf [1,9,10,14,8,0] [6,5,7] 0 1)
noncomputable def l1214 : Cert := (.leaf [1,9,10,14,8,0] [6,5,7] 0 0)
noncomputable def l1215 : Cert := (.leaf [1,9,10,14,8,0] [6,4,5,7,11] 0 1)
noncomputable def l1216 : Cert := (.leaf [1,9,10,14,8,0] [6,5,7,12] 0 0)
noncomputable def l1217 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13,7] 0 2)
noncomputable def l1218 : Cert := (.leaf [1,9,10,14,8] [6,4,5,7,15,0,2,3] 0 1)
noncomputable def l1219 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13,2,3] 0 1)
noncomputable def l1220 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13,3] 0 1)
noncomputable def l1221 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13] 0 1)
noncomputable def l1222 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13] 0 0)
noncomputable def l1223 : Cert := (.leaf [1,9,10,14,7,15,0] [6,4,13,8,2,3] 0 1)
noncomputable def l1224 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13,11] 0 1)
noncomputable def l1225 : Cert := (.leaf [1,9,10,14,8,0] [6,4,13,12] 0 1)
noncomputable def l1226 : Cert := (.leaf [1,9,10,14,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l1227 : Cert := (.leaf [1,9,10,14] [6,4,5,7,8,2,3] 0 1)
noncomputable def l1228 : Cert := (.leaf [1,9,10,14,15,0] [6,4,5,7,8,2,3] 0 1)
noncomputable def l1282 : Cert := (.leaf [1,9,10,14,8,11,4,13] [6,5,7,15,0,2,3,12] 1 0)
noncomputable def l1284 : Cert := (.leaf [1,9,10,14,8,11,4,13] [6,5,7,15,0,2,3,12] 3 0)
noncomputable def l1285 : Cert := (.leaf [1,9,3,12,14,8,0] [6,4,5,7,10,2,11] 0 1)
noncomputable def l1308 : Cert := (.leaf [1,2,11,4,13,14,8] [6,5,7,15,9,3,12] 1 0)
noncomputable def l1309 : Cert := (.leaf [1,2,3,4,13,7] [6,5,14,8,0,9,10] 0 2)
noncomputable def l1342 : Cert := (.leaf [1,2,3,4,13] [6,5,7,15,14] 0 2)
noncomputable def l1343 : Cert := (.leaf [1,9,3,4,13] [6,5,7,15,14] 1 2)
noncomputable def l1353 : Cert := (.leaf [1,9,10,14,7] [6,4,13,15,0,2,3] 0 1)
noncomputable def d20 : Cert := (.split 8 1 l92 (.split 8 3 l28 (.split 8 4 l134 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l135 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l136 (.split 8 12 l33 (.split 8 13 l137 (.split 8 14 l34 (.split 8 15 l138 (.dead 8))))))))))))))
noncomputable def d35 : Cert := (.split 8 1 l92 (.split 8 3 l28 (.split 8 4 l152 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l153 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l154 (.split 8 12 l33 (.split 8 13 l155 (.split 8 14 l34 (.split 8 15 l156 (.dead 8))))))))))))))
noncomputable def d61 : Cert := (.split 2 0 (.leaf [1,9,3,12,11] [6,5,14,2,0] 2 3) (.split 2 1 l188 (.split 2 4 (.leaf [1,9,3,12,11] [6,4,5,14,2] 2 1) (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l171 (.split 2 8 l8 (.split 2 9 l189 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 (.leaf [1,9,3,12,11] [6,5,14,2,13] 2 1) (.split 2 14 l11 (.split 2 15 l173 (.dead 2))))))))))))))
noncomputable def d66 : Cert := (.split 8 1 l92 (.split 8 3 l28 (.split 8 4 l180 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l181 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 d61 (.split 8 12 l33 (.split 8 13 l182 (.split 8 14 l34 (.split 8 15 l183 (.dead 8))))))))))))))
noncomputable def d81 : Cert := (.split 5 0 (.leaf [1,9,10,5,0] [6,4,13,7,8,2,3] 0 1) (.split 5 1 (.leaf [1,9,10,5] [6,4,13,7,8,2,3] 0 1) (.split 5 2 l210 (.split 5 3 l19 (.split 5 4 (.leaf [1,2,3,12,14] [6,4,5] 1 1) (.split 5 6 l20 (.split 5 8 l212 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 (.leaf [1,2,3,12,14] [6,4,5,11] 1 1) (.split 5 12 l23 (.split 5 13 (.leaf [1,2,3,12,14] [6,5,13] 1 1) (.split 5 15 (.leaf [1,9,10,5,15,0] [6,4,13,7,8,2,3] 0 1) (.dead 5))))))))))))))
noncomputable def d83 : Cert := (.split 12 0 l57 (.split 12 1 l58 (.split 12 2 d20 (.split 12 3 l59 (.split 12 5 d35 (.split 12 7 l60 (.split 12 8 l115 (.split 12 9 l61 (.split 12 10 l62 (.split 12 11 d66 (.split 12 13 l63 (.split 12 14 d81 (.split 12 15 l64 (.dead 12))))))))))))))
noncomputable def d98 : Cert := (.split 11 0 l242 (.split 11 1 l243 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l244 (.split 11 8 l53 (.split 11 9 l245 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l246 (.split 11 14 l56 (.split 11 15 l247 (.dead 11))))))))))))))
noncomputable def d116 : Cert := (.split 2 0 l252 (.split 2 1 l253 (.split 2 4 l254 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l255 (.split 2 8 l8 (.split 2 9 l256 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l257 (.split 2 14 l11 (.split 2 15 l258 (.dead 2))))))))))))))
noncomputable def d131 : Cert := (.split 4 0 l281 (.split 4 1 l282 (.split 4 2 (.leaf [1,9,10,5,7,8,0] [6,4,2,3] 0 1) (.split 4 3 (.leaf [1,9,10,5,7,8,0] [6,4,3] 0 1) (.split 4 6 (.leaf [1,9,10,5,7,8,0] [6,4] 0 0) (.split 4 7 l283 (.split 4 8 (.leaf [1,9,10,5,7,15,0] [6,4,8,2,3] 0 1) (.split 4 9 (.leaf [1,9,3,4] [6,5,14,13] 1 1) (.split 4 10 l285 (.split 4 11 (.leaf [1,9,10,5,7,8,0] [6,4,11] 0 1) (.split 4 12 (.leaf [1,9,10,5,7,8,0] [6,4,12] 0 1) (.split 4 14 (.leaf [1,9,10,5,7,15,0] [6,4,14,8,2,3] 0 1) (.split 4 15 l286 (.dead 4))))))))))))))
noncomputable def d133 : Cert := (.split 14 0 (.leaf [1,9,10,5,14,0] [6,4,13,7,8,2,3] 0 1) (.split 14 1 (.leaf [1,9,10,5,14] [6,4,13,7,8,2,3] 0 1) (.split 14 2 d83 (.split 14 3 l65 (.split 14 4 d98 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 d116 (.split 14 12 l70 (.split 14 13 d131 (.split 14 15 (.leaf [1,9,10,5,14,15,0] [6,4,13,7,8,2,3] 0 1) (.dead 14))))))))))))))
noncomputable def d167 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l335 (.split 4 3 (.leaf [1,9,3,4] [6,5,7,0,2,11,13] 2 1) (.split 4 6 l301 (.split 4 7 l373 (.split 4 8 l336 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 l362 (.split 4 14 l337 (.split 4 15 l367 (.dead 4))))))))))))))
noncomputable def d170 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l371 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d167 (.split 11 14 l56 (.split 11 15 l368 (.dead 11))))))))))))))
noncomputable def d180 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l349 (.split 13 3 d170 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l350 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 l365 (.split 13 14 l351 (.split 13 15 l369 (.dead 13))))))))))))))
noncomputable def d209 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l335 (.split 4 3 l382 (.split 4 6 l301 (.split 4 7 l383 (.split 4 8 l336 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 l362 (.split 4 14 l337 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d212 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l381 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d209 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d222 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l349 (.split 13 3 d212 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l350 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 l365 (.split 13 14 l351 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d232 : Cert := (.split 7 0 d180 (.split 7 1 l344 (.split 7 2 l345 (.split 7 3 d222 (.split 7 4 l305 (.split 7 5 l130 (.split 7 6 l306 (.split 7 9 l307 (.split 7 10 l308 (.split 7 11 l309 (.split 7 12 l363 (.split 7 13 l310 (.split 7 14 l133 (.dead 7))))))))))))))
noncomputable def d260 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l335 (.split 4 3 l382 (.split 4 6 l301 (.split 4 7 l373 (.split 4 8 l336 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 l387 (.split 4 14 l337 (.split 4 15 l367 (.dead 4))))))))))))))
noncomputable def d263 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l381 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d260 (.split 11 14 l56 (.split 11 15 l368 (.dead 11))))))))))))))
noncomputable def d273 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l349 (.split 13 3 d263 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l350 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 l390 (.split 13 14 l351 (.split 13 15 l369 (.dead 13))))))))))))))
noncomputable def d302 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l335 (.split 4 3 l382 (.split 4 6 l301 (.split 4 7 l383 (.split 4 8 l336 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 l387 (.split 4 14 l337 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d305 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l381 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d302 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d315 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l349 (.split 13 3 d305 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l350 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 l390 (.split 13 14 l351 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d325 : Cert := (.split 7 0 d273 (.split 7 1 l344 (.split 7 2 l345 (.split 7 3 d315 (.split 7 4 l305 (.split 7 5 l130 (.split 7 6 l306 (.split 7 9 l307 (.split 7 10 l308 (.split 7 11 l309 (.split 7 12 (.leaf [1,2,11,4,13,7,12] [6,5,14,8,0,3] 1 0) (.split 7 13 l310 (.split 7 14 l133 (.dead 7))))))))))))))
noncomputable def d343 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 (.leaf [1,9,3,11] [6,4,5,7,8,2] 2 1) (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 (.leaf [1,9,3,11] [6,5,7,8,2] 2 2) (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 (.leaf [1,9,3,11] [6,4,13,7,8,2] 2 2) (.split 2 14 l11 (.split 2 15 (.leaf [1,9,3,11] [6,5,7,8,2,15] 2 3) (.dead 2))))))))))))))
noncomputable def d347 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 d232 (.split 3 5 l326 (.split 3 6 d325 (.split 3 7 l14 (.split 3 8 l327 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 d343 (.split 3 13 l17 (.split 3 14 l328 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d368 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l404 (.split 3 5 l326 (.split 3 6 (.leaf [1,2,11,4,13,7,15,12] [6,5,14,8,0,3] 1 0) (.split 3 7 l14 (.split 3 8 l327 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l406 (.split 3 13 l17 (.split 3 14 l328 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d371 : Cert := (.split 15 1 l354 (.split 15 2 (.leaf [1,2,11,4,13,7,15] [6,5,14,8,0,3,12] 1 0) (.split 15 3 d347 (.split 15 4 l316 (.split 15 5 l139 (.split 15 6 l317 (.split 15 7 l318 (.split 15 9 l319 (.split 15 10 l320 (.split 15 11 l321 (.split 15 12 d368 (.split 15 13 l322 (.split 15 14 l142 (.dead 15))))))))))))))
noncomputable def d390 : Cert := (.split 13 0 (.leaf [1,2,11,7,8] [6,4,13,0,3] 0 1) (.split 13 1 l348 (.split 13 2 l349 (.split 13 3 l381 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l350 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 l428 (.split 13 14 l351 (.split 13 15 (.leaf [1,2,11,7,8] [6,4,13,15,0,3] 0 1) (.dead 13))))))))))))))
noncomputable def d408 : Cert := (.split 4 0 (.leaf [1,9,3,4,0] [6,5,14,2,11,13] 0 1) (.split 4 1 l334 (.split 4 2 l335 (.split 4 3 l382 (.split 4 6 l301 (.split 4 7 (.leaf [1,2,11,13,5,14] [6,4,7,8,0,3] 1 1) (.split 4 8 l336 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 (.leaf [1,9,3,4,12] [6,5,14,2,11,13] 3 1) (.split 4 14 l337 (.split 4 15 (.leaf [1,2,11,13,5,14] [6,4,15,0,3] 1 1) (.dead 4))))))))))))))
noncomputable def d411 : Cert := (.split 11 0 (.leaf [1,9,3,4,13,7,8] [6,5,14,2,11,0] 0 3) (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d390 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d408 (.split 11 14 l56 (.split 11 15 (.leaf [1,9,3,4,13,7,8] [6,5,14,2,11,15,0] 0 3) (.dead 11))))))))))))))
noncomputable def d422 : Cert := (.split 14 0 (.leaf [1,2,11,4,13,7,8] [6,5,14,0,3,12] 0 0) (.split 14 1 d371 (.split 14 2 d411 (.split 14 3 l65 (.split 14 4 (.leaf [1,2,3,12] [6,4,5,14] 1 1) (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 (.leaf [1,2,3,12] [6,4,5,14,11] 1 1) (.split 14 12 l70 (.split 14 13 (.leaf [1,2,3,12] [6,5,14,13] 1 1) (.split 14 15 (.leaf [1,2,11,4,13,7,8] [6,5,14,15,0,3,12] 0 0) (.dead 14))))))))))))))
noncomputable def d478 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l443 (.split 4 3 l444 (.split 4 6 l301 (.split 4 7 l473 (.split 4 8 l445 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 (.leaf [1,9,3,4,12] [6,5,7,0,2,11,13] 3 1) (.split 4 14 l446 (.split 4 15 (.leaf [1,2,3,4,15,8] [6,5,7,0,12] 0 0) (.dead 4))))))))))))))
noncomputable def d481 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l428 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d478 (.split 11 14 l56 (.split 11 15 (.leaf [1,2,11,15,8] [6,5,7,0,12] 0 0) (.dead 11))))))))))))))
noncomputable def d484 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l459 (.split 13 3 l460 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l461 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 d481 (.split 13 14 l462 (.split 13 15 (.leaf [1,2,3,4,13,15,8] [6,5,7,0,12] 0 0) (.dead 13))))))))))))))
noncomputable def d527 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l443 (.split 4 3 l444 (.split 4 6 l301 (.split 4 7 l482 (.split 4 8 l445 (.split 4 9 l302 (.split 4 10 l303 (.split 4 11 l304 (.split 4 12 l483 (.split 4 14 l446 (.split 4 15 l478 (.dead 4))))))))))))))
noncomputable def d530 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l428 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d527 (.split 11 14 l56 (.split 11 15 l479 (.dead 11))))))))))))))
noncomputable def d533 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l459 (.split 13 3 l460 (.split 13 4 l311 (.split 13 6 l312 (.split 13 8 l461 (.split 13 9 l313 (.split 13 10 l314 (.split 13 11 l315 (.split 13 12 d530 (.split 13 14 l462 (.split 13 15 l480 (.dead 13))))))))))))))
noncomputable def d536 : Cert := (.split 7 0 d484 (.split 7 1 l453 (.split 7 2 (.leaf [1,2,3,4,13,7] [6,5,14,8,0,12] 1 0) (.split 7 3 l455 (.split 7 4 l305 (.split 7 5 l130 (.split 7 6 l306 (.split 7 9 l307 (.split 7 10 l308 (.split 7 11 l309 (.split 7 12 d533 (.split 7 13 l310 (.split 7 14 l133 (.dead 7))))))))))))))
noncomputable def d539 : Cert := (.split 15 1 l465 (.split 15 2 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,12] 1 0) (.split 15 3 l467 (.split 15 4 l316 (.split 15 5 l139 (.split 15 6 l317 (.split 15 7 l318 (.split 15 9 l319 (.split 15 10 l320 (.split 15 11 l321 (.split 15 12 d536 (.split 15 13 l322 (.split 15 14 l142 (.dead 15))))))))))))))
noncomputable def d548 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l440 (.split 3 5 l326 (.split 3 6 d539 (.split 3 7 l14 (.split 3 8 l327 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l441 (.split 3 13 l17 (.split 3 14 l328 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d552 : Cert := (.split 0 3 d422 (.split 0 4 (.leaf [1,2,3,12] [6,4,5,7,8,0] 1 1) (.split 0 5 (.leaf [1,2,3,12] [6,5,7,8,0] 1 1) (.split 0 6 (.leaf [1,2,3,12] [6,5,7,8,0] 1 0) (.split 0 7 (.leaf [1,2,3,12] [6,5,7,8,0] 1 2) (.split 0 8 (.leaf [1,2,3,12] [6,5,7,8,0] 1 3) (.split 0 9 (.leaf [1,2,3,12] [6,5,7,8,0,9,10] 1 0) (.split 0 10 (.leaf [1,2,3,12] [6,5,7,8,0,10] 1 0) (.split 0 11 (.leaf [1,2,3,12] [6,4,5,7,8,0,11] 1 1) (.split 0 12 d548 (.split 0 13 (.leaf [1,2,3,12] [6,4,13,7,8,0] 1 2) (.split 0 14 (.leaf [1,2,3,12] [6,5,14,8,0] 1 2) (.split 0 15 (.leaf [1,2,3,12] [6,5,7,15,0] 1 3) (.dead 0))))))))))))))
noncomputable def d565 : Cert := (.split 8 1 d552 (.split 8 3 l28 (.split 8 4 l134 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l135 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l136 (.split 8 12 l33 (.split 8 13 l137 (.split 8 14 l34 (.split 8 15 l138 (.dead 8))))))))))))))
noncomputable def d582 : Cert := (.split 8 1 (.leaf [1,9,3,12,5,14,8] [6,4,13,7,15,0,2,11] 0 1) (.split 8 3 l28 (.split 8 4 l152 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l153 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l154 (.split 8 12 l33 (.split 8 13 l155 (.split 8 14 l34 (.split 8 15 l156 (.dead 8))))))))))))))
noncomputable def d597 : Cert := (.split 11 0 l242 (.split 11 1 l243 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l244 (.split 11 8 l53 (.split 11 9 l245 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l246 (.split 11 14 l56 (.split 11 15 l247 (.dead 11))))))))))))))
noncomputable def d615 : Cert := (.split 2 0 l252 (.split 2 1 l253 (.split 2 4 l254 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l255 (.split 2 8 l8 (.split 2 9 l256 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l257 (.split 2 14 l11 (.split 2 15 l258 (.dead 2))))))))))))))
noncomputable def d630 : Cert := (.split 4 0 l281 (.split 4 1 l282 (.split 4 2 (.leaf [1,9,3,12,5,7,8,0] [6,4,2,11] 0 1) (.split 4 3 (.leaf [1,2,3,4] [6,5,14,13] 2 1) (.split 4 6 (.leaf [1,2,3,12,5,7,8] [6,4] 1 0) (.split 4 7 l283 (.split 4 8 (.leaf [1,9,3,12,5,7,15,0] [6,4,8,2,11] 0 1) (.split 4 9 (.leaf [1,2,3,12,5,7,8] [6,4,9,10] 1 0) (.split 4 10 l285 (.split 4 11 (.leaf [1,2,3,12,5,7,8] [6,4,11] 1 1) (.split 4 12 (.leaf [1,2,3,4,12] [6,5,14,13] 3 1) (.split 4 14 (.leaf [1,9,3,12,5,7,15,0] [6,4,14,8,2,11] 0 1) (.split 4 15 l286 (.dead 4))))))))))))))
noncomputable def d632 : Cert := (.split 14 0 (.leaf [1,9,3,12,5,14,0] [6,4,13,7,8,2,11] 0 1) (.split 14 1 l518 (.split 14 2 d582 (.split 14 3 l65 (.split 14 4 d597 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 d615 (.split 14 12 l70 (.split 14 13 d630 (.split 14 15 (.leaf [1,9,3,12,5,14,15,0] [6,4,13,7,8,2,11] 0 1) (.dead 14))))))))))))))
noncomputable def d660 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l371 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 (.leaf [1,2,11,7,0] [6,4,13,12] 0 1) (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d678 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d681 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d660 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d678 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d702 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 (.leaf [1,3,4,13] [6,5,7,8,2,11] 1 2) (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d720 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d723 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d702 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d720 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d743 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d746 : Cert := (.split 7 0 d681 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d723 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d743 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d760 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 (.leaf [1,3,4,5] [6,2,11,7,8] 0 1) (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 (.leaf [1,3,4,5] [6,2,11,15,0] 0 1) (.dead 11))))))))))))))
noncomputable def d779 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d784 : Cert := (.split 6 0 l584 (.split 6 1 d746 (.split 6 2 d760 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d779 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d806 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l371 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d824 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d827 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d806 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d824 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d848 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d866 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d869 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d848 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d866 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d889 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d892 : Cert := (.split 7 0 d827 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d869 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d889 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d906 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d925 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d930 : Cert := (.split 6 0 l584 (.split 6 1 d892 (.split 6 2 d906 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d925 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d952 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d970 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d973 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d952 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d970 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d994 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1012 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1015 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d994 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1012 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1035 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1038 : Cert := (.split 7 0 d973 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1015 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1035 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1052 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d1071 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1076 : Cert := (.split 6 0 l584 (.split 6 1 d1038 (.split 6 2 d1052 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1071 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1082 : Cert := (.split 1 0 l0 (.split 1 3 d784 (.split 1 4 l1 (.split 1 5 l592 (.split 1 6 d930 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d1076 (.split 1 11 l3 (.split 1 12 l600 (.split 1 13 l4 (.split 1 14 l593 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d1105 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1123 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1126 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1105 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1123 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1147 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1165 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1168 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1147 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1165 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1188 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1191 : Cert := (.split 7 0 d1126 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1168 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1188 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1205 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d1224 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1229 : Cert := (.split 6 0 l584 (.split 6 1 d1191 (.split 6 2 d1205 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1224 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1251 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1269 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1272 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1251 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1269 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1293 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1311 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1314 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1293 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1311 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1334 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1337 : Cert := (.split 7 0 d1272 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1314 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1334 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1351 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d1370 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1375 : Cert := (.split 6 0 l584 (.split 6 1 d1337 (.split 6 2 d1351 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1370 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1397 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1415 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1418 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1397 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1415 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1439 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1457 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1460 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1439 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1457 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1480 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1483 : Cert := (.split 7 0 d1418 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1460 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1480 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1497 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d1516 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1521 : Cert := (.split 6 0 l584 (.split 6 1 d1483 (.split 6 2 d1497 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1516 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1527 : Cert := (.split 1 0 l0 (.split 1 3 d1229 (.split 1 4 l1 (.split 1 5 l592 (.split 1 6 d1375 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d1521 (.split 1 11 l3 (.split 1 12 l600 (.split 1 13 l4 (.split 1 14 l593 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d1535 : Cert := (.split 9 0 l35 (.split 9 1 l36 (.split 9 2 d1082 (.split 9 4 l37 (.split 9 5 l596 (.split 9 6 d1527 (.split 9 7 l38 (.split 9 8 l601 (.split 9 11 l39 (.split 9 12 l602 (.split 9 13 l40 (.split 9 14 l597 (.split 9 15 l41 (.dead 9))))))))))))))
noncomputable def d1556 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l404 (.split 3 5 l594 (.split 3 6 l654 (.split 3 7 l14 (.split 3 8 l655 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l406 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1559 : Cert := (.split 15 1 l354 (.split 15 2 l570 (.split 15 3 d1535 (.split 15 4 l571 (.split 15 5 l572 (.split 15 6 l573 (.split 15 7 l574 (.split 15 9 l575 (.split 15 10 l576 (.split 15 11 l577 (.split 15 12 d1556 (.split 15 13 l578 (.split 15 14 l579 (.dead 15))))))))))))))
noncomputable def d1588 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1606 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1609 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1588 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1606 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1630 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1648 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1651 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1630 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1648 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1671 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1674 : Cert := (.split 7 0 d1609 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1651 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1671 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1688 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 (.leaf [1,3,4,5,14] [6,2,11,7,8] 0 1) (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 (.leaf [1,3,4,5,14] [6,2,11,15,0] 0 1) (.dead 11))))))))))))))
noncomputable def d1707 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1712 : Cert := (.split 6 0 l584 (.split 6 1 d1674 (.split 6 2 d1688 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1707 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1734 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1752 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1755 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1734 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1752 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1776 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1794 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1797 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1776 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1794 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1817 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1820 : Cert := (.split 7 0 d1755 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1797 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1817 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1834 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l670 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l671 (.dead 11))))))))))))))
noncomputable def d1853 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d1858 : Cert := (.split 6 0 l584 (.split 6 1 d1820 (.split 6 2 d1834 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1853 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d1880 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d1898 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d1901 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1880 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1898 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d1922 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d1940 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d1943 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d1922 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d1940 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d1963 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d1966 : Cert := (.split 7 0 d1901 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d1943 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d1963 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d1980 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l670 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l671 (.dead 11))))))))))))))
noncomputable def d1999 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d2004 : Cert := (.split 6 0 l584 (.split 6 1 d1966 (.split 6 2 d1980 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d1999 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d2010 : Cert := (.split 1 0 l0 (.split 1 3 d1712 (.split 1 4 l1 (.split 1 5 l592 (.split 1 6 d1858 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d2004 (.split 1 11 l3 (.split 1 12 l600 (.split 1 13 l4 (.split 1 14 l593 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d2033 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d2051 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d2054 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2033 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2051 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d2075 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d2093 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d2096 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2075 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2093 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d2116 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d2119 : Cert := (.split 7 0 d2054 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d2096 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d2116 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d2133 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l670 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l671 (.dead 11))))))))))))))
noncomputable def d2152 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d2157 : Cert := (.split 6 0 l584 (.split 6 1 d2119 (.split 6 2 d2133 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d2152 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d2179 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d2197 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d2200 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2179 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2197 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d2221 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d2239 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d2242 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2221 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2239 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d2262 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d2265 : Cert := (.split 7 0 d2200 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d2242 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d2262 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d2279 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l670 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l671 (.dead 11))))))))))))))
noncomputable def d2298 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d2303 : Cert := (.split 6 0 l584 (.split 6 1 d2265 (.split 6 2 d2279 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d2298 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d2325 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l607 (.dead 13))))))))))))))
noncomputable def d2343 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l604 (.dead 4))))))))))))))
noncomputable def d2346 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2325 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2343 (.split 11 14 l56 (.split 11 15 l606 (.dead 11))))))))))))))
noncomputable def d2367 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l564 (.split 13 3 l642 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l588 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l379 (.dead 13))))))))))))))
noncomputable def d2385 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l545 (.split 4 3 l382 (.split 4 6 l546 (.split 4 7 l383 (.split 4 8 l580 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l377 (.dead 4))))))))))))))
noncomputable def d2388 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2367 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2385 (.split 11 14 l56 (.split 11 15 l378 (.dead 11))))))))))))))
noncomputable def d2408 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l363 (.split 3 5 l594 (.split 3 6 l622 (.split 3 7 l14 (.split 3 8 l623 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l397 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d2411 : Cert := (.split 7 0 d2346 (.split 7 1 l344 (.split 7 2 l554 (.split 7 3 d2388 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d2408 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d2425 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l670 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l384 (.split 11 14 l56 (.split 11 15 l671 (.dead 11))))))))))))))
noncomputable def d2444 : Cert := (.split 2 0 l357 (.split 2 1 l332 (.split 2 4 l663 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 l333 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l664 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d2449 : Cert := (.split 6 0 l584 (.split 6 1 d2411 (.split 6 2 d2425 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 l356 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d2444 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l657 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d2455 : Cert := (.split 1 0 l0 (.split 1 3 d2157 (.split 1 4 l1 (.split 1 5 l592 (.split 1 6 d2303 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d2449 (.split 1 11 l3 (.split 1 12 l600 (.split 1 13 l4 (.split 1 14 l593 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d2463 : Cert := (.split 9 0 l35 (.split 9 1 l36 (.split 9 2 d2010 (.split 9 4 l37 (.split 9 5 l596 (.split 9 6 d2455 (.split 9 7 l38 (.split 9 8 l601 (.split 9 11 l39 (.split 9 12 l602 (.split 9 13 l40 (.split 9 14 l597 (.split 9 15 l41 (.dead 9))))))))))))))
noncomputable def d2484 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l404 (.split 3 5 l594 (.split 3 6 l654 (.split 3 7 l14 (.split 3 8 l655 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l406 (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d2487 : Cert := (.split 15 1 l354 (.split 15 2 l570 (.split 15 3 d2463 (.split 15 4 l571 (.split 15 5 l572 (.split 15 6 l573 (.split 15 7 l574 (.split 15 9 l575 (.split 15 10 l576 (.split 15 11 l577 (.split 15 12 d2484 (.split 15 13 l578 (.split 15 14 l579 (.dead 15))))))))))))))
noncomputable def d2494 : Cert := (.split 5 0 (.leaf [1,2,11,4,13,7,8] [6,5,0,3,12] 1 0) (.split 5 1 d1559 (.split 5 2 l550 (.split 5 3 l19 (.split 5 4 l551 (.split 5 6 l20 (.split 5 8 d2487 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 l552 (.split 5 12 l23 (.split 5 13 l553 (.split 5 15 (.leaf [1,2,11,4,13,7,8] [6,5,15,0,3,12] 1 0) (.dead 5))))))))))))))
noncomputable def d2506 : Cert := (.split 14 0 (.leaf [1,2,11,4,13,7,8] [6,5,14,0,3,12] 1 0) (.split 14 1 d2494 (.split 14 2 l115 (.split 14 3 l65 (.split 14 4 l249 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l271 (.split 14 12 l70 (.split 14 13 l297 (.split 14 15 (.leaf [1,2,11,4,13,7,8] [6,5,14,15,0,3,12] 1 0) (.dead 14))))))))))))))
noncomputable def d2524 : Cert := (.split 15 1 l689 (.split 15 2 l570 (.split 15 3 l690 (.split 15 4 l571 (.split 15 5 l572 (.split 15 6 l573 (.split 15 7 l574 (.split 15 9 l575 (.split 15 10 l576 (.split 15 11 l577 (.split 15 12 l691 (.split 15 13 l578 (.split 15 14 l579 (.dead 15))))))))))))))
noncomputable def d2577 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l545 (.split 4 3 l444 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l695 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l714 (.dead 4))))))))))))))
noncomputable def d2580 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2577 (.split 11 14 l56 (.split 11 15 l716 (.dead 11))))))))))))))
noncomputable def d2583 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l564 (.split 13 3 l460 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l703 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 d2580 (.split 13 14 l704 (.split 13 15 l717 (.dead 13))))))))))))))
noncomputable def d2626 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l545 (.split 4 3 l643 (.split 4 6 l546 (.split 4 7 l482 (.split 4 8 l695 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l478 (.dead 4))))))))))))))
noncomputable def d2629 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2626 (.split 11 14 l56 (.split 11 15 l479 (.dead 11))))))))))))))
noncomputable def d2632 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l564 (.split 13 3 l645 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l703 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 d2629 (.split 13 14 l704 (.split 13 15 l480 (.dead 13))))))))))))))
noncomputable def d2635 : Cert := (.split 7 0 d2583 (.split 7 1 l453 (.split 7 2 l554 (.split 7 3 l455 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d2632 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d2673 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l545 (.split 4 3 l444 (.split 4 6 l546 (.split 4 7 l473 (.split 4 8 l695 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l714 (.dead 4))))))))))))))
noncomputable def d2676 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2673 (.split 11 14 l56 (.split 11 15 l716 (.dead 11))))))))))))))
noncomputable def d2679 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l564 (.split 13 3 l460 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l703 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 d2676 (.split 13 14 l704 (.split 13 15 l717 (.dead 13))))))))))))))
noncomputable def d2722 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l545 (.split 4 3 l643 (.split 4 6 l546 (.split 4 7 l482 (.split 4 8 l695 (.split 4 9 l547 (.split 4 10 l548 (.split 4 11 l549 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l478 (.dead 4))))))))))))))
noncomputable def d2725 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2722 (.split 11 14 l56 (.split 11 15 l479 (.dead 11))))))))))))))
noncomputable def d2728 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l564 (.split 13 3 l645 (.split 13 4 l565 (.split 13 6 l566 (.split 13 8 l703 (.split 13 9 l567 (.split 13 10 l568 (.split 13 11 l569 (.split 13 12 d2725 (.split 13 14 l704 (.split 13 15 l480 (.dead 13))))))))))))))
noncomputable def d2731 : Cert := (.split 7 0 d2679 (.split 7 1 l453 (.split 7 2 l554 (.split 7 3 l455 (.split 7 4 l555 (.split 7 5 l556 (.split 7 6 l557 (.split 7 9 l558 (.split 7 10 l559 (.split 7 11 l560 (.split 7 12 d2728 (.split 7 13 l561 (.split 7 14 l562 (.dead 7))))))))))))))
noncomputable def d2738 : Cert := (.split 5 0 (.leaf [1,2,3,4,13,7,8] [6,5,0,12] 1 0) (.split 5 1 d2635 (.split 5 2 l550 (.split 5 3 l19 (.split 5 4 l551 (.split 5 6 l20 (.split 5 8 d2731 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 l552 (.split 5 12 l23 (.split 5 13 l553 (.split 5 15 (.leaf [1,2,3,4,13,7,8] [6,5,15,0,12] 1 0) (.dead 5))))))))))))))
noncomputable def d2741 : Cert := (.split 15 1 l465 (.split 15 2 l570 (.split 15 3 l467 (.split 15 4 l571 (.split 15 5 l572 (.split 15 6 l573 (.split 15 7 l574 (.split 15 9 l575 (.split 15 10 l576 (.split 15 11 l577 (.split 15 12 d2738 (.split 15 13 l578 (.split 15 14 l579 (.dead 15))))))))))))))
noncomputable def d2753 : Cert := (.split 14 0 (.leaf [1,2,3,4,13,7,8] [6,5,14,0,12] 1 0) (.split 14 1 d2741 (.split 14 2 l115 (.split 14 3 l65 (.split 14 4 l249 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l271 (.split 14 12 l70 (.split 14 13 l297 (.split 14 15 (.leaf [1,2,3,4,13,7,8] [6,5,14,15,0,12] 1 0) (.dead 14))))))))))))))
noncomputable def d2762 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l440 (.split 3 5 (.leaf [1,2,3,5,14,8] [6,4,13,7,15,0,12] 1 1) (.split 3 6 d2753 (.split 3 7 l14 (.split 3 8 l693 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l441 (.split 3 13 l17 (.split 3 14 l694 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d2766 : Cert := (.split 0 3 d2506 (.split 0 4 l535 (.split 0 5 l536 (.split 0 6 l537 (.split 0 7 l538 (.split 0 8 d2524 (.split 0 9 (.leaf [1,2,3,12,8] [6,5,7,15,0,9,10] 1 0) (.split 0 10 (.leaf [1,2,3,12,8] [6,5,7,15,0,10] 1 0) (.split 0 11 l541 (.split 0 12 d2762 (.split 0 13 l542 (.split 0 14 l543 (.split 0 15 l544 (.dead 0))))))))))))))
noncomputable def d2783 : Cert := (.split 0 3 l332 (.split 0 4 l159 (.split 0 5 l160 (.split 0 6 l161 (.split 0 7 l162 (.split 0 8 (.leaf [1,2] [6,5,7,8,0] 0 3) (.split 0 9 l723 (.split 0 10 l724 (.split 0 11 (.leaf [1,2] [6,4,5,7,8,0,11] 0 1) (.split 0 12 (.leaf [1,2] [6,5,7,8,0,12] 0 0) (.split 0 13 l166 (.split 0 14 l167 (.split 0 15 l168 (.dead 0))))))))))))))
noncomputable def d2802 : Cert := (.split 0 3 l333 (.split 0 4 l159 (.split 0 5 l160 (.split 0 6 l161 (.split 0 7 l162 (.split 0 8 (.leaf [1,2,9,10] [6,5,7,8,0] 1 3) (.split 0 9 l723 (.split 0 10 l724 (.split 0 11 (.leaf [1,2,9,10] [6,4,5,7,8,0,11] 1 1) (.split 0 12 (.leaf [1,2,9,10] [6,5,7,8,0,12] 1 0) (.split 0 13 l166 (.split 0 14 l167 (.split 0 15 l168 (.dead 0))))))))))))))
noncomputable def d2808 : Cert := (.split 2 0 l725 (.split 2 1 d2783 (.split 2 4 l726 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l171 (.split 2 8 l8 (.split 2 9 d2802 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l727 (.split 2 14 l11 (.split 2 15 l173 (.dead 2))))))))))))))
noncomputable def d2823 : Cert := (.split 15 1 (.leaf [1,9,3,12,14,7,15] [6,4,5,0,2,11] 0 1) (.split 15 2 l813 (.split 15 3 (.leaf [1,9,3,12,14,7,15] [6,4,5,0,2,11] 2 1) (.split 15 4 l814 (.split 15 5 l815 (.split 15 6 l816 (.split 15 7 l817 (.split 15 9 l818 (.split 15 10 l819 (.split 15 11 l820 (.split 15 12 (.leaf [1,9,3,12,14,7,15] [6,4,5,0,2,11] 3 1) (.split 15 13 l821 (.split 15 14 (.leaf [1,9,3,12,14,7,15] [6,4,5,0,2,11] 4 1) (.dead 15))))))))))))))
noncomputable def d2848 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d2866 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 (.leaf [1,3,4,15] [6,5,7,8,2,11,13] 1 1) (.dead 4))))))))))))))
noncomputable def d2881 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d2882 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2848 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2866 (.split 11 14 l56 (.split 11 15 d2881 (.dead 11))))))))))))))
noncomputable def d2903 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d2921 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l858 (.dead 4))))))))))))))
noncomputable def d2936 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d2937 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2903 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2921 (.split 11 14 l56 (.split 11 15 d2936 (.dead 11))))))))))))))
noncomputable def d2958 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d2976 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l858 (.dead 4))))))))))))))
noncomputable def d2991 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d2992 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d2958 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d2976 (.split 11 14 l56 (.split 11 15 d2991 (.dead 11))))))))))))))
noncomputable def d2998 : Cert := (.split 1 0 l0 (.split 1 3 d2882 (.split 1 4 l1 (.split 1 5 l836 (.split 1 6 d2937 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d2992 (.split 1 11 l3 (.split 1 12 l840 (.split 1 13 l4 (.split 1 14 l841 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d3020 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d3038 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l858 (.dead 4))))))))))))))
noncomputable def d3053 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d3054 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3020 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d3038 (.split 11 14 l56 (.split 11 15 d3053 (.dead 11))))))))))))))
noncomputable def d3075 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d3093 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l858 (.dead 4))))))))))))))
noncomputable def d3108 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d3109 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3075 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d3093 (.split 11 14 l56 (.split 11 15 d3108 (.dead 11))))))))))))))
noncomputable def d3130 : Cert := (.split 13 0 l360 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l642 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l619 (.split 13 14 l589 (.split 13 15 l845 (.dead 13))))))))))))))
noncomputable def d3148 : Cert := (.split 4 0 l358 (.split 4 1 l334 (.split 4 2 l787 (.split 4 3 l382 (.split 4 6 l788 (.split 4 7 l846 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l581 (.split 4 15 l858 (.dead 4))))))))))))))
noncomputable def d3163 : Cert := (.split 7 0 l606 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l378 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l479 (.split 7 13 l802 (.split 7 14 l851 (.dead 7))))))))))))))
noncomputable def d3164 : Cert := (.split 11 0 l359 (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3130 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d3148 (.split 11 14 l56 (.split 11 15 d3163 (.dead 11))))))))))))))
noncomputable def d3170 : Cert := (.split 1 0 l0 (.split 1 3 d3054 (.split 1 4 l1 (.split 1 5 l836 (.split 1 6 d3109 (.split 1 7 l2 (.split 1 8 l599 (.split 1 10 d3164 (.split 1 11 l3 (.split 1 12 l840 (.split 1 13 l4 (.split 1 14 l841 (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d3178 : Cert := (.split 9 0 l35 (.split 9 1 l36 (.split 9 2 d2998 (.split 9 4 l37 (.split 9 5 l838 (.split 9 6 d3170 (.split 9 7 l38 (.split 9 8 l601 (.split 9 11 l39 (.split 9 12 (.leaf [1,9,12,14,8,0] [6,4,5,7,15,3] 0 1) (.split 9 13 l40 (.split 9 14 (.leaf [1,9,14,8,0] [6,4,5,7,15,3] 0 1) (.split 9 15 l41 (.dead 9))))))))))))))
noncomputable def d3199 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l404 (.split 3 5 l837 (.split 3 6 l654 (.split 3 7 l14 (.split 3 8 l655 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l406 (.split 3 13 l17 (.split 3 14 (.leaf [1,2,3,14,8] [6,5,7,15,12] 1 0) (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d3226 : Cert := (.split 7 0 l607 (.split 7 1 l344 (.split 7 2 l795 (.split 7 3 l379 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l480 (.split 7 13 l802 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d3227 : Cert := (.split 13 0 l875 (.split 13 1 l348 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 l589 (.split 13 15 d3226 (.dead 13))))))))))))))
noncomputable def d3228 : Cert := (.split 15 1 l354 (.split 15 2 l813 (.split 15 3 d3178 (.split 15 4 l814 (.split 15 5 l815 (.split 15 6 l816 (.split 15 7 l817 (.split 15 9 l818 (.split 15 10 l819 (.split 15 11 l820 (.split 15 12 d3199 (.split 15 13 l821 (.split 15 14 d3227 (.dead 15))))))))))))))
noncomputable def d3242 : Cert := (.split 11 0 (.leaf [1,9,3,4,5] [6,2,11,0] 0 1) (.split 11 1 l346 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l649 (.split 11 8 l53 (.split 11 9 l347 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 (.leaf [1,9,3,4,5] [6,2,11,13,7,8] 0 1) (.split 11 14 l56 (.split 11 15 l650 (.dead 11))))))))))))))
noncomputable def d3261 : Cert := (.split 2 0 (.leaf [1,2,0] [6,11,3,12] 0 0) (.split 2 1 (.leaf [1,2] [6,11,3,12] 0 0) (.split 2 4 l632 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l633 (.split 2 8 l8 (.split 2 9 (.leaf [1,2,9,10] [6,11,3,12] 1 0) (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l634 (.split 2 14 l11 (.split 2 15 l635 (.dead 2))))))))))))))
noncomputable def d3266 : Cert := (.split 6 0 l584 (.split 6 1 d3228 (.split 6 2 d3242 (.split 6 3 l24 (.split 6 7 l585 (.split 6 8 (.leaf [1,2,11,4,5] [6,8,0,3,12] 0 0) (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 d3261 (.split 6 12 l27 (.split 6 13 l586 (.split 6 14 l598 (.split 6 15 l587 (.dead 6))))))))))))))
noncomputable def d3311 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l203 (.split 14 3 l65 (.split 14 4 (.leaf [1,2,3,4,13,14] [6,5,7,0,8] 3 3) (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l906 (.split 14 12 l70 (.split 14 13 (.leaf [1,2,3,4,13,14] [6,5,7,0,8] 4 3) (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3313 : Cert := (.split 13 0 l875 (.split 13 1 l686 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 d3311 (.split 13 15 l911 (.dead 13))))))))))))))
noncomputable def d3349 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l203 (.split 14 3 l65 (.split 14 4 l918 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l906 (.split 14 12 l70 (.split 14 13 l919 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3351 : Cert := (.split 13 0 l875 (.split 13 1 l686 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 d3349 (.split 13 15 l879 (.dead 13))))))))))))))
noncomputable def d3352 : Cert := (.split 7 0 d3313 (.split 7 1 l681 (.split 7 2 l795 (.split 7 3 l682 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l683 (.split 7 13 l802 (.split 7 14 d3351 (.dead 7))))))))))))))
noncomputable def d3383 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l203 (.split 14 3 l65 (.split 14 4 l918 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l906 (.split 14 12 l70 (.split 14 13 l919 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3385 : Cert := (.split 13 0 l875 (.split 13 1 l686 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 d3383 (.split 13 15 l911 (.dead 13))))))))))))))
noncomputable def d3421 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l203 (.split 14 3 l65 (.split 14 4 l918 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l906 (.split 14 12 l70 (.split 14 13 l919 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3423 : Cert := (.split 13 0 l875 (.split 13 1 l686 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 d3421 (.split 13 15 l879 (.dead 13))))))))))))))
noncomputable def d3424 : Cert := (.split 7 0 d3385 (.split 7 1 l681 (.split 7 2 l795 (.split 7 3 l682 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l683 (.split 7 13 l802 (.split 7 14 d3423 (.dead 7))))))))))))))
noncomputable def d3426 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l867 (.split 3 5 l837 (.split 3 6 d3352 (.split 3 7 l14 (.split 3 8 l868 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l869 (.split 3 13 l17 (.split 3 14 d3424 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d3427 : Cert := (.split 15 1 l689 (.split 15 2 l813 (.split 15 3 l690 (.split 15 4 l814 (.split 15 5 l815 (.split 15 6 l816 (.split 15 7 l817 (.split 15 9 l818 (.split 15 10 l819 (.split 15 11 l820 (.split 15 12 l691 (.split 15 13 l821 (.split 15 14 d3426 (.dead 15))))))))))))))
noncomputable def d3480 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l787 (.split 4 3 l444 (.split 4 6 l788 (.split 4 7 l929 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l930 (.dead 4))))))))))))))
noncomputable def d3483 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d3480 (.split 11 14 l56 (.split 11 15 l856 (.dead 11))))))))))))))
noncomputable def d3498 : Cert := (.split 7 0 l911 (.split 7 1 l453 (.split 7 2 l795 (.split 7 3 l455 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l480 (.split 7 13 l802 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d3499 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l804 (.split 13 3 l460 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 d3483 (.split 13 14 l704 (.split 13 15 d3498 (.dead 13))))))))))))))
noncomputable def d3535 : Cert := (.split 4 0 l407 (.split 4 1 l442 (.split 4 2 l787 (.split 4 3 l444 (.split 4 6 l788 (.split 4 7 l929 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l483 (.split 4 14 l696 (.split 4 15 l930 (.dead 4))))))))))))))
noncomputable def d3538 : Cert := (.split 11 0 l409 (.split 11 1 l456 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 l619 (.split 11 8 l53 (.split 11 9 l457 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 d3535 (.split 11 14 l56 (.split 11 15 l856 (.dead 11))))))))))))))
noncomputable def d3553 : Cert := (.split 7 0 l911 (.split 7 1 l453 (.split 7 2 l795 (.split 7 3 l455 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l480 (.split 7 13 l802 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d3554 : Cert := (.split 13 0 l413 (.split 13 1 l458 (.split 13 2 l804 (.split 13 3 l460 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 d3538 (.split 13 14 l704 (.split 13 15 d3553 (.dead 13))))))))))))))
noncomputable def d3562 : Cert := (.split 9 0 l35 (.split 9 1 l36 (.split 9 2 d3499 (.split 9 4 l37 (.split 9 5 l838 (.split 9 6 d3554 (.split 9 7 l38 (.split 9 8 (.leaf [1,9,8,0] [6,5,7,15,12] 0 0) (.split 9 11 l39 (.split 9 12 (.leaf [1,9,12,4,13,7,15,0] [6,5,14,8,2,3] 0 0) (.split 9 13 l40 (.split 9 14 (.leaf [1,9,14,8,0] [6,5,7,15,12] 0 0) (.split 9 15 l41 (.dead 9))))))))))))))
noncomputable def d3589 : Cert := (.split 7 0 l911 (.split 7 1 l453 (.split 7 2 l795 (.split 7 3 l455 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l480 (.split 7 13 l802 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d3590 : Cert := (.split 13 0 l875 (.split 13 1 l458 (.split 13 2 l804 (.split 13 3 l876 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l877 (.split 13 14 l704 (.split 13 15 d3589 (.dead 13))))))))))))))
noncomputable def d3591 : Cert := (.split 15 1 l465 (.split 15 2 l813 (.split 15 3 l467 (.split 15 4 l814 (.split 15 5 l815 (.split 15 6 l816 (.split 15 7 l817 (.split 15 9 l818 (.split 15 10 l819 (.split 15 11 l820 (.split 15 12 d3562 (.split 15 13 l821 (.split 15 14 d3590 (.dead 15))))))))))))))
noncomputable def d3600 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l440 (.split 3 5 l837 (.split 3 6 d3591 (.split 3 7 l14 (.split 3 8 l693 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l441 (.split 3 13 l17 (.split 3 14 l694 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d3660 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l965 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3668 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d3660 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,7,0] [6,5,14,8,11,3] 0 0) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d3689 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l965 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3697 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d3689 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l968 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d3705 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d3668 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d3697 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l966 (.split 2 14 l11 (.split 2 15 l907 (.dead 2))))))))))))))
noncomputable def d3717 : Cert := (.split 6 0 l948 (.split 6 1 d3705 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d3725 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3717 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l473 (.split 11 14 l56 (.split 11 15 l910 (.dead 11))))))))))))))
noncomputable def d3757 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l965 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3765 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d3757 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,13,7,0] [6,5,14,8,11,3] 0 0) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d3786 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l965 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3794 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d3786 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l968 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d3802 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d3765 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d3794 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l969 (.split 2 14 l11 (.split 2 15 l907 (.dead 2))))))))))))))
noncomputable def d3814 : Cert := (.split 6 0 l948 (.split 6 1 d3802 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d3822 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3814 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l970 (.split 11 14 l56 (.split 11 15 l910 (.dead 11))))))))))))))
noncomputable def d3824 : Cert := (.split 4 0 l870 (.split 4 1 l945 (.split 4 2 l787 (.split 4 3 l946 (.split 4 6 l788 (.split 4 7 d3725 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l947 (.split 4 14 d3822 (.split 4 15 l908 (.dead 4))))))))))))))
noncomputable def d3826 : Cert := (.split 13 0 l875 (.split 13 1 l959 (.split 13 2 l804 (.split 13 3 l960 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l961 (.split 13 14 d3824 (.split 13 15 l911 (.dead 13))))))))))))))
noncomputable def d3877 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,7,15,0] [6,5,14,8,11,3] 0 0) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d3888 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d3877 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3906 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d3917 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d3906 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d3925 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d3888 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d3917 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l973 (.split 2 14 l11 (.split 2 15 l915 (.dead 2))))))))))))))
noncomputable def d3937 : Cert := (.split 6 0 l948 (.split 6 1 d3925 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d3945 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d3937 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l974 (.split 11 14 l56 (.split 11 15 l851 (.dead 11))))))))))))))
noncomputable def d3974 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,13,7,15,0] [6,5,14,8,11,3] 0 0) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d3985 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d3974 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4003 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d4014 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d4003 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4022 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d3985 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d4014 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l977 (.split 2 14 l11 (.split 2 15 l915 (.dead 2))))))))))))))
noncomputable def d4034 : Cert := (.split 6 0 l948 (.split 6 1 d4022 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d4042 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d4034 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l978 (.split 11 14 l56 (.split 11 15 l851 (.dead 11))))))))))))))
noncomputable def d4044 : Cert := (.split 4 0 l870 (.split 4 1 l945 (.split 4 2 l787 (.split 4 3 l946 (.split 4 6 l788 (.split 4 7 d3945 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l947 (.split 4 14 d4042 (.split 4 15 l916 (.dead 4))))))))))))))
noncomputable def d4046 : Cert := (.split 13 0 l875 (.split 13 1 l959 (.split 13 2 l804 (.split 13 3 l960 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l961 (.split 13 14 d4044 (.split 13 15 l879 (.dead 13))))))))))))))
noncomputable def d4047 : Cert := (.split 7 0 d3826 (.split 7 1 l954 (.split 7 2 l795 (.split 7 3 l955 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l956 (.split 7 13 l802 (.split 7 14 d4046 (.dead 7))))))))))))))
noncomputable def d4096 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4104 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d4096 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,7,0] [6,5,14,8,11,3] 0 2) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4125 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4133 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d4125 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4141 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d4104 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d4133 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l966 (.split 2 14 l11 (.split 2 15 l907 (.dead 2))))))))))))))
noncomputable def d4153 : Cert := (.split 6 0 l948 (.split 6 1 d4141 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d4161 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d4153 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l473 (.split 11 14 l56 (.split 11 15 l910 (.dead 11))))))))))))))
noncomputable def d4193 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4201 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d4193 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,13,7,0] [6,5,14,8,11,3] 0 2) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4222 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 l219 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4230 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 d4222 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4238 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d4201 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d4230 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l969 (.split 2 14 l11 (.split 2 15 l907 (.dead 2))))))))))))))
noncomputable def d4250 : Cert := (.split 6 0 l948 (.split 6 1 d4238 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d4258 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d4250 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l970 (.split 11 14 l56 (.split 11 15 l910 (.dead 11))))))))))))))
noncomputable def d4260 : Cert := (.split 4 0 l870 (.split 4 1 l945 (.split 4 2 l787 (.split 4 3 l946 (.split 4 6 l788 (.split 4 7 d4161 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l947 (.split 4 14 d4258 (.split 4 15 l908 (.dead 4))))))))))))))
noncomputable def d4262 : Cert := (.split 13 0 l875 (.split 13 1 l959 (.split 13 2 l804 (.split 13 3 l960 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l961 (.split 13 14 d4260 (.split 13 15 l911 (.dead 13))))))))))))))
noncomputable def d4313 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,2,4,7,15,0] [6,5,14,8,11,3] 0 2) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d4324 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d4313 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4342 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d4353 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d4342 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4361 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d4324 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d4353 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l973 (.split 2 14 l11 (.split 2 15 l915 (.dead 2))))))))))))))
noncomputable def d4373 : Cert := (.split 6 0 l948 (.split 6 1 d4361 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d4381 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d4373 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l974 (.split 11 14 l56 (.split 11 15 l851 (.dead 11))))))))))))))
noncomputable def d4410 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,3,14,8,11] [6,4,5,7,15,0,2] 2 1) (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d4421 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d4410 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l254 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4439 : Cert := (.split 8 1 l803 (.split 8 3 l28 (.split 8 4 l616 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l976 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d4450 : Cert := (.split 14 0 l810 (.split 14 1 l811 (.split 14 2 d4439 (.split 14 3 l65 (.split 14 4 l244 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l255 (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l812 (.dead 14))))))))))))))
noncomputable def d4458 : Cert := (.split 2 0 l866 (.split 2 1 l940 (.split 2 4 d4421 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 d4450 (.split 2 8 l8 (.split 2 9 l941 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l977 (.split 2 14 l11 (.split 2 15 l915 (.dead 2))))))))))))))
noncomputable def d4470 : Cert := (.split 6 0 l948 (.split 6 1 d4458 (.split 6 2 l649 (.split 6 3 l24 (.split 6 7 l949 (.split 6 8 l950 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l651 (.split 6 12 l27 (.split 6 13 l951 (.split 6 14 l952 (.split 6 15 l953 (.dead 6))))))))))))))
noncomputable def d4478 : Cert := (.split 11 0 l874 (.split 11 1 l957 (.split 11 2 l50 (.split 11 5 l51 (.split 11 6 l52 (.split 11 7 d4470 (.split 11 8 l53 (.split 11 9 l958 (.split 11 10 l54 (.split 11 12 l55 (.split 11 13 l978 (.split 11 14 l56 (.split 11 15 l851 (.dead 11))))))))))))))
noncomputable def d4480 : Cert := (.split 4 0 l870 (.split 4 1 l945 (.split 4 2 l787 (.split 4 3 l946 (.split 4 6 l788 (.split 4 7 d4381 (.split 4 8 l789 (.split 4 9 l790 (.split 4 10 l209 (.split 4 11 l791 (.split 4 12 l947 (.split 4 14 d4478 (.split 4 15 l916 (.dead 4))))))))))))))
noncomputable def d4482 : Cert := (.split 13 0 l875 (.split 13 1 l959 (.split 13 2 l804 (.split 13 3 l960 (.split 13 4 l805 (.split 13 6 l806 (.split 13 8 l807 (.split 13 9 l808 (.split 13 10 l223 (.split 13 11 l809 (.split 13 12 l961 (.split 13 14 d4480 (.split 13 15 l879 (.dead 13))))))))))))))
noncomputable def d4483 : Cert := (.split 7 0 d4262 (.split 7 1 l954 (.split 7 2 l795 (.split 7 3 l955 (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 l956 (.split 7 13 l802 (.split 7 14 d4482 (.dead 7))))))))))))))
noncomputable def d4485 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 (.leaf [1,2,3] [6,5,14,8,0] 1 2) (.split 3 5 l837 (.split 3 6 d4047 (.split 3 7 l14 (.split 3 8 (.leaf [1,2,3,8] [6,5,7,15,0,14] 1 2) (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 (.leaf [1,2,3,11] [6,5,14,8,0] 2 2) (.split 3 13 l17 (.split 3 14 d4483 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d4486 : Cert := (.split 15 1 l962 (.split 15 2 l813 (.split 15 3 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0] 2 2) (.split 15 4 l814 (.split 15 5 l815 (.split 15 6 l816 (.split 15 7 l817 (.split 15 9 l818 (.split 15 10 l819 (.split 15 11 l820 (.split 15 12 (.leaf [1,2,3,4,13,7,15,12] [6,5,14,8,0] 3 2) (.split 15 13 l821 (.split 15 14 d4485 (.dead 15))))))))))))))
noncomputable def d4488 : Cert := (.split 0 3 d3266 (.split 0 4 l778 (.split 0 5 l779 (.split 0 6 l780 (.split 0 7 l781 (.split 0 8 d3427 (.split 0 9 (.leaf [1,2,3,12,14,8] [6,5,7,15,0,9,10] 1 0) (.split 0 10 (.leaf [1,2,3,12,14,8] [6,5,7,15,0,10] 1 0) (.split 0 11 l784 (.split 0 12 d3600 (.split 0 13 l785 (.split 0 14 d4486 (.split 0 15 l786 (.dead 0))))))))))))))
noncomputable def d4512 : Cert := (.split 7 0 (.leaf [1,9,3,12,14,7,0] [6,4,5,15,8,2,11] 0 1) (.split 7 1 (.leaf [1,9,3,12,14,7] [6,4,5,15,0,2,11] 0 1) (.split 7 2 l795 (.split 7 3 (.leaf [1,9,3,12,14,7] [6,4,5,15,0,2,11] 2 1) (.split 7 4 l796 (.split 7 5 l797 (.split 7 6 l798 (.split 7 9 l799 (.split 7 10 l800 (.split 7 11 l801 (.split 7 12 (.leaf [1,9,3,12,14,7] [6,4,5,15,0,2,11] 3 1) (.split 7 13 l802 (.split 7 14 (.leaf [1,9,3,12,14,7] [6,4,5,15,0,2,11] 4 1) (.dead 7))))))))))))))
noncomputable def d4513 : Cert := (.split 5 0 d2823 (.split 5 1 d4488 (.split 5 2 l210 (.split 5 3 l19 (.split 5 4 (.leaf [1,2,3,12,14,8] [6,4,5] 1 1) (.split 5 6 l20 (.split 5 8 l212 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 (.leaf [1,2,3,12,14,8] [6,4,5,11] 1 1) (.split 5 12 l23 (.split 5 13 (.leaf [1,2,3,12,14,8] [6,5,13] 1 1) (.split 5 15 d4512 (.dead 5))))))))))))))
noncomputable def d4515 : Cert := (.split 12 0 l57 (.split 12 1 l58 (.split 12 2 d565 (.split 12 3 l59 (.split 12 5 d632 (.split 12 7 l60 (.split 12 8 d2766 (.split 12 9 l61 (.split 12 10 l62 (.split 12 11 d2808 (.split 12 13 l63 (.split 12 14 d4513 (.split 12 15 l64 (.dead 12))))))))))))))
noncomputable def d4530 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,8,4,13,7] [6,5,14,0,2,3,12] 3 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 (.leaf [1,9,10,8,7] [6,4,5,14,0,2,3] 3 1) (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,10,8,11,4,13,7] [6,5,14,0,2,3,12] 3 0) (.split 8 12 l33 (.split 8 13 (.leaf [1,9,10,8,13,7] [6,4,5,14,0,2,3] 3 1) (.split 8 14 l34 (.split 8 15 (.leaf [1,9,10,8,15] [6,4,5,14,0,2,3] 3 1) (.dead 8))))))))))))))
noncomputable def d4546 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l134 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l135 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l136 (.split 8 12 l33 (.split 8 13 l137 (.split 8 14 l34 (.split 8 15 l138 (.dead 8))))))))))))))
noncomputable def d4563 : Cert := (.split 0 3 l354 (.split 0 4 l535 (.split 0 5 l536 (.split 0 6 l537 (.split 0 7 l538 (.split 0 8 l689 (.split 0 9 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,9,10] 0 3) (.split 0 10 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,10] 0 3) (.split 0 11 l541 (.split 0 12 l465 (.split 0 13 l542 (.split 0 14 l962 (.split 0 15 l544 (.dead 0))))))))))))))
noncomputable def d4606 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,8,4,13] [6,5,7,0,2,3] 1 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,10,8,11,4,13] [6,5,7,0,2,3] 1 0) (.split 8 12 l33 (.split 8 13 (.leaf [1,9,10,8,13] [6,5,7,0,2,3] 1 0) (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4612 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4606 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1101 (.dead 13))))))))))))))
noncomputable def d4639 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1114 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1115 (.split 8 12 l33 (.split 8 13 l1116 (.split 8 14 l34 (.split 8 15 l1110 (.dead 8))))))))))))))
noncomputable def d4645 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4639 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1112 (.dead 13))))))))))))))
noncomputable def d4651 : Cert := (.split 7 0 d4612 (.split 7 1 l1098 (.split 7 2 l1007 (.split 7 3 l1008 (.split 7 4 l1009 (.split 7 5 l1010 (.split 7 6 l1011 (.split 7 9 d4645 (.split 7 10 l1061 (.split 7 11 l1012 (.split 7 12 l1013 (.split 7 13 l1014 (.split 7 14 l1015 (.dead 7))))))))))))))
noncomputable def d4663 : Cert := (.split 6 0 l1096 (.split 6 1 d4651 (.split 6 2 l1005 (.split 6 3 l24 (.split 6 7 l1083 (.split 6 8 l1097 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1006 (.split 6 12 l27 (.split 6 13 l1084 (.split 6 14 l1099 (.split 6 15 l1085 (.dead 6))))))))))))))
noncomputable def d4689 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1114 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1115 (.split 8 12 l33 (.split 8 13 l1116 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4695 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4689 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1101 (.dead 13))))))))))))))
noncomputable def d4722 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1114 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1115 (.split 8 12 l33 (.split 8 13 l1116 (.split 8 14 l34 (.split 8 15 l1110 (.dead 8))))))))))))))
noncomputable def d4728 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4722 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1112 (.dead 13))))))))))))))
noncomputable def d4734 : Cert := (.split 7 0 d4695 (.split 7 1 l1098 (.split 7 2 l1007 (.split 7 3 l1008 (.split 7 4 l1009 (.split 7 5 l1010 (.split 7 6 l1011 (.split 7 9 d4728 (.split 7 10 l1061 (.split 7 11 l1012 (.split 7 12 l1013 (.split 7 13 l1014 (.split 7 14 l1015 (.dead 7))))))))))))))
noncomputable def d4746 : Cert := (.split 6 0 l1096 (.split 6 1 d4734 (.split 6 2 l1005 (.split 6 3 l24 (.split 6 7 l1083 (.split 6 8 l1097 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1006 (.split 6 12 l27 (.split 6 13 l1084 (.split 6 14 (.leaf [1,2,11,4,5,8] [6,14,7,15,9,3] 1 0) (.split 6 15 l1085 (.dead 6))))))))))))))
noncomputable def d4753 : Cert := (.split 5 0 l1095 (.split 5 1 d4663 (.split 5 2 l1001 (.split 5 3 l19 (.split 5 4 l1002 (.split 5 6 l20 (.split 5 8 d4746 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 l1003 (.split 5 12 l23 (.split 5 13 l1004 (.split 5 15 l1082 (.dead 5))))))))))))))
noncomputable def d4777 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,8,4,13] [6,5,7,0,2,3,12] 1 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,10,8,11,4,13] [6,5,7,0,2,3,12] 1 0) (.split 8 12 l33 (.split 8 13 (.leaf [1,9,3,8,13] [6,4,5,7,0,2,11] 1 1) (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4783 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4777 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1121 (.dead 13))))))))))))))
noncomputable def d4810 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1129 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1130 (.split 8 12 l33 (.split 8 13 l1131 (.split 8 14 l34 (.split 8 15 l1110 (.dead 8))))))))))))))
noncomputable def d4816 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4810 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1128 (.dead 13))))))))))))))
noncomputable def d4822 : Cert := (.split 7 0 d4783 (.split 7 1 l1098 (.split 7 2 l1007 (.split 7 3 l1008 (.split 7 4 l1009 (.split 7 5 l1010 (.split 7 6 l1011 (.split 7 9 d4816 (.split 7 10 l1061 (.split 7 11 l1012 (.split 7 12 l1013 (.split 7 13 l1014 (.split 7 14 l1015 (.dead 7))))))))))))))
noncomputable def d4834 : Cert := (.split 6 0 l1096 (.split 6 1 d4822 (.split 6 2 l1005 (.split 6 3 l24 (.split 6 7 l1083 (.split 6 8 l1097 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1006 (.split 6 12 l27 (.split 6 13 l1084 (.split 6 14 l1099 (.split 6 15 l1085 (.dead 6))))))))))))))
noncomputable def d4860 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1129 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1130 (.split 8 12 l33 (.split 8 13 l1131 (.split 8 14 l34 (.split 8 15 l909 (.dead 8))))))))))))))
noncomputable def d4866 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4860 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1121 (.dead 13))))))))))))))
noncomputable def d4893 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l1129 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1130 (.split 8 12 l33 (.split 8 13 l1131 (.split 8 14 l34 (.split 8 15 l1110 (.dead 8))))))))))))))
noncomputable def d4899 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1017 (.split 13 3 l1018 (.split 13 4 l1019 (.split 13 6 l1020 (.split 13 8 l1091 (.split 13 9 d4893 (.split 13 10 l1062 (.split 13 11 l1021 (.split 13 12 l1022 (.split 13 14 l1092 (.split 13 15 l1128 (.dead 13))))))))))))))
noncomputable def d4905 : Cert := (.split 7 0 d4866 (.split 7 1 l1098 (.split 7 2 l1007 (.split 7 3 l1008 (.split 7 4 l1009 (.split 7 5 l1010 (.split 7 6 l1011 (.split 7 9 d4899 (.split 7 10 l1061 (.split 7 11 l1012 (.split 7 12 l1013 (.split 7 13 l1014 (.split 7 14 l1015 (.dead 7))))))))))))))
noncomputable def d4917 : Cert := (.split 6 0 l1096 (.split 6 1 d4905 (.split 6 2 l1005 (.split 6 3 l24 (.split 6 7 l1083 (.split 6 8 l1097 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1006 (.split 6 12 l27 (.split 6 13 l1084 (.split 6 14 (.leaf [1,2,11,4,5,8] [6,14,7,15,9,3,12] 1 0) (.split 6 15 l1085 (.dead 6))))))))))))))
noncomputable def d4924 : Cert := (.split 5 0 l1095 (.split 5 1 d4834 (.split 5 2 l1001 (.split 5 3 l19 (.split 5 4 l1002 (.split 5 6 l20 (.split 5 8 d4917 (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 l1003 (.split 5 12 l23 (.split 5 13 l1004 (.split 5 15 l1082 (.dead 5))))))))))))))
noncomputable def d4931 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 (.leaf [1,2,3] [6,5,7,8,0,9,10] 1 3) (.split 3 5 l594 (.split 3 6 d4753 (.split 3 7 l14 (.split 3 8 d4924 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 (.leaf [1,2,3,11] [6,5,7,8,0,9,10] 2 3) (.split 3 13 l17 (.split 3 14 l595 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d4940 : Cert := (.split 1 0 l0 (.split 1 3 (.leaf [1,3,12,8,0] [6,4,5,7,15,9,10,2,11] 0 1) (.split 1 4 l1 (.split 1 5 (.leaf [1,5,14] [6,4,13,7,8,2,3] 0 1) (.split 1 6 d4931 (.split 1 7 l2 (.split 1 8 l1073 (.split 1 10 (.leaf [1,10,8,0] [6,4,5,7,15,9,3] 0 1) (.split 1 11 l3 (.split 1 12 (.leaf [1,12,8,0] [6,4,5,7,15,9,3] 0 1) (.split 1 13 l4 (.split 1 14 (.leaf [1,14] [6,4,5,7,8,2,3] 0 1) (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d4947 : Cert := (.split 0 3 l1068 (.split 0 4 l535 (.split 0 5 l536 (.split 0 6 l537 (.split 0 7 l538 (.split 0 8 l1069 (.split 0 9 d4940 (.split 0 10 (.leaf [1,9,3,4,13,7,15] [6,5,14,8,0,10] 1 3) (.split 0 11 l541 (.split 0 12 l1071 (.split 0 13 l542 (.split 0 14 l543 (.split 0 15 l544 (.dead 0))))))))))))))
noncomputable def d4953 : Cert := (.split 15 1 d4563 (.split 15 2 (.leaf [1,9,10,8,0] [6,4,5,7,15,2,3] 0 1) (.split 15 3 (.leaf [1,9,10,8,0] [6,4,5,7,15,3] 0 1) (.split 15 4 (.leaf [1,9,10,8,0] [6,4,5,7,15] 0 1) (.split 15 5 (.leaf [1,9,10,8,0] [6,5,7,15] 0 1) (.split 15 6 (.leaf [1,9,10,8,0] [6,5,7,15] 0 0) (.split 15 7 (.leaf [1,9,10,8,0] [6,5,7,15] 0 2) (.split 15 9 d4947 (.split 15 10 (.leaf [1,9,3,12,8,0] [6,4,5,7,15,10,2,11] 0 1) (.split 15 11 (.leaf [1,9,10,8,0] [6,4,5,7,15,11] 0 1) (.split 15 12 (.leaf [1,9,10,8,0] [6,5,7,15,12] 0 0) (.split 15 13 (.leaf [1,9,10,8,0] [6,4,13,7,15] 0 2) (.split 15 14 (.leaf [1,9,10,8,0] [6,5,7,15,14] 0 2) (.dead 15))))))))))))))
noncomputable def d4977 : Cert := (.split 2 0 l725 (.split 2 1 l188 (.split 2 4 l726 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l976 (.split 2 8 l8 (.split 2 9 l189 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l727 (.split 2 14 l11 (.split 2 15 l173 (.dead 2))))))))))))))
noncomputable def d4982 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 l180 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l181 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 d4977 (.split 8 12 l33 (.split 8 13 l182 (.split 8 14 l34 (.split 8 15 l183 (.dead 8))))))))))))))
noncomputable def d4986 : Cert := (.split 12 0 l57 (.split 12 1 l58 (.split 12 2 d4546 (.split 12 3 l59 (.split 12 5 l518 (.split 12 7 l60 (.split 12 8 d4953 (.split 12 9 l61 (.split 12 10 l62 (.split 12 11 d4982 (.split 12 13 l63 (.split 12 14 l811 (.split 12 15 l64 (.dead 12))))))))))))))
noncomputable def d5022 : Cert := (.split 7 0 l909 (.split 7 1 (.leaf [1,2,3,4,13,7] [6,5,14,8,15] 0 3) (.split 7 2 l1007 (.split 7 3 l1008 (.split 7 4 l1009 (.split 7 5 l1010 (.split 7 6 l1011 (.split 7 9 l1110 (.split 7 10 (.leaf [1,2,3,4,13,7,10] [6,5,14,8,15] 1 3) (.split 7 11 l1012 (.split 7 12 l1013 (.split 7 13 l1014 (.split 7 14 l1015 (.dead 7))))))))))))))
noncomputable def d5023 : Cert := (.split 8 1 l1016 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,8,4,13,7] [6,5,14,15,0,2,3,12] 3 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 (.leaf [1,9,10,8,7] [6,4,5,14,15,0,2,3] 3 1) (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,10,8,11,4,13,7] [6,5,14,15,0,2,3,12] 3 0) (.split 8 12 l33 (.split 8 13 (.leaf [1,9,10,8,13,7] [6,4,5,14,15,0,2,3] 3 1) (.split 8 14 l34 (.split 8 15 d5022 (.dead 8))))))))))))))
noncomputable def d5024 : Cert := (.split 14 0 d4530 (.split 14 1 d4986 (.split 14 2 (.leaf [1,9,10,8,0] [6,4,5,14,2,3] 0 1) (.split 14 3 l65 (.split 14 4 (.leaf [1,9,10,8,0] [6,4,5,14] 0 1) (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 (.leaf [1,9,10,8,0] [6,4,5,14,11] 0 1) (.split 14 12 l70 (.split 14 13 (.leaf [1,9,10,8,0] [6,5,14,13] 0 1) (.split 14 15 d5023 (.dead 14))))))))))))))
noncomputable def d5040 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3] 0 4) (.split 3 5 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3] 0 1) (.split 3 6 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3] 0 0) (.split 3 7 l14 (.split 3 8 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3] 0 3) (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3,11] 0 5) (.split 3 13 l17 (.split 3 14 (.leaf [1,9,10,12,4,13,7,15,0] [6,5,14,8,2,3] 0 2) (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d5055 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,14,7,8,4,13] [6,5,0,2,3,12] 4 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 (.leaf [1,9,10,14,7,8] [6,4,5,0,2,3] 4 1) (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 (.leaf [1,9,10,14,7,8,11,4,13] [6,5,0,2,3,12] 4 0) (.split 8 12 l33 (.split 8 13 (.leaf [1,9,10,14,7,8,13] [6,4,5,0,2,3] 4 1) (.split 8 14 l34 (.split 8 15 (.leaf [1,9,10,14,8,15] [6,4,5,0,2,3] 4 1) (.dead 8))))))))))))))
noncomputable def d5071 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 l134 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l135 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l136 (.split 8 12 l33 (.split 8 13 l137 (.split 8 14 l34 (.split 8 15 l138 (.dead 8))))))))))))))
noncomputable def d5088 : Cert := (.split 14 0 l1226 (.split 14 1 l1227 (.split 14 2 l115 (.split 14 3 l65 (.split 14 4 l249 (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 l271 (.split 14 12 l70 (.split 14 13 l297 (.split 14 15 l1228 (.dead 14))))))))))))))
noncomputable def d5112 : Cert := (.split 2 0 l725 (.split 2 1 l188 (.split 2 4 l726 (.split 2 5 l6 (.split 2 6 l7 (.split 2 7 l976 (.split 2 8 l8 (.split 2 9 l189 (.split 2 10 l9 (.split 2 12 l10 (.split 2 13 l727 (.split 2 14 l11 (.split 2 15 l173 (.dead 2))))))))))))))
noncomputable def d5117 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 l180 (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l181 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 d5112 (.split 8 12 l33 (.split 8 13 l182 (.split 8 14 l34 (.split 8 15 l183 (.dead 8))))))))))))))
noncomputable def d5132 : Cert := (.split 0 3 l354 (.split 0 4 l778 (.split 0 5 l779 (.split 0 6 l780 (.split 0 7 l781 (.split 0 8 l689 (.split 0 9 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,9,10] 0 2) (.split 0 10 (.leaf [1,2,3,4,13,7,15] [6,5,14,8,0,10] 0 2) (.split 0 11 l784 (.split 0 12 l465 (.split 0 13 l785 (.split 0 14 l962 (.split 0 15 l786 (.dead 0))))))))))))))
noncomputable def d5174 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,14,8,4,13] [6,5,7,15,0,2,3] 1 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1282 (.split 8 12 l33 (.split 8 13 (.leaf [1,9,10,14,8,13] [6,5,7,15,0,2,3] 1 0) (.split 8 14 l34 (.split 8 15 l1188 (.dead 8))))))))))))))
noncomputable def d5192 : Cert := (.split 7 0 l1121 (.split 7 1 l1309 (.split 7 2 l1210 (.split 7 3 l1211 (.split 7 4 l1212 (.split 7 5 l1213 (.split 7 6 l1214 (.split 7 9 l1128 (.split 7 10 l1285 (.split 7 11 l1215 (.split 7 12 l1216 (.split 7 13 l1217 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d5193 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1219 (.split 13 3 l1220 (.split 13 4 l1221 (.split 13 6 l1222 (.split 13 8 l1223 (.split 13 9 d5174 (.split 13 10 l223 (.split 13 11 l1224 (.split 13 12 l1225 (.split 13 14 l1308 (.split 13 15 d5192 (.dead 13))))))))))))))
noncomputable def d5220 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,14,8,4,13] [6,5,7,15,0,2,3,12] 1 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l1104 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1282 (.split 8 12 l33 (.split 8 13 (.leaf [1,9,3,14,8,13] [6,4,5,7,15,0,2,11] 1 1) (.split 8 14 l34 (.split 8 15 l1188 (.dead 8))))))))))))))
noncomputable def d5238 : Cert := (.split 7 0 l1121 (.split 7 1 l1309 (.split 7 2 l1210 (.split 7 3 l1211 (.split 7 4 l1212 (.split 7 5 l1213 (.split 7 6 l1214 (.split 7 9 l1128 (.split 7 10 l1285 (.split 7 11 l1215 (.split 7 12 l1216 (.split 7 13 l1217 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d5239 : Cert := (.split 13 0 l1089 (.split 13 1 l1090 (.split 13 2 l1219 (.split 13 3 l1220 (.split 13 4 l1221 (.split 13 6 l1222 (.split 13 8 l1223 (.split 13 9 d5220 (.split 13 10 l223 (.split 13 11 l1224 (.split 13 12 l1225 (.split 13 14 l1308 (.split 13 15 d5238 (.dead 13))))))))))))))
noncomputable def d5241 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 (.leaf [1,2,3] [6,5,7,15,9,10,14] 1 2) (.split 3 5 l837 (.split 3 6 d5193 (.split 3 7 l14 (.split 3 8 (.leaf [1,2,3,8] [6,5,7,15,9,10,14] 1 2) (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 (.leaf [1,2,3,11] [6,5,7,15,9,10,14] 2 2) (.split 3 13 l17 (.split 3 14 d5239 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d5253 : Cert := (.split 6 0 (.leaf [1,9,10,14,7,15] [6,0,2,3,12] 1 0) (.split 6 1 d5241 (.split 6 2 l1207 (.split 6 3 l24 (.split 6 7 (.leaf [1,2,3,4,5] [6,7,15,9,10,14] 0 1) (.split 6 8 l1208 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1209 (.split 6 12 l27 (.split 6 13 (.leaf [1,2,3,4,5] [6,13,7,15,9,10,14] 0 2) (.split 6 14 (.leaf [1,2,3,4,5] [6,14,7,15,9,10] 0 1) (.split 6 15 (.leaf [1,2,3,4,5] [6,15,9,10,14,7] 0 1) (.dead 6))))))))))))))
noncomputable def d5262 : Cert := (.split 1 0 l0 (.split 1 3 (.leaf [1,3,12,14,8,0] [6,4,5,7,15,9,10,2,11] 0 1) (.split 1 4 l1 (.split 1 5 l836 (.split 1 6 d5253 (.split 1 7 l2 (.split 1 8 l1073 (.split 1 10 (.leaf [1,10,14,8,0] [6,4,5,7,15,9,3] 0 1) (.split 1 11 l3 (.split 1 12 (.leaf [1,12,14,8,0] [6,4,5,7,15,9,3] 0 1) (.split 1 13 l4 (.split 1 14 (.leaf [1,14,8,0] [6,4,5,7,15,9,3] 0 1) (.split 1 15 l5 (.dead 1))))))))))))))
noncomputable def d5269 : Cert := (.split 0 3 l1068 (.split 0 4 l778 (.split 0 5 l779 (.split 0 6 l780 (.split 0 7 l781 (.split 0 8 l1069 (.split 0 9 d5262 (.split 0 10 (.leaf [1,9,3,4,13,7,15] [6,5,14,8,0,10] 1 2) (.split 0 11 l784 (.split 0 12 l1071 (.split 0 13 l785 (.split 0 14 (.leaf [1,9,3,4,13,7,15] [6,5,14,8,0] 1 2) (.split 0 15 l786 (.dead 0))))))))))))))
noncomputable def d5305 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,14,8,4,13] [6,5,7,15,0,2,3] 3 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1284 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d5316 : Cert := (.split 14 0 l1226 (.split 14 1 l1227 (.split 14 2 d5305 (.split 14 3 l65 (.split 14 4 (.leaf [1,9,10,14,4,13] [6,5,7,8,2,3] 3 0) (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 (.leaf [1,9,10,14,11,4,13] [6,5,7,8,2,3] 3 0) (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l1228 (.dead 14))))))))))))))
noncomputable def d5330 : Cert := (.split 7 0 l911 (.split 7 1 l1353 (.split 7 2 l1210 (.split 7 3 l1211 (.split 7 4 l1212 (.split 7 5 l1213 (.split 7 6 l1214 (.split 7 9 l1128 (.split 7 10 l1285 (.split 7 11 l1215 (.split 7 12 l1216 (.split 7 13 l1217 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d5331 : Cert := (.split 13 0 l875 (.split 13 1 l1342 (.split 13 2 l1219 (.split 13 3 l1220 (.split 13 4 l1221 (.split 13 6 l1222 (.split 13 8 l1223 (.split 13 9 l1343 (.split 13 10 l223 (.split 13 11 l1224 (.split 13 12 l1225 (.split 13 14 d5316 (.split 13 15 d5330 (.dead 13))))))))))))))
noncomputable def d5364 : Cert := (.split 8 1 l1218 (.split 8 3 l28 (.split 8 4 (.leaf [1,9,10,14,8,4,13] [6,5,7,15,0,2,3,12] 3 0) (.split 8 5 l29 (.split 8 6 l30 (.split 8 7 l219 (.split 8 9 l31 (.split 8 10 l32 (.split 8 11 l1284 (.split 8 12 l33 (.split 8 13 l917 (.split 8 14 l34 (.split 8 15 l222 (.dead 8))))))))))))))
noncomputable def d5375 : Cert := (.split 14 0 l1226 (.split 14 1 l1227 (.split 14 2 d5364 (.split 14 3 l65 (.split 14 4 (.leaf [1,9,10,14,4,13] [6,5,7,8,2,3,12] 3 0) (.split 14 5 l66 (.split 14 6 l67 (.split 14 9 l68 (.split 14 10 l69 (.split 14 11 (.leaf [1,9,10,14,11,4,13] [6,5,7,8,2,3,12] 3 0) (.split 14 12 l70 (.split 14 13 l972 (.split 14 15 l1228 (.dead 14))))))))))))))
noncomputable def d5389 : Cert := (.split 7 0 l911 (.split 7 1 l1353 (.split 7 2 l1210 (.split 7 3 l1211 (.split 7 4 l1212 (.split 7 5 l1213 (.split 7 6 l1214 (.split 7 9 l1128 (.split 7 10 l1285 (.split 7 11 l1215 (.split 7 12 l1216 (.split 7 13 l1217 (.split 7 14 l879 (.dead 7))))))))))))))
noncomputable def d5390 : Cert := (.split 13 0 l875 (.split 13 1 l1342 (.split 13 2 l1219 (.split 13 3 l1220 (.split 13 4 l1221 (.split 13 6 l1222 (.split 13 8 l1223 (.split 13 9 l1343 (.split 13 10 l223 (.split 13 11 l1224 (.split 13 12 l1225 (.split 13 14 d5375 (.split 13 15 d5389 (.dead 13))))))))))))))
noncomputable def d5392 : Cert := (.split 3 0 l12 (.split 3 1 l13 (.split 3 2 l867 (.split 3 5 l837 (.split 3 6 d5331 (.split 3 7 l14 (.split 3 8 l868 (.split 3 9 l15 (.split 3 10 l16 (.split 3 11 l869 (.split 3 13 l17 (.split 3 14 d5390 (.split 3 15 l18 (.dead 3))))))))))))))
noncomputable def d5404 : Cert := (.split 6 0 (.leaf [1,9,10,14,7,15] [6,0,2,3,12] 3 0) (.split 6 1 d5392 (.split 6 2 l1207 (.split 6 3 l24 (.split 6 7 (.leaf [1,2,3,4,5] [6,7,15,14] 0 1) (.split 6 8 l1208 (.split 6 9 l25 (.split 6 10 l26 (.split 6 11 l1209 (.split 6 12 l27 (.split 6 13 (.leaf [1,2,3,4,5] [6,13,7,15,14] 0 2) (.split 6 14 (.leaf [1,2,3,4,5] [6,14,7,15] 0 1) (.split 6 15 (.leaf [1,2,3,4,5] [6,15,14,7] 0 1) (.dead 6))))))))))))))
noncomputable def d5405 : Cert := (.split 15 1 d5132 (.split 15 2 (.leaf [1,9,10,14,8,0] [6,4,5,7,15,2,3] 0 1) (.split 15 3 (.leaf [1,9,10,14,8,0] [6,4,5,7,15,3] 0 1) (.split 15 4 (.leaf [1,9,10,14,8,0] [6,4,5,7,15] 0 1) (.split 15 5 (.leaf [1,9,10,14,8,0] [6,5,7,15] 0 1) (.split 15 6 (.leaf [1,9,10,14,8,0] [6,5,7,15] 0 0) (.split 15 7 (.leaf [1,9,10,14,8,0] [6,5,7,15] 0 2) (.split 15 9 d5269 (.split 15 10 (.leaf [1,9,3,12,14,8,0] [6,4,5,7,15,10,2,11] 0 1) (.split 15 11 (.leaf [1,9,10,14,8,0] [6,4,5,7,15,11] 0 1) (.split 15 12 (.leaf [1,9,10,14,8,0] [6,5,7,15,12] 0 0) (.split 15 13 (.leaf [1,9,10,14,8,0] [6,4,13,7,15] 0 2) (.split 15 14 d5404 (.dead 15))))))))))))))
noncomputable def d5407 : Cert := (.split 12 0 l57 (.split 12 1 l58 (.split 12 2 d5071 (.split 12 3 l59 (.split 12 5 (.leaf [1,9,3,12,5] [6,4,13,7,8,2,11] 0 1) (.split 12 7 l60 (.split 12 8 d5088 (.split 12 9 l61 (.split 12 10 l62 (.split 12 11 d5117 (.split 12 13 l63 (.split 12 14 d5405 (.split 12 15 l64 (.dead 12))))))))))))))
noncomputable def d5431 : Cert := (.split 7 0 (.leaf [1,9,10,14,7,0] [6,4,5,15,8,2,3] 0 1) (.split 7 1 (.leaf [1,9,10,14,7] [6,4,5,15,0,2,3] 0 1) (.split 7 2 l1210 (.split 7 3 l1211 (.split 7 4 l1212 (.split 7 5 l1213 (.split 7 6 l1214 (.split 7 9 (.leaf [1,9,10,14,7] [6,4,5,15,0,2,3] 1 1) (.split 7 10 (.leaf [1,9,10,14,7] [6,4,5,15,0,2,3] 2 1) (.split 7 11 l1215 (.split 7 12 l1216 (.split 7 13 l1217 (.split 7 14 (.leaf [1,9,10,14,7] [6,4,5,15,0,2,3] 3 1) (.dead 7))))))))))))))
noncomputable def d5432 : Cert := (.split 5 0 d5055 (.split 5 1 d5407 (.split 5 2 (.leaf [1,9,10,14,8,0] [6,4,5,2,3] 0 1) (.split 5 3 l19 (.split 5 4 (.leaf [1,9,10,14,8,0] [6,4,5] 0 1) (.split 5 6 l20 (.split 5 8 (.leaf [1,9,10,14,7,15,0] [6,4,5,8,2,3] 0 1) (.split 5 9 l21 (.split 5 10 l22 (.split 5 11 (.leaf [1,9,10,14,8,0] [6,4,5,11] 0 1) (.split 5 12 l23 (.split 5 13 (.leaf [1,9,10,14,8,0] [6,5,13] 0 1) (.split 5 15 d5431 (.dead 5))))))))))))))
noncomputable def d5434 : Cert := (.split 10 0 (.leaf [1,9,10,0] [6,4,5,7,8,2,3] 0 1) (.split 10 1 (.leaf [1,9,10] [6,4,5,7,8,2,3] 0 1) (.split 10 4 (.leaf [1,9,10,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0) (.split 10 5 d133 (.split 10 6 d4515 (.split 10 7 (.leaf [1,9,10,7,15,0] [6,4,5,14,8,2,3] 0 1) (.split 10 8 d5024 (.split 10 9 (.leaf [1,9,10] [6,4,5,7,8,2,3] 1 1) (.split 10 11 (.leaf [1,9,10,11,4,13,7,15,0] [6,5,14,8,2,3,12] 0 0) (.split 10 12 d5040 (.split 10 13 (.leaf [1,9,10,13,7,15,0] [6,4,5,14,8,2,3] 0 1) (.split 10 14 d5432 (.split 10 15 (.leaf [1,9,10,15,0] [6,4,5,7,8,2,3] 0 1) (.dead 10))))))))))))))
noncomputable def cert : Cert := d5434

set_option maxRecDepth 100000 in
theorem ok : chkTop 16 NN 1 6 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29893_aux

theorem PEqualNP.Outside.L_lib_29893 : let N : List (List ℕ) := [[1, 2], [2, 9], [3, 11], [4, 12], [5, 13], [7, 14], [4, 5], [8, 15], [0, 2], [3, 10], [2, 3], [3, 4], [4, 6], [5, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29893_aux.sound 16 PEqualNP.Outside.L_lib_29893_aux.NN 1 6 PEqualNP.Outside.L_lib_29893_aux.arcs PEqualNP.Outside.L_lib_29893_aux.cert (by decide) PEqualNP.Outside.L_lib_29893_aux.ok
