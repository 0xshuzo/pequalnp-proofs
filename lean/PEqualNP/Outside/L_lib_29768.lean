import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29768_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 6], [0, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,35,67,74,100,101,133,140,166,173,192,206,225,232,258,265,289,290,323,331,355,356,389,390,416,422,448,449]

noncomputable def l0 : Cert := (.leaf [9,1,4,12,6,14] [10,3,5,13,0,7,8,2] 1 1)
noncomputable def l1 : Cert := (.leaf [9,1,6,14] [10,3,5,13,0,7,8,2] 1 1)
noncomputable def l2 : Cert := (.leaf [9,1] [10,3,5,6,0,7,8,2] 0 1)
noncomputable def l3 : Cert := (.leaf [9,2,3,5,13,0,7,8] [10,11,4,12,6,14,1] 1 0)
noncomputable def l4 : Cert := (.leaf [9,1,11,4,12,6,14] [10,3,5,13,0,7,8,2] 1 1)
noncomputable def l5 : Cert := (.leaf [9,1,12,6,14] [10,3,5,13,0,7,8,2] 1 1)
noncomputable def l6 : Cert := (.leaf [9,1,14] [10,3,5,6,0,7,8,2] 1 1)
noncomputable def l7 : Cert := (.leaf [9,2,0,7,8] [10,3,5,6,14,1] 1 1)
noncomputable def l8 : Cert := (.leaf [9,2,5,13,0,7,8] [10,3,4,12,6,14,1] 1 1)
noncomputable def l9 : Cert := (.leaf [9,2,7,8] [10,3,5,6,0,1] 1 1)
noncomputable def l10 : Cert := (.leaf [9,2,8] [10,3,5,6,0,1] 1 1)
noncomputable def l11 : Cert := (.leaf [9,2] [10,3,5,6,0,1] 0 1)
noncomputable def l12 : Cert := (.leaf [9,2,13,0,7,8] [10,3,5,6,14,1] 1 1)
noncomputable def l13 : Cert := (.leaf [9,1,3] [10,11,4,5,6,0,7,8,2] 1 0)
noncomputable def l14 : Cert := (.leaf [9,1,3,6,14] [10,11,4,5,13,0,7,8,2] 1 0)
noncomputable def l15 : Cert := (.leaf [9,1,3] [10,11,4,5,6,0,7,8,2] 0 0)
noncomputable def l16 : Cert := (.leaf [9,1,3,12,6,14] [10,11,4,5,13,0,7,8,2] 1 0)
noncomputable def l17 : Cert := (.leaf [9,1,3,14] [10,11,4,5,6,0,7,8,2] 1 0)
noncomputable def l18 : Cert := (.leaf [9,1,3,5,6,14] [10,11,4,0,7,8,2] 1 0)
noncomputable def l19 : Cert := (.leaf [9,1,3,5,6,0] [10,11,4,2] 1 0)
noncomputable def l20 : Cert := (.leaf [9,1,3,5,6,0] [10,11,4,7,8,2] 1 0)
noncomputable def l21 : Cert := (.leaf [9,1,3,5,6,0] [10,11,4,8,2] 1 0)
noncomputable def l22 : Cert := (.leaf [9,1,3,5,6,0] [10,11,4] 1 0)
noncomputable def l23 : Cert := (.leaf [9,1,3,5,6,0] [10,11,4] 1 1)
noncomputable def l24 : Cert := (.leaf [9,1,3,5,6,14] [10,11,4,13,0,7,8,2] 1 0)
noncomputable def l25 : Cert := (.leaf [9,1,3,5] [10,11,4,12,6,0,7,8,2] 1 0)
noncomputable def l26 : Cert := (.leaf [9,1,3,5] [10,11,4,12,6,0,7,8,2] 2 0)
noncomputable def l27 : Cert := (.leaf [9,1,3,5] [10,11,4,12,6,0,7,8,2] 0 0)
noncomputable def l28 : Cert := (.leaf [9,1,3,5,14] [10,11,4,12,6,0,7,8,2] 1 0)
noncomputable def l29 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,2] 1 0)
noncomputable def l30 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6] 1 2)
noncomputable def l31 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,7,8,2] 1 0)
noncomputable def l32 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,8,2] 1 0)
noncomputable def l33 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6] 1 0)
noncomputable def l34 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6] 1 1)
noncomputable def l35 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6] 1 3)
noncomputable def l36 : Cert := (.leaf [9,0,7,8] [10,3,5,6,14,1] 0 1)
noncomputable def l37 : Cert := (.leaf [9,3,5,13,0,7,8] [10,11,4,12,6,14,1,2] 0 0)
noncomputable def l38 : Cert := (.leaf [9,5,13,0,7,8] [10,3,4,12,6,14,1] 0 1)
noncomputable def l39 : Cert := (.leaf [9,7,8] [10,3,5,6,0,1] 0 1)
noncomputable def l40 : Cert := (.leaf [9,8] [10,3,5,6,0,1] 0 1)
noncomputable def l41 : Cert := (.leaf [9,13,0,7,8] [10,3,5,6,14,1] 0 1)
noncomputable def l42 : Cert := (.leaf [9,1,3,5,6,14] [10,0,7,8,2] 1 0)
noncomputable def l43 : Cert := (.leaf [9,1,3,5,6,0] [10,2] 1 0)
noncomputable def l44 : Cert := (.leaf [9,1,3,4,12,6,14] [10,5,13,0,7,8,2] 1 0)
noncomputable def l45 : Cert := (.leaf [9,1,3,5,6,0] [10,7,8,2] 1 0)
noncomputable def l46 : Cert := (.leaf [9,1,3,5,6,0] [10,8,2] 1 0)
noncomputable def l47 : Cert := (.leaf [9,1,3,5,6,14] [10,13,0,7,8,2] 1 0)
noncomputable def l48 : Cert := (.leaf [9,1,3,5,6,14] [10,11,0,7,8,2] 1 0)
noncomputable def l49 : Cert := (.leaf [9,1,3,5,6,0] [10,11,2] 1 0)
noncomputable def l50 : Cert := (.leaf [9,1,3,4,12,6,14] [10,11,5,13,0,7,8,2] 1 0)
noncomputable def l51 : Cert := (.leaf [9,1,3,5,6,0] [10,11,7,8,2] 1 0)
noncomputable def l52 : Cert := (.leaf [9,1,3,5,6,0] [10,11,8,2] 1 0)
noncomputable def l53 : Cert := (.leaf [9,1,3,5,6,0] [10,11] 1 0)
noncomputable def l54 : Cert := (.leaf [9,1,3,5,6,14] [10,11,13,0,7,8,2] 1 0)
noncomputable def l63 : Cert := (.leaf [9,1,3,5,13] [10,11,4,12,6,0,7,8,2] 1 0)
noncomputable def l64 : Cert := (.leaf [9,1,3,5,13] [10,11,4,12,6,0,7,8,2] 2 0)
noncomputable def l65 : Cert := (.leaf [9,1,3,5,13] [10,11,4,12,6,0,7,8,2] 3 0)
noncomputable def l66 : Cert := (.leaf [9,1,3,5,13] [10,11,4,12,6,0,7,8,2] 0 0)
noncomputable def l67 : Cert := (.leaf [9,1,3,5,13,14] [10,11,4,12,6,0,7,8,2] 1 0)
noncomputable def l68 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14,2] 1 0)
noncomputable def l69 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14] 1 2)
noncomputable def l70 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14] 1 4)
noncomputable def l71 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14,7,8,2] 1 0)
noncomputable def l72 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14,8,2] 1 0)
noncomputable def l73 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14] 1 0)
noncomputable def l74 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14] 1 1)
noncomputable def l75 : Cert := (.leaf [9,1,3,5,13,0] [10,11,4,12,6,14] 1 3)
noncomputable def l76 : Cert := (.leaf [9,2,6,0,7,8] [10,3,4,12,1] 1 1)
noncomputable def l77 : Cert := (.leaf [9,2,14,0,7,8] [10,3,4,12,1] 1 1)
noncomputable def l86 : Cert := (.leaf [9,1,2] [10,3,5,6,0] 1 1)
noncomputable def l87 : Cert := (.leaf [9,1,2] [10,3,4,5,6,0] 1 2)
noncomputable def l88 : Cert := (.leaf [9,1,2] [10,3,5,6,0] 1 2)
noncomputable def l89 : Cert := (.leaf [9,1,2] [10,3,5,6,0] 1 3)
noncomputable def l90 : Cert := (.leaf [9,1,2] [10,3,5,6,0] 1 0)
noncomputable def l91 : Cert := (.leaf [9,1,2] [10,3,5,6,0,11] 1 1)
noncomputable def l92 : Cert := (.leaf [9,1,2] [10,3,4,12,6,0] 1 3)
noncomputable def l93 : Cert := (.leaf [9,1,2] [10,3,5,13,0] 1 3)
noncomputable def l94 : Cert := (.leaf [9,1,2] [10,3,5,6,0,14] 1 4)
noncomputable def l95 : Cert := (.leaf [9,1,2] [10,3] 1 0)
noncomputable def l96 : Cert := (.leaf [9,1,2] [10,3,11] 1 1)
noncomputable def l98 : Cert := (.leaf [9,1,2] [10,3,4,5] 1 2)
noncomputable def l99 : Cert := (.leaf [9,1,2] [10,3,5] 1 0)
noncomputable def l100 : Cert := (.leaf [9,1,2] [10,3,5,11] 1 1)
noncomputable def l101 : Cert := (.leaf [9,1,2] [10,3,5,12] 1 2)
noncomputable def l105 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7] 1 4)
noncomputable def l106 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7] 1 1)
noncomputable def l107 : Cert := (.leaf [9,1,2] [10,3,4,5,6,0,7] 1 2)
noncomputable def l108 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7] 1 2)
noncomputable def l109 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7] 1 3)
noncomputable def l110 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7] 1 0)
noncomputable def l111 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,11] 1 1)
noncomputable def l112 : Cert := (.leaf [9,1,2] [10,3,4,12,6,0,7] 1 3)
noncomputable def l113 : Cert := (.leaf [9,1,2] [10,3,5,13,0,7] 1 3)
noncomputable def l114 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,14] 1 4)
noncomputable def l115 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 4)
noncomputable def l116 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 1)
noncomputable def l117 : Cert := (.leaf [9,1,2] [10,3,4,5,6,0,7,8] 1 2)
noncomputable def l118 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 2)
noncomputable def l119 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 3)
noncomputable def l120 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 5)
noncomputable def l121 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8] 1 0)
noncomputable def l122 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8,11] 1 1)
noncomputable def l123 : Cert := (.leaf [9,1,2] [10,3,4,12,6,0,7,8] 1 3)
noncomputable def l124 : Cert := (.leaf [9,1,2] [10,3,5,13,0,7,8] 1 3)
noncomputable def l125 : Cert := (.leaf [9,1,2] [10,3,5,6,0,7,8,14] 1 4)
noncomputable def l126 : Cert := (.leaf [9,1,2] [10,3,4,5,13] 1 2)
noncomputable def l127 : Cert := (.leaf [9,1,2] [10,3,5,13] 1 0)
noncomputable def l128 : Cert := (.leaf [9,1,2] [10,3,5,13,11] 1 1)
noncomputable def l129 : Cert := (.leaf [9,1,2] [10,3,5,13,12] 1 2)
noncomputable def l130 : Cert := (.leaf [9,1,2] [10,3,5,6,14] 1 1)
noncomputable def l131 : Cert := (.leaf [9,1,2] [10,3,5,6,14] 1 2)
noncomputable def l132 : Cert := (.leaf [9,1,2] [10,3,5,6,14,13] 1 3)
noncomputable def l173 : Cert := (.leaf [9,1,2,4,12] [10,3,5,6,14] 1 1)
noncomputable def l174 : Cert := (.leaf [9,1,2,4,12] [10,3,5,6,14] 1 2)
noncomputable def l175 : Cert := (.leaf [9,2,4,12,6,14] [10,3,5,13,0,1] 0 1)
noncomputable def l176 : Cert := (.leaf [9,1,2,4,12] [10,3,5,6,14,13] 1 3)
noncomputable def l218 : Cert := (.leaf [9,1,2,11] [10,3,5,6,14] 1 2)
noncomputable def l220 : Cert := (.leaf [9,1,2,11] [10,3,5,6,14,13] 1 3)
noncomputable def l264 : Cert := (.leaf [9,1,2,12] [10,3,5,6,14] 1 1)
noncomputable def l265 : Cert := (.leaf [9,1,2,12] [10,3,5,6,14] 1 2)
noncomputable def l266 : Cert := (.leaf [9,2,12,6,14] [10,3,5,13,0,1] 0 1)
noncomputable def l267 : Cert := (.leaf [9,1,2,12] [10,3,5,6,14,13] 1 3)
noncomputable def l281 : Cert := (.leaf [9,1,5,13,0] [10,3,4,12,6,14] 1 1)
noncomputable def l284 : Cert := (.leaf [9,1,13,0] [10,3,5,6,14] 1 1)
noncomputable def l310 : Cert := (.leaf [9,1,5,6,14] [10,3,0,7,8,2] 1 1)
noncomputable def l311 : Cert := (.leaf [9,2,3] [10,11,4,5,6,0,1] 1 3)
noncomputable def l312 : Cert := (.leaf [9,1,5,6,0] [10,3,7,8,2] 1 1)
noncomputable def l313 : Cert := (.leaf [9,2,3,8] [10,11,4,5,6,0,1] 1 3)
noncomputable def l314 : Cert := (.leaf [9,1,5,6,14] [10,3,13,0,7,8,2] 1 1)
noncomputable def l318 : Cert := (.leaf [9,1,3,4,6,14] [10,11,12,5,13,0,7,8,2] 1 0)
noncomputable def l319 : Cert := (.leaf [9,1,3,4] [10,11,12,6,0,7,8,2] 0 0)
noncomputable def l341 : Cert := (.leaf [9,4,12] [10,3,5,6,0,1] 0 1)
noncomputable def l342 : Cert := (.leaf [9,11,4,12] [10,3,5,6,0,1] 0 1)
noncomputable def l343 : Cert := (.leaf [9,12] [10,3,5,6,0,1] 0 1)
noncomputable def l344 : Cert := (.leaf [9,1,3,4,12] [10,6,0,7,8,2] 0 0)
noncomputable def l345 : Cert := (.leaf [9,1,3,4,12] [10,14,0,7,8,2] 0 0)
noncomputable def l346 : Cert := (.leaf [9,1,3,4,12] [10,11,6,0,7,8,2] 0 0)
noncomputable def l347 : Cert := (.leaf [9,1,3,4,12] [10,11,14,0,7,8,2] 0 0)
noncomputable def l351 : Cert := (.leaf [9,1,8] [10,3,5,6,0,7,2] 1 1)
noncomputable def l352 : Cert := (.leaf [9,1,3,8] [10,11,4,5,6,0,7,2] 1 0)
noncomputable def l353 : Cert := (.leaf [9,1,3,5,8] [10,11,4,12,6,0,7,2] 1 0)
noncomputable def l354 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7,2] 1 0)
noncomputable def l355 : Cert := (.leaf [9,1,0] [10,3,5,13,2] 1 1)
noncomputable def l356 : Cert := (.leaf [9,1,7] [10,3,5,13,2] 1 1)
noncomputable def l357 : Cert := (.leaf [9,1,3,0] [10,11,4,5,13,2] 1 0)
noncomputable def l358 : Cert := (.leaf [9,1,3,7] [10,11,4,5,13,2] 1 0)
noncomputable def l361 : Cert := (.leaf [9,1,13,6] [10,3,5,0,7,2] 1 1)
noncomputable def l362 : Cert := (.leaf [9,1,13,0] [10,3,5,2] 1 1)
noncomputable def l363 : Cert := (.leaf [9,1,13,0] [10,3,5,7,2] 1 1)
noncomputable def l364 : Cert := (.leaf [9,2,3,4,12] [10,1,13,0] 0 1)
noncomputable def l365 : Cert := (.leaf [9,1,3,5,13,7] [10,11,4,12,6,0,2] 1 0)
noncomputable def l366 : Cert := (.leaf [9,1,3,5,13,7] [10,11,4,12,6,0,8,2] 1 0)
noncomputable def l368 : Cert := (.leaf [9,1,3,0] [10,11,4,5,13,7,2] 1 0)
noncomputable def l369 : Cert := (.leaf [9,2,3,5,13,0] [10,11,4,12,6,1,7] 0 5)
noncomputable def l371 : Cert := (.leaf [9,2,3,5,13,0,7] [10,11,4,12,6,1,8] 0 5)
noncomputable def l372 : Cert := (.leaf [9,1,7] [10,3,5,6,0,2] 1 1)
noncomputable def l373 : Cert := (.leaf [9,1,3,7] [10,11,4,5,6,0,2] 1 0)
noncomputable def l377 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,2] 1 0)
noncomputable def l379 : Cert := (.leaf [9,1,7] [10,3,5,6,0,8,2] 1 1)
noncomputable def l380 : Cert := (.leaf [9,1,3,7] [10,11,4,5,6,0,8,2] 1 0)
noncomputable def l381 : Cert := (.leaf [9,1,3,5,7] [10,11,4,12,6,0,8,2] 1 0)
noncomputable def l382 : Cert := (.leaf [9,1,3,8] [10,11,4,5,13,2] 1 0)
noncomputable def l383 : Cert := (.leaf [9,1,13,6] [10,3,5,0,8,2] 1 1)
noncomputable def l384 : Cert := (.leaf [9,1,13,0] [10,3,5,8,2] 1 1)
noncomputable def l385 : Cert := (.leaf [9,1,0] [10,3,5,13,8,2] 1 1)
noncomputable def l386 : Cert := (.leaf [9,1,3,0] [10,11,4,5,13,8,2] 1 0)
noncomputable def l395 : Cert := (.leaf [9,2,3,4,12] [10,1,0] 0 1)
noncomputable def l396 : Cert := (.leaf [9,1,0] [10,3,5,13,7,8,2] 1 1)
noncomputable def l400 : Cert := (.leaf [9,1,13,0] [10,3,5,7,8,2] 1 1)
noncomputable def l403 : Cert := (.leaf [9,1,13,6] [10,3,5,0,7,2] 0 1)
noncomputable def l404 : Cert := (.leaf [9,2,3,5,13,0] [10,11,4,12,6,14,1,7] 0 6)
noncomputable def l405 : Cert := (.leaf [9,2,3,5,13,0,7] [10,11,4,12,6,14,1,8] 0 6)
noncomputable def l407 : Cert := (.leaf [9,1,13,6] [10,3,5,0,8,2] 0 1)
noncomputable def l410 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0] 1 1)
noncomputable def l411 : Cert := (.leaf [9,1,2,6,14] [10,3,4,5,13,0] 1 2)
noncomputable def l412 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0] 1 2)
noncomputable def l413 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0] 1 0)
noncomputable def l414 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,11] 1 1)
noncomputable def l415 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,12] 1 2)
noncomputable def l416 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0] 1 3)
noncomputable def l417 : Cert := (.leaf [9,1,2,6,0] [10,3] 1 0)
noncomputable def l418 : Cert := (.leaf [9,1,2,6,0] [10,3,11] 1 1)
noncomputable def l422 : Cert := (.leaf [9,1,2,6,0] [10,3,4,5] 1 2)
noncomputable def l423 : Cert := (.leaf [9,1,2,6,0] [10,3,5] 1 0)
noncomputable def l424 : Cert := (.leaf [9,1,2,6,0] [10,3,5,11] 1 1)
noncomputable def l425 : Cert := (.leaf [9,1,2,6,0] [10,3,5,12] 1 2)
noncomputable def l426 : Cert := (.leaf [9,2,6] [10,3,5,13,0,1] 0 1)
noncomputable def l427 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7] 1 4)
noncomputable def l428 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7] 1 1)
noncomputable def l429 : Cert := (.leaf [9,1,2,6,14] [10,3,4,5,13,0,7] 1 2)
noncomputable def l430 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7] 1 2)
noncomputable def l431 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7] 1 0)
noncomputable def l432 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,11] 1 1)
noncomputable def l433 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,12] 1 2)
noncomputable def l434 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7] 1 3)
noncomputable def l435 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 4)
noncomputable def l436 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 1)
noncomputable def l437 : Cert := (.leaf [9,1,2,6,14] [10,3,4,5,13,0,7,8] 1 2)
noncomputable def l438 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 2)
noncomputable def l439 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 5)
noncomputable def l440 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 0)
noncomputable def l441 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8,11] 1 1)
noncomputable def l442 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8,12] 1 2)
noncomputable def l443 : Cert := (.leaf [9,1,2,6,14] [10,3,5,13,0,7,8] 1 3)
noncomputable def l444 : Cert := (.leaf [9,1,2,6,0] [10,3,4,5,13] 1 2)
noncomputable def l445 : Cert := (.leaf [9,1,2,6,0] [10,3,5,13] 1 0)
noncomputable def l446 : Cert := (.leaf [9,1,2,6,0] [10,3,5,13,11] 1 1)
noncomputable def l447 : Cert := (.leaf [9,1,2,6,0] [10,3,5,13,12] 1 2)
noncomputable def l449 : Cert := (.leaf [9,1,3,4,6,14] [10,12,5,13,0,7,8,2] 1 0)
noncomputable def l450 : Cert := (.leaf [9,2,3,4,12] [10,11,1,0] 0 2)
noncomputable def l451 : Cert := (.leaf [9,2,3,4,12] [10,11,1,5,6,0] 0 2)
noncomputable def l452 : Cert := (.leaf [9,2,3,4,12] [10,11,1,7] 0 2)
noncomputable def l453 : Cert := (.leaf [9,2,3,4,12] [10,11,1,13,0] 0 2)
noncomputable def l455 : Cert := (.leaf [9,14,0,7,8] [10,11,1,2] 0 0)
noncomputable def l467 : Cert := (.leaf [9,2,3,4,12] [10,11,1,8] 0 2)
noncomputable def l468 : Cert := (.leaf [9,2,3,4,12] [10,11,1,8,6,0] 0 2)
noncomputable def l469 : Cert := (.leaf [9,2,3,4,12] [10,11,1,8,14] 0 2)
noncomputable def l470 : Cert := (.leaf [9,1,8] [10,3,5,13,2] 0 1)
noncomputable def l473 : Cert := (.leaf [9,6,0,7,8] [10,1,2] 0 0)
noncomputable def l474 : Cert := (.leaf [9,6,0,7,8] [10,3,5,13,2] 0 1)
noncomputable def l475 : Cert := (.leaf [9,6,0] [10,3,5,13,7,1] 1 1)
noncomputable def l476 : Cert := (.leaf [9,6,0] [10,3,5,13,7,1] 0 1)
noncomputable def l477 : Cert := (.leaf [9,6,0,14] [10,3,5,13,7,1] 2 1)
noncomputable def l482 : Cert := (.leaf [9,1,7] [10,3,5,13,8,2] 1 1)
noncomputable def l484 : Cert := (.leaf [9,6,0,7] [10,3,5,13,8,1] 1 1)
noncomputable def l485 : Cert := (.leaf [9,6,0,7] [10,3,5,13,8,1] 0 1)
noncomputable def l486 : Cert := (.leaf [9,6,0,7,14] [10,3,5,13,8,1] 2 1)
noncomputable def l488 : Cert := (.leaf [9,1,3,7] [10,11,4,5,13,8,2] 1 0)
noncomputable def l489 : Cert := (.leaf [9,2,3,4,12] [10,1,5,6,0] 0 1)
noncomputable def l490 : Cert := (.leaf [9,2,3,4,12] [10,1,7] 0 1)
noncomputable def l491 : Cert := (.leaf [9,2,3,4,12] [10,1,8] 0 1)
noncomputable def l497 : Cert := (.leaf [9,1,13,6,14] [10,3,5,0,7,8,2] 1 1)
noncomputable def l500 : Cert := (.leaf [9,2,6,0] [10,3,5,13,7,1] 2 1)
noncomputable def l501 : Cert := (.leaf [9,2,6,0] [10,3,5,13,7,1] 0 1)
noncomputable def l502 : Cert := (.leaf [9,2,6,0,14] [10,3,5,13,7,1] 3 1)
noncomputable def l506 : Cert := (.leaf [9,2,6,0,7] [10,3,5,13,8,1] 2 1)
noncomputable def l507 : Cert := (.leaf [9,2,6,0,7] [10,3,5,13,8,1] 0 1)
noncomputable def l518 : Cert := (.leaf [9,14,0,7,8] [10,3,5,6] 0 2)
noncomputable def l520 : Cert := (.leaf [9,14,0,7,8] [10,1,2] 0 0)
noncomputable def l521 : Cert := (.leaf [9,14,0,7,8] [10,3,5,13,2] 0 1)
noncomputable def l522 : Cert := (.leaf [9,2,3] [10,11,4,6,0,7,8] 1 3)
noncomputable def l523 : Cert := (.leaf [9,2,3,5] [10,11,4,6,0,7,8] 1 3)
noncomputable def l528 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,6,0,7,2] 0 3)
noncomputable def l529 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,6,0,7] 0 3)
noncomputable def l530 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,6,0,7,14] 0 4)
noncomputable def l531 : Cert := (.leaf [9,2,3,5,13,0,7] [10,11,4,6,14,1,8] 0 3)
noncomputable def l532 : Cert := (.leaf [9,6,0,7] [10,3,5,13,8,2] 0 1)
noncomputable def l533 : Cert := (.leaf [9,14,0,7] [10,3,5,13,8,2] 0 1)
noncomputable def l534 : Cert := (.leaf [9,2,6,0] [10,3,5,7,1] 0 1)
noncomputable def l543 : Cert := (.leaf [9,2,6,0,7] [10,3,5,13,8,14,1] 0 1)
noncomputable def l547 : Cert := (.leaf [9,1,3,4] [10,12,6,0,7,8,2] 0 2)
noncomputable def l553 : Cert := (.leaf [9,1,8] [10,3,5,6,0,7,2] 0 1)
noncomputable def l566 : Cert := (.leaf [9,2,3,5,13] [10,11,4,12,6,0,7,14] 1 5)
noncomputable def l571 : Cert := (.leaf [9,2,3] [10,11,4,5,6,0,7,8] 1 4)
noncomputable def l572 : Cert := (.leaf [9,2,3,5] [10,11,4,12,6,0,7,8] 1 4)
noncomputable def l577 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7,2] 0 4)
noncomputable def l578 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7] 0 4)
noncomputable def l579 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7,14] 0 5)
noncomputable def l580 : Cert := (.leaf [9,2,3,5,13,0,7] [10,11,4,12,6,14,1,8] 0 4)
noncomputable def l583 : Cert := (.leaf [9,2,3,5,13] [10,11,4,12,6,0,7,8,14] 1 5)
noncomputable def l584 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0] 1 1)
noncomputable def l585 : Cert := (.leaf [9,1,2,14] [10,3,4,5,6,0] 1 2)
noncomputable def l586 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0] 1 2)
noncomputable def l587 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0] 1 3)
noncomputable def l588 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0] 1 0)
noncomputable def l589 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,11] 1 1)
noncomputable def l590 : Cert := (.leaf [9,1,2,14] [10,3,4,12,6,0] 1 3)
noncomputable def l591 : Cert := (.leaf [9,1,2,14] [10,3,5,13,0] 1 3)
noncomputable def l604 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7] 1 4)
noncomputable def l605 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7] 1 1)
noncomputable def l606 : Cert := (.leaf [9,1,2,14] [10,3,4,5,6,0,7] 1 2)
noncomputable def l607 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7] 1 2)
noncomputable def l608 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7] 1 3)
noncomputable def l609 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7] 1 0)
noncomputable def l610 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,11] 1 1)
noncomputable def l611 : Cert := (.leaf [9,1,2,14] [10,3,4,12,6,0,7] 1 3)
noncomputable def l612 : Cert := (.leaf [9,1,2,14] [10,3,5,13,0,7] 1 3)
noncomputable def l613 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 4)
noncomputable def l614 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 1)
noncomputable def l615 : Cert := (.leaf [9,1,2,14] [10,3,4,5,6,0,7,8] 1 2)
noncomputable def l616 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 2)
noncomputable def l617 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 3)
noncomputable def l618 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 5)
noncomputable def l619 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8] 1 0)
noncomputable def l620 : Cert := (.leaf [9,1,2,14] [10,3,5,6,0,7,8,11] 1 1)
noncomputable def l621 : Cert := (.leaf [9,1,2,14] [10,3,4,12,6,0,7,8] 1 3)
noncomputable def l622 : Cert := (.leaf [9,1,2,14] [10,3,5,13,0,7,8] 1 3)
noncomputable def l623 : Cert := (.leaf [9,1,2,14] [10,3,4,5,13] 1 2)
noncomputable def l624 : Cert := (.leaf [9,1,2,14] [10,3,5,13] 1 0)
noncomputable def l625 : Cert := (.leaf [9,1,2,14] [10,3,5,13,11] 1 1)
noncomputable def l626 : Cert := (.leaf [9,1,2,14] [10,3,5,13,12] 1 2)
noncomputable def l627 : Cert := (.leaf [9,2,14] [10,3,5,6,0,1] 0 1)
noncomputable def l628 : Cert := (.leaf [9,6] [10,3,5,13,0,1] 0 1)
noncomputable def l629 : Cert := (.leaf [9,2,14,5,13] [10,3,4,6,0,1] 1 1)
noncomputable def l630 : Cert := (.leaf [9,2,14,13] [10,3,4,6,0,1] 1 1)
noncomputable def l631 : Cert := (.leaf [9,2,14,0] [10,3,5,13,7,1] 0 1)
noncomputable def l632 : Cert := (.leaf [9,2,14,0] [10,3,5,13,7,1] 2 1)
noncomputable def l637 : Cert := (.leaf [9,2,14,0,7] [10,3,5,13,8,1] 0 1)
noncomputable def l658 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,6,0,7,2] 0 0)
noncomputable def l663 : Cert := (.leaf [9,1,3,4] [10,12,6,0,7,8,2] 0 0)
noncomputable def l664 : Cert := (.leaf [9,2,14,5,13] [10,3,4,12,6,0,1] 1 1)
noncomputable def l665 : Cert := (.leaf [9,2,14,13] [10,3,5,6,0,1] 1 1)
noncomputable def l687 : Cert := (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7,2] 0 0)
noncomputable def d30 : Cert := (.split 1 0 (.leaf [9,2,3,5,6,14] [10,11,1,0] 0 2) (.split 1 4 l0 (.split 1 5 (.leaf [9,2,3,4,12,6,14] [10,11,1,5,13,0] 0 2) (.split 1 6 l1 (.split 1 7 (.leaf [9,2,3,5,6,14] [10,11,1,7] 0 2) (.split 1 8 (.leaf [9,2,3,5,6,14] [10,11,1,8] 0 2) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 (.leaf [9,2,3,5,6,14] [10,11,1,13,0] 0 2) (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d35 : Cert := (.split 14 2 l68 (.split 14 3 l130 (.split 14 4 l69 (.split 14 5 l131 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 d30 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l132 (.dead 14)))))))))))))
noncomputable def d46 : Cert := (.split 8 0 l115 (.split 8 1 d35 (.split 8 3 l116 (.split 8 4 l117 (.split 8 5 l118 (.split 8 6 l119 (.split 8 7 l120 (.split 8 10 l121 (.split 8 11 l122 (.split 8 12 l123 (.split 8 13 l124 (.split 8 14 l125 (.dead 8)))))))))))))
noncomputable def d59 : Cert := (.split 14 2 l68 (.split 14 3 l173 (.split 14 4 l69 (.split 14 5 l174 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l175 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l176 (.dead 14)))))))))))))
noncomputable def d77 : Cert := (.split 14 2 l68 (.split 14 3 (.leaf [9,1,2,11] [10,3,5,6,14] 1 1) (.split 14 4 l69 (.split 14 5 l218 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 (.leaf [9,2,11,4,12,6,14] [10,3,5,13,0,1] 0 1) (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l220 (.dead 14)))))))))))))
noncomputable def d90 : Cert := (.split 14 2 l68 (.split 14 3 l264 (.split 14 4 l69 (.split 14 5 l265 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l266 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l267 (.dead 14)))))))))))))
noncomputable def d93 : Cert := (.split 2 0 l7 (.split 2 1 d46 (.split 2 4 d59 (.split 2 5 l8 (.split 2 6 l76 (.split 2 7 l9 (.split 2 8 l10 (.split 2 9 l11 (.split 2 11 d77 (.split 2 12 d90 (.split 2 13 l12 (.split 2 14 l77 (.dead 2)))))))))))))
noncomputable def d115 : Cert := (.split 1 0 (.leaf [9,1,0] [10,3,5,6,14] 1 1) (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 (.leaf [9,1,7] [10,3,5,6,14] 1 1) (.split 1 8 (.leaf [9,1,8] [10,3,5,6,14] 0 1) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d129 : Cert := (.split 2 0 l7 (.split 2 1 l131 (.split 2 4 l174 (.split 2 5 l8 (.split 2 6 l76 (.split 2 7 l9 (.split 2 8 l10 (.split 2 9 l11 (.split 2 11 l218 (.split 2 12 l265 (.split 2 13 l12 (.split 2 14 l77 (.dead 2)))))))))))))
noncomputable def d149 : Cert := (.split 2 0 l7 (.split 2 1 l132 (.split 2 4 l176 (.split 2 5 l8 (.split 2 6 l76 (.split 2 7 l9 (.split 2 8 l10 (.split 2 9 l11 (.split 2 11 l220 (.split 2 12 l267 (.split 2 13 l12 (.split 2 14 l77 (.dead 2)))))))))))))
noncomputable def d150 : Cert := (.split 14 2 l68 (.split 14 3 d115 (.split 14 4 l69 (.split 14 5 d129 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 (.leaf [9,11,4,12,6,14] [10,3,5,13,0,1] 0 1) (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 d149 (.dead 14)))))))))))))
noncomputable def d154 : Cert := (.split 10 0 l42 (.split 10 1 (.leaf [9,11,3,5,6,0,7,8] [10,1,2] 0 0) (.split 10 2 l43 (.split 10 4 (.leaf [9,11,3,5,6,0,7,8] [10,4,12,1,2] 0 0) (.split 10 5 l44 (.split 10 6 (.leaf [9,1,3,4,12] [10,6,0,7,8,2] 1 0) (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d150 (.split 10 12 (.leaf [9,11,3,5,6,0,7,8] [10,12,1,2] 0 0) (.split 10 13 l47 (.split 10 14 (.leaf [9,1,3,4,12] [10,14,0,7,8,2] 1 0) (.dead 10)))))))))))))
noncomputable def d158 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 (.leaf [9,4,5,6,0,7,8] [10,11,1,2] 0 0) (.split 9 5 l38 (.split 9 6 (.leaf [9,6,0,7,8] [10,3,4,12,1] 0 1) (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d93 (.split 9 11 d154 (.split 9 12 (.leaf [9,12,6,0,7,8] [10,11,1,2] 0 0) (.split 9 13 l41 (.split 9 14 (.leaf [9,14,0,7,8] [10,3,4,12,1] 0 1) (.dead 9)))))))))))))
noncomputable def d187 : Cert := (.split 3 0 l310 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l312 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d197 : Cert := (.split 1 0 (.leaf [9,2,3,5,6,14] [10,11,4,12,1,0] 0 4) (.split 1 4 l0 (.split 1 5 d187 (.split 1 6 l1 (.split 1 7 (.leaf [9,2,3,5,6,14] [10,11,4,12,1,7] 0 4) (.split 1 8 (.leaf [9,2,3,5,6,14] [10,11,4,12,1,8] 0 4) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 (.leaf [9,2,3,5,6,14] [10,11,4,12,1,13,0] 0 4) (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d202 : Cert := (.split 14 2 l68 (.split 14 3 l130 (.split 14 4 l69 (.split 14 5 l131 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 d197 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l132 (.dead 14)))))))))))))
noncomputable def d213 : Cert := (.split 8 0 l115 (.split 8 1 d202 (.split 8 3 l116 (.split 8 4 l117 (.split 8 5 l118 (.split 8 6 l119 (.split 8 7 l120 (.split 8 10 l121 (.split 8 11 l122 (.split 8 12 l123 (.split 8 13 l124 (.split 8 14 l125 (.dead 8)))))))))))))
noncomputable def d226 : Cert := (.split 14 2 l68 (.split 14 3 l173 (.split 14 4 l69 (.split 14 5 l174 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l175 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l176 (.dead 14)))))))))))))
noncomputable def d245 : Cert := (.split 14 2 l68 (.split 14 3 l264 (.split 14 4 l69 (.split 14 5 l265 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l266 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l267 (.dead 14)))))))))))))
noncomputable def d248 : Cert := (.split 2 0 l7 (.split 2 1 d213 (.split 2 4 d226 (.split 2 5 l8 (.split 2 6 l76 (.split 2 7 l9 (.split 2 8 l10 (.split 2 9 l11 (.split 2 11 (.leaf [9,2,11] [10,3,4,12,1] 0 1) (.split 2 12 d245 (.split 2 13 l12 (.split 2 14 l77 (.dead 2)))))))))))))
noncomputable def d262 : Cert := (.split 4 0 l18 (.split 4 1 (.leaf [9,1,3,4] [10,11,12,6,0,7,8,2] 1 0) (.split 4 2 l19 (.split 4 3 (.leaf [9,1,3,4] [10,11,12,6,0,7,8,2] 2 0) (.split 4 6 l318 (.split 4 7 l20 (.split 4 8 l21 (.split 4 9 l319 (.split 4 10 l22 (.split 4 11 l23 (.split 4 13 l24 (.split 4 14 (.leaf [9,1,3,4,14] [10,11,12,6,0,7,8,2] 1 0) (.dead 4)))))))))))))
noncomputable def d265 : Cert := (.split 11 0 l48 (.split 11 1 d158 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 (.leaf [9,1,3,4,12] [10,11,6,0,7,8,2] 1 0) (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d248 (.split 11 10 l53 (.split 11 12 d262 (.split 11 13 l54 (.split 11 14 (.leaf [9,1,3,4,12] [10,11,14,0,7,8,2] 1 0) (.dead 11)))))))))))))
noncomputable def d279 : Cert := (.split 1 0 (.leaf [9,1,0] [10,3,4,12] 1 1) (.split 1 4 l0 (.split 1 5 (.leaf [9,1,5,6,0] [10,3,4,12] 1 1) (.split 1 6 l1 (.split 1 7 (.leaf [9,1,7] [10,3,4,12] 1 1) (.split 1 8 (.leaf [9,1,8] [10,3,4,12] 0 1) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 (.leaf [9,1,13,0] [10,3,4,12] 1 1) (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d315 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l352 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d335 : Cert := (.split 5 0 l361 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l363 (.split 5 8 l353 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d337 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d315 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l351 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d335 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d361 : Cert := (.split 3 0 l368 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l312 (.split 3 8 l352 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d381 : Cert := (.split 5 0 l361 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l363 (.split 5 8 l353 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d383 : Cert := (.split 1 0 (.leaf [9,1,0] [10,3,5,13,7,2] 1 1) (.split 1 4 l0 (.split 1 5 d361 (.split 1 6 l1 (.split 1 7 l369 (.split 1 8 l351 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d381 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d389 : Cert := (.split 0 2 l365 (.split 0 3 l86 (.split 0 4 l87 (.split 0 5 l88 (.split 0 6 l89 (.split 0 8 l366 (.split 0 9 d383 (.split 0 10 l90 (.split 0 11 l91 (.split 0 12 l92 (.split 0 13 l93 (.split 0 14 l94 (.dead 0)))))))))))))
noncomputable def d396 : Cert := (.split 13 1 l63 (.split 13 2 d337 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 d389 (.split 13 8 l354 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d416 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l373 (.split 3 8 (.leaf [9,1,3,8] [10,11,4,5,6,0,2] 1 0) (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d436 : Cert := (.split 5 0 (.leaf [9,1,13,6] [10,3,5,0,2] 1 1) (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 (.leaf [9,1,3,5,7] [10,11,4,12,6,0,2] 1 0) (.split 5 8 (.leaf [9,1,3,5,8] [10,11,4,12,6,0,2] 1 0) (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d438 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d416 (.split 1 6 l1 (.split 1 7 l372 (.split 1 8 l371 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d436 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d449 : Cert := (.split 13 1 l63 (.split 13 2 d438 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l365 (.split 13 8 l377 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d469 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l380 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d489 : Cert := (.split 5 0 l383 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l381 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d491 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d469 (.split 1 6 l1 (.split 1 7 l379 (.split 1 8 l371 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d489 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d510 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l380 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d530 : Cert := (.split 5 0 l383 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l381 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d532 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d510 (.split 1 6 l1 (.split 1 7 l379 (.split 1 8 l371 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d530 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d538 : Cert := (.split 13 1 l63 (.split 13 2 d491 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l366 (.split 13 8 d532 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d551 : Cert := (.split 13 1 l63 (.split 13 2 l355 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l396 (.split 13 8 l385 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d565 : Cert := (.split 3 0 l310 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l312 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d585 : Cert := (.split 5 0 (.leaf [9,1,13,6] [10,3,5,0,7,8,2] 1 1) (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d587 : Cert := (.split 1 0 d551 (.split 1 4 l0 (.split 1 5 d565 (.split 1 6 l1 (.split 1 7 l369 (.split 1 8 l371 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d585 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d593 : Cert := (.split 0 2 d449 (.split 0 3 l86 (.split 0 4 l87 (.split 0 5 l88 (.split 0 6 l89 (.split 0 8 d538 (.split 0 9 d587 (.split 0 10 l90 (.split 0 11 l91 (.split 0 12 l92 (.split 0 13 l93 (.split 0 14 l94 (.dead 0)))))))))))))
noncomputable def d599 : Cert := (.split 7 0 l105 (.split 7 2 d396 (.split 7 3 l106 (.split 7 4 l107 (.split 7 5 l108 (.split 7 6 l109 (.split 7 9 d593 (.split 7 10 l110 (.split 7 11 l111 (.split 7 12 l112 (.split 7 13 l113 (.split 7 14 l114 (.dead 7)))))))))))))
noncomputable def d622 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d642 : Cert := (.split 5 0 l403 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d644 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d622 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l351 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d642 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d668 : Cert := (.split 3 0 l368 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l312 (.split 3 8 l352 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d688 : Cert := (.split 5 0 l403 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d690 : Cert := (.split 1 0 l396 (.split 1 4 l0 (.split 1 5 d668 (.split 1 6 l1 (.split 1 7 l404 (.split 1 8 l351 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d688 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d696 : Cert := (.split 0 2 l365 (.split 0 3 l86 (.split 0 4 l87 (.split 0 5 l88 (.split 0 6 l89 (.split 0 8 l366 (.split 0 9 d690 (.split 0 10 l90 (.split 0 11 l91 (.split 0 12 l92 (.split 0 13 l93 (.split 0 14 l94 (.dead 0)))))))))))))
noncomputable def d703 : Cert := (.split 13 1 l63 (.split 13 2 d644 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 d696 (.split 13 8 l354 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d723 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l373 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d743 : Cert := (.split 5 0 (.leaf [9,1,13,6] [10,3,5,0,2] 0 1) (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d745 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d723 (.split 1 6 l1 (.split 1 7 l372 (.split 1 8 l405 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d743 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d756 : Cert := (.split 13 1 l63 (.split 13 2 d745 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l365 (.split 13 8 l377 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d776 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l380 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d796 : Cert := (.split 5 0 l407 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d798 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d776 (.split 1 6 l1 (.split 1 7 l379 (.split 1 8 l405 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d796 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d817 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l380 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d837 : Cert := (.split 5 0 l407 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d839 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d817 (.split 1 6 l1 (.split 1 7 l379 (.split 1 8 l405 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d837 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d845 : Cert := (.split 13 1 l63 (.split 13 2 d798 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l366 (.split 13 8 d839 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d858 : Cert := (.split 13 1 l63 (.split 13 2 l355 (.split 13 3 l64 (.split 13 4 l126 (.split 13 5 l65 (.split 13 7 l396 (.split 13 8 l385 (.split 13 9 l66 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d872 : Cert := (.split 3 0 l310 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l312 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l95 (.split 3 11 l96 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d892 : Cert := (.split 5 0 (.leaf [9,1,13,6] [10,3,5,0,7,8,2] 0 1) (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l98 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l99 (.split 5 11 l100 (.split 5 12 l101 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d894 : Cert := (.split 1 0 d858 (.split 1 4 l0 (.split 1 5 d872 (.split 1 6 l1 (.split 1 7 l404 (.split 1 8 l405 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d892 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d900 : Cert := (.split 0 2 d756 (.split 0 3 l86 (.split 0 4 l87 (.split 0 5 l88 (.split 0 6 l89 (.split 0 8 d845 (.split 0 9 d894 (.split 0 10 l90 (.split 0 11 l91 (.split 0 12 l92 (.split 0 13 l93 (.split 0 14 l94 (.dead 0)))))))))))))
noncomputable def d906 : Cert := (.split 7 0 l105 (.split 7 2 d703 (.split 7 3 l106 (.split 7 4 l107 (.split 7 5 l108 (.split 7 6 l109 (.split 7 9 d900 (.split 7 10 l110 (.split 7 11 l111 (.split 7 12 l112 (.split 7 13 l113 (.split 7 14 l114 (.dead 7)))))))))))))
noncomputable def d911 : Cert := (.split 6 1 d599 (.split 6 2 l29 (.split 6 3 (.leaf [9,1,2] [10,3,5,6] 1 1) (.split 6 4 l30 (.split 6 5 (.leaf [9,1,2] [10,3,5,6] 1 2) (.split 6 7 l31 (.split 6 8 l32 (.split 6 9 d906 (.split 6 10 l33 (.split 6 11 l34 (.split 6 12 l35 (.split 6 13 (.leaf [9,1,2] [10,3,5,6,13] 1 3) (.dead 6)))))))))))))
noncomputable def d916 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 (.leaf [9,6,14] [10,3,5,13,0,1] 0 1) (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d911 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 (.leaf [9,14] [10,3,5,6,0,1] 0 1) (.dead 9)))))))))))))
noncomputable def d921 : Cert := (.split 14 2 l68 (.split 14 3 l130 (.split 14 4 l69 (.split 14 5 l131 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 d916 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l132 (.dead 14)))))))))))))
noncomputable def d932 : Cert := (.split 8 0 l115 (.split 8 1 d921 (.split 8 3 l116 (.split 8 4 l117 (.split 8 5 l118 (.split 8 6 l119 (.split 8 7 l120 (.split 8 10 l121 (.split 8 11 l122 (.split 8 12 l123 (.split 8 13 l124 (.split 8 14 l125 (.dead 8)))))))))))))
noncomputable def d957 : Cert := (.split 8 0 l435 (.split 8 1 l467 (.split 8 3 l436 (.split 8 4 l437 (.split 8 5 l438 (.split 8 6 l468 (.split 8 7 l439 (.split 8 10 l440 (.split 8 11 l441 (.split 8 12 l442 (.split 8 13 l443 (.split 8 14 l469 (.dead 8)))))))))))))
noncomputable def d964 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 d957 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d995 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l475 (.split 0 8 l366 (.split 0 9 l476 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l477 (.dead 0)))))))))))))
noncomputable def d1008 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l484 (.split 7 9 l485 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l486 (.dead 7)))))))))))))
noncomputable def d1014 : Cert := (.split 13 1 l63 (.split 13 2 l474 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d995 (.split 13 8 d1008 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1036 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l475 (.split 0 8 l366 (.split 0 9 l476 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l477 (.dead 0)))))))))))))
noncomputable def d1049 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l484 (.split 7 9 l485 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l486 (.dead 7)))))))))))))
noncomputable def d1055 : Cert := (.split 13 1 l63 (.split 13 2 l474 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1036 (.split 13 8 d1049 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1059 : Cert := (.split 10 0 l42 (.split 10 1 l473 (.split 10 2 l43 (.split 10 4 d1014 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d1055 (.split 10 12 l449 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d1075 : Cert := (.split 1 0 l395 (.split 1 4 l0 (.split 1 5 l489 (.split 1 6 l1 (.split 1 7 l490 (.split 1 8 l491 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l364 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1092 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1112 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1114 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d1092 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1112 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1130 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1143 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l507 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 (.leaf [9,1,3,5,13,8] [10,4,6,0,7,14] 1 3) (.dead 7)))))))))))))
noncomputable def d1149 : Cert := (.split 13 1 l63 (.split 13 2 d1114 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1130 (.split 13 8 d1143 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1169 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1189 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1191 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d1169 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1189 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1207 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1220 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l507 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 (.leaf [9,1,3,5,13,8] [10,11,4,6,0,7,14] 1 4) (.dead 7)))))))))))))
noncomputable def d1226 : Cert := (.split 13 1 l63 (.split 13 2 d1191 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1207 (.split 13 8 d1220 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1230 : Cert := (.split 10 0 l42 (.split 10 1 d1075 (.split 10 2 l43 (.split 10 4 d1149 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d1226 (.split 10 12 l449 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d1246 : Cert := (.split 6 1 (.leaf [9,14,0,7,8] [10,3,4,6,1] 0 1) (.split 6 2 l29 (.split 6 3 (.leaf [9,14,0,7,8] [10,3,4,6] 0 1) (.split 6 4 l30 (.split 6 5 l518 (.split 6 7 l31 (.split 6 8 l32 (.split 6 9 l426 (.split 6 10 l33 (.split 6 11 l34 (.split 6 12 l35 (.split 6 13 (.leaf [9,14,0,7,8] [10,3,4,6,13] 0 3) (.dead 6)))))))))))))
noncomputable def d1247 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 d1059 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d1230 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d1246 (.dead 9)))))))))))))
noncomputable def d1268 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1301 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l522 (.split 3 6 l14 (.split 3 7 l488 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1321 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l523 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1323 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d1301 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 l531 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1321 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1338 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l522 (.split 3 6 l14 (.split 3 7 l488 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1358 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l523 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l534 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1360 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d1338 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 l531 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1358 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1366 : Cert := (.split 0 2 (.leaf [9,1,3,5,13,8] [10,11,4,6,0,2] 0 3) (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 (.leaf [9,1,3,5,13,8] [10,11,4,6,0] 0 3) (.split 0 8 d1323 (.split 0 9 d1360 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 (.leaf [9,1,3,5,13,8] [10,11,4,6,0,14] 0 4) (.dead 0)))))))))))))
noncomputable def d1371 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l532 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d1366 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 l533 (.dead 9)))))))))))))
noncomputable def d1377 : Cert := (.split 7 0 l427 (.split 7 2 l528 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l529 (.split 7 9 d1371 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l530 (.dead 7)))))))))))))
noncomputable def d1383 : Cert := (.split 13 1 l63 (.split 13 2 (.leaf [9,2,3,5,13] [10,11,4,6,0,7,8] 1 3) (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1268 (.split 13 8 d1377 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1406 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1419 : Cert := (.split 7 0 l427 (.split 7 2 l528 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l529 (.split 7 9 l543 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l530 (.dead 7)))))))))))))
noncomputable def d1425 : Cert := (.split 13 1 l63 (.split 13 2 (.leaf [9,2,3,5,13] [10,11,4,6,0,7,8,14] 1 4) (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1406 (.split 13 8 d1419 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1426 : Cert := (.split 8 0 l435 (.split 8 1 d1247 (.split 8 3 l436 (.split 8 4 l437 (.split 8 5 l438 (.split 8 6 d1383 (.split 8 7 l439 (.split 8 10 l440 (.split 8 11 l441 (.split 8 12 l442 (.split 8 13 l443 (.split 8 14 d1425 (.dead 8)))))))))))))
noncomputable def d1431 : Cert := (.split 11 0 l48 (.split 11 1 d964 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d1426 (.split 11 10 l53 (.split 11 12 l318 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d1452 : Cert := (.split 8 0 l435 (.split 8 1 l467 (.split 8 3 l436 (.split 8 4 l437 (.split 8 5 l438 (.split 8 6 l468 (.split 8 7 l439 (.split 8 10 l440 (.split 8 11 l441 (.split 8 12 l442 (.split 8 13 l443 (.split 8 14 l469 (.dead 8)))))))))))))
noncomputable def d1459 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 d1452 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1490 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1503 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l532 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l486 (.dead 7)))))))))))))
noncomputable def d1509 : Cert := (.split 13 1 l63 (.split 13 2 l474 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1490 (.split 13 8 d1503 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1531 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1544 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l532 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l486 (.dead 7)))))))))))))
noncomputable def d1550 : Cert := (.split 13 1 l63 (.split 13 2 l474 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1531 (.split 13 8 d1544 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1554 : Cert := (.split 10 0 l42 (.split 10 1 l473 (.split 10 2 l43 (.split 10 4 d1509 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d1550 (.split 10 12 l547 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d1570 : Cert := (.split 1 0 l395 (.split 1 4 l0 (.split 1 5 l489 (.split 1 6 l1 (.split 1 7 l490 (.split 1 8 l491 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l364 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1587 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1607 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1609 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d1587 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1607 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1625 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1638 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l507 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 (.leaf [9,1,3,5,13,8] [10,4,12,6,0,7,14] 1 4) (.dead 7)))))))))))))
noncomputable def d1644 : Cert := (.split 13 1 l63 (.split 13 2 d1609 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1625 (.split 13 8 d1638 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1664 : Cert := (.split 3 0 l357 (.split 3 1 l13 (.split 3 2 l311 (.split 3 6 l14 (.split 3 7 l358 (.split 3 8 l382 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1684 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l362 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1686 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 d1664 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1684 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1702 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1715 : Cert := (.split 7 0 l427 (.split 7 2 l354 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l506 (.split 7 9 l507 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,7,14] 1 5) (.dead 7)))))))))))))
noncomputable def d1721 : Cert := (.split 13 1 l63 (.split 13 2 d1686 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1702 (.split 13 8 d1715 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1725 : Cert := (.split 10 0 l42 (.split 10 1 d1570 (.split 10 2 l43 (.split 10 4 d1644 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d1721 (.split 10 12 l547 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d1741 : Cert := (.split 6 1 (.leaf [9,14,0,7,8] [10,3,5,6,1] 0 1) (.split 6 2 l29 (.split 6 3 (.leaf [9,14,0,7,8] [10,3,5,6] 0 1) (.split 6 4 l30 (.split 6 5 l518 (.split 6 7 l31 (.split 6 8 l32 (.split 6 9 l426 (.split 6 10 l33 (.split 6 11 l34 (.split 6 12 l35 (.split 6 13 (.leaf [9,14,0,7,8] [10,3,5,6,13] 0 3) (.dead 6)))))))))))))
noncomputable def d1742 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 d1554 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d1725 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d1741 (.dead 9)))))))))))))
noncomputable def d1763 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1796 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l571 (.split 3 6 l14 (.split 3 7 l488 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1816 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l572 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l400 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1818 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d1796 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 l580 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1816 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1833 : Cert := (.split 3 0 l386 (.split 3 1 l13 (.split 3 2 l571 (.split 3 6 l14 (.split 3 7 l488 (.split 3 8 l313 (.split 3 9 l15 (.split 3 10 l417 (.split 3 11 l418 (.split 3 12 l16 (.split 3 13 l314 (.split 3 14 l17 (.dead 3)))))))))))))
noncomputable def d1853 : Cert := (.split 5 0 l497 (.split 5 1 l25 (.split 5 2 l572 (.split 5 3 l26 (.split 5 4 l422 (.split 5 7 l534 (.split 5 8 l384 (.split 5 9 l27 (.split 5 10 l423 (.split 5 11 l424 (.split 5 12 l425 (.split 5 14 l28 (.dead 5)))))))))))))
noncomputable def d1855 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 d1833 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 l580 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 d1853 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1861 : Cert := (.split 0 2 (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,2] 0 4) (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0] 0 4) (.split 0 8 d1818 (.split 0 9 d1855 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 (.leaf [9,1,3,5,13,8] [10,11,4,12,6,0,14] 0 5) (.dead 0)))))))))))))
noncomputable def d1866 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l532 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d1861 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 l533 (.dead 9)))))))))))))
noncomputable def d1872 : Cert := (.split 7 0 l427 (.split 7 2 l577 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l578 (.split 7 9 d1866 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d1878 : Cert := (.split 13 1 l63 (.split 13 2 (.leaf [9,2,3,5,13] [10,11,4,12,6,0,7,8] 1 4) (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1763 (.split 13 8 d1872 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1901 : Cert := (.split 0 2 l365 (.split 0 3 l410 (.split 0 4 l411 (.split 0 5 l412 (.split 0 6 l500 (.split 0 8 l366 (.split 0 9 l501 (.split 0 10 l413 (.split 0 11 l414 (.split 0 12 l415 (.split 0 13 l416 (.split 0 14 l502 (.dead 0)))))))))))))
noncomputable def d1914 : Cert := (.split 7 0 l427 (.split 7 2 l577 (.split 7 3 l428 (.split 7 4 l429 (.split 7 5 l430 (.split 7 6 l578 (.split 7 9 l543 (.split 7 10 l431 (.split 7 11 l432 (.split 7 12 l433 (.split 7 13 l434 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d1920 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l444 (.split 13 5 l65 (.split 13 7 d1901 (.split 13 8 d1914 (.split 13 9 l66 (.split 13 10 l445 (.split 13 11 l446 (.split 13 12 l447 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1921 : Cert := (.split 8 0 l435 (.split 8 1 d1742 (.split 8 3 l436 (.split 8 4 l437 (.split 8 5 l438 (.split 8 6 d1878 (.split 8 7 l439 (.split 8 10 l440 (.split 8 11 l441 (.split 8 12 l442 (.split 8 13 l443 (.split 8 14 d1920 (.dead 8)))))))))))))
noncomputable def d1926 : Cert := (.split 11 0 l48 (.split 11 1 d1459 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d1921 (.split 11 10 l53 (.split 11 12 l319 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d1931 : Cert := (.split 4 0 l18 (.split 4 1 (.leaf [9,2,6,0,7,8] [10,3,4,1] 1 1) (.split 4 2 l19 (.split 4 3 (.leaf [9,1,2,6,0] [10,3,4] 1 1) (.split 4 6 d1431 (.split 4 7 l20 (.split 4 8 l21 (.split 4 9 d1926 (.split 4 10 l22 (.split 4 11 l23 (.split 4 13 l24 (.split 4 14 (.leaf [9,2,6,0,7,8] [10,3,4,14,1] 1 1) (.dead 4)))))))))))))
noncomputable def d1970 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 l467 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d1991 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l553 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2002 : Cert := (.split 14 2 l68 (.split 14 3 d1991 (.split 14 4 l69 (.split 14 5 l629 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l630 (.dead 14)))))))))))))
noncomputable def d2018 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2025 : Cert := (.split 13 1 l63 (.split 13 2 d2002 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2018 (.split 13 8 l354 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2044 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2055 : Cert := (.split 14 2 l68 (.split 14 3 d2044 (.split 14 4 l69 (.split 14 5 l629 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l630 (.dead 14)))))))))))))
noncomputable def d2071 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2078 : Cert := (.split 13 1 l63 (.split 13 2 d2055 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2071 (.split 13 8 l637 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2100 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2107 : Cert := (.split 13 1 l63 (.split 13 2 l566 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2100 (.split 13 8 l579 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2108 : Cert := (.split 7 0 l604 (.split 7 2 d2025 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 d2078 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 d2107 (.dead 7)))))))))))))
noncomputable def d2113 : Cert := (.split 11 0 l48 (.split 11 1 d1970 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2108 (.split 11 10 l53 (.split 11 12 l318 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2144 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2157 : Cert := (.split 7 0 l604 (.split 7 2 l354 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l637 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2163 : Cert := (.split 13 1 l63 (.split 13 2 l521 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2144 (.split 13 8 d2157 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2185 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2198 : Cert := (.split 7 0 l604 (.split 7 2 l354 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l637 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2204 : Cert := (.split 13 1 l63 (.split 13 2 l521 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2185 (.split 13 8 d2198 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2208 : Cert := (.split 10 0 l42 (.split 10 1 l520 (.split 10 2 l43 (.split 10 4 d2163 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d2204 (.split 10 12 l449 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d2213 : Cert := (.split 11 0 l48 (.split 11 1 l455 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2208 (.split 11 10 l53 (.split 11 12 l318 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2214 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l628 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d2113 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d2213 (.dead 9)))))))))))))
noncomputable def d2244 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 l469 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2267 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2287 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 (.leaf [9,2,3,5,13,0,7] [10,11,4,6,14,1,8] 0 4) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2298 : Cert := (.split 14 2 l68 (.split 14 3 d2287 (.split 14 4 l69 (.split 14 5 (.leaf [9,2,14,5,13,8] [10,3,4,6,0,1] 1 1) (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 (.leaf [9,2,14,13,8] [10,3,4,6,0,1] 1 1) (.dead 14)))))))))))))
noncomputable def d2304 : Cert := (.split 7 0 l604 (.split 7 2 l658 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 d2298 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2310 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2267 (.split 13 8 d2304 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2315 : Cert := (.split 11 0 l48 (.split 11 1 d2244 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2310 (.split 11 10 l53 (.split 11 12 l318 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2346 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2359 : Cert := (.split 7 0 l604 (.split 7 2 l658 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l533 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2365 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2346 (.split 13 8 d2359 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2387 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2400 : Cert := (.split 7 0 l604 (.split 7 2 l658 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l533 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2406 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2387 (.split 13 8 d2400 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2410 : Cert := (.split 10 0 l42 (.split 10 1 l520 (.split 10 2 l43 (.split 10 4 d2365 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d2406 (.split 10 12 l449 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d2415 : Cert := (.split 11 0 l48 (.split 11 1 l455 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2410 (.split 11 10 l53 (.split 11 12 l318 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2416 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l628 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d2315 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d2415 (.dead 9)))))))))))))
noncomputable def d2417 : Cert := (.split 8 0 l613 (.split 8 1 d2214 (.split 8 3 l614 (.split 8 4 l615 (.split 8 5 l616 (.split 8 6 l617 (.split 8 7 l618 (.split 8 10 l619 (.split 8 11 l620 (.split 8 12 l621 (.split 8 13 l622 (.split 8 14 d2416 (.dead 8)))))))))))))
noncomputable def d2441 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 l467 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2462 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l553 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2473 : Cert := (.split 14 2 l68 (.split 14 3 d2462 (.split 14 4 l69 (.split 14 5 l664 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l665 (.dead 14)))))))))))))
noncomputable def d2489 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2496 : Cert := (.split 13 1 l63 (.split 13 2 d2473 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2489 (.split 13 8 l354 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2515 : Cert := (.split 1 0 l355 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l356 (.split 1 8 l470 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2526 : Cert := (.split 14 2 l68 (.split 14 3 d2515 (.split 14 4 l69 (.split 14 5 l664 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 l665 (.dead 14)))))))))))))
noncomputable def d2542 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2549 : Cert := (.split 13 1 l63 (.split 13 2 d2526 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2542 (.split 13 8 l637 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2571 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2578 : Cert := (.split 13 1 l63 (.split 13 2 l566 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2571 (.split 13 8 l579 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2579 : Cert := (.split 7 0 l604 (.split 7 2 d2496 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 d2549 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 d2578 (.dead 7)))))))))))))
noncomputable def d2584 : Cert := (.split 11 0 l48 (.split 11 1 d2441 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2579 (.split 11 10 l53 (.split 11 12 l319 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2615 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2628 : Cert := (.split 7 0 l604 (.split 7 2 l354 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l637 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2634 : Cert := (.split 13 1 l63 (.split 13 2 l521 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2615 (.split 13 8 d2628 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2656 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2669 : Cert := (.split 7 0 l604 (.split 7 2 l354 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l637 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2675 : Cert := (.split 13 1 l63 (.split 13 2 l521 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2656 (.split 13 8 d2669 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2679 : Cert := (.split 10 0 l42 (.split 10 1 l520 (.split 10 2 l43 (.split 10 4 d2634 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d2675 (.split 10 12 l663 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d2684 : Cert := (.split 11 0 l48 (.split 11 1 l455 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2679 (.split 11 10 l53 (.split 11 12 l319 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2685 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l628 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d2584 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d2684 (.dead 9)))))))))))))
noncomputable def d2715 : Cert := (.split 1 0 l450 (.split 1 4 l0 (.split 1 5 l451 (.split 1 6 l1 (.split 1 7 l452 (.split 1 8 l469 (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l453 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2738 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2758 : Cert := (.split 1 0 l385 (.split 1 4 l0 (.split 1 5 l281 (.split 1 6 l1 (.split 1 7 l482 (.split 1 8 (.leaf [9,2,3,5,13,0,7] [10,11,4,12,6,14,1,8] 0 5) (.split 1 9 l2 (.split 1 10 l3 (.split 1 11 l4 (.split 1 12 l5 (.split 1 13 l284 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d2769 : Cert := (.split 14 2 l68 (.split 14 3 d2758 (.split 14 4 l69 (.split 14 5 (.leaf [9,2,14,5,13,8] [10,3,4,12,6,0,1] 1 1) (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l627 (.split 14 10 l73 (.split 14 11 l74 (.split 14 12 l75 (.split 14 13 (.leaf [9,2,14,13,8] [10,3,5,6,0,1] 1 1) (.dead 14)))))))))))))
noncomputable def d2775 : Cert := (.split 7 0 l604 (.split 7 2 l687 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 d2769 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2781 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2738 (.split 13 8 d2775 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2786 : Cert := (.split 11 0 l48 (.split 11 1 d2715 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2781 (.split 11 10 l53 (.split 11 12 l319 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2817 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2830 : Cert := (.split 7 0 l604 (.split 7 2 l687 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l533 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2836 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2817 (.split 13 8 d2830 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2858 : Cert := (.split 0 2 l365 (.split 0 3 l584 (.split 0 4 l585 (.split 0 5 l586 (.split 0 6 l587 (.split 0 8 l366 (.split 0 9 l631 (.split 0 10 l588 (.split 0 11 l589 (.split 0 12 l590 (.split 0 13 l591 (.split 0 14 l632 (.dead 0)))))))))))))
noncomputable def d2871 : Cert := (.split 7 0 l604 (.split 7 2 l687 (.split 7 3 l605 (.split 7 4 l606 (.split 7 5 l607 (.split 7 6 l608 (.split 7 9 l533 (.split 7 10 l609 (.split 7 11 l610 (.split 7 12 l611 (.split 7 13 l612 (.split 7 14 l579 (.dead 7)))))))))))))
noncomputable def d2877 : Cert := (.split 13 1 l63 (.split 13 2 l583 (.split 13 3 l64 (.split 13 4 l623 (.split 13 5 l65 (.split 13 7 d2858 (.split 13 8 d2871 (.split 13 9 l66 (.split 13 10 l624 (.split 13 11 l625 (.split 13 12 l626 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d2881 : Cert := (.split 10 0 l42 (.split 10 1 l520 (.split 10 2 l43 (.split 10 4 d2836 (.split 10 5 l44 (.split 10 6 l344 (.split 10 7 l45 (.split 10 8 l46 (.split 10 9 d2877 (.split 10 12 l663 (.split 10 13 l47 (.split 10 14 l345 (.dead 10)))))))))))))
noncomputable def d2886 : Cert := (.split 11 0 l48 (.split 11 1 l455 (.split 11 2 l49 (.split 11 5 l50 (.split 11 6 l346 (.split 11 7 l51 (.split 11 8 l52 (.split 11 9 d2881 (.split 11 10 l53 (.split 11 12 l319 (.split 11 13 l54 (.split 11 14 l347 (.dead 11)))))))))))))
noncomputable def d2887 : Cert := (.split 9 0 l36 (.split 9 3 l37 (.split 9 4 l341 (.split 9 5 l38 (.split 9 6 l628 (.split 9 7 l39 (.split 9 8 l40 (.split 9 10 d2786 (.split 9 11 l342 (.split 9 12 l343 (.split 9 13 l41 (.split 9 14 d2886 (.dead 9)))))))))))))
noncomputable def d2888 : Cert := (.split 8 0 l613 (.split 8 1 d2685 (.split 8 3 l614 (.split 8 4 l615 (.split 8 5 l616 (.split 8 6 l617 (.split 8 7 l618 (.split 8 10 l619 (.split 8 11 l620 (.split 8 12 l621 (.split 8 13 l622 (.split 8 14 d2887 (.dead 8)))))))))))))
noncomputable def d2893 : Cert := (.split 4 0 l18 (.split 4 1 (.leaf [9,2,14,0,7,8] [10,3,4,1] 1 1) (.split 4 2 l19 (.split 4 3 (.leaf [9,1,2,14] [10,3,4] 1 1) (.split 4 6 d2417 (.split 4 7 l20 (.split 4 8 l21 (.split 4 9 d2888 (.split 4 10 l22 (.split 4 11 l23 (.split 4 13 l24 (.split 4 14 (.leaf [9,1,3,5,6] [10,11,4,14,0,7,8,2] 0 0) (.dead 4)))))))))))))
noncomputable def d2898 : Cert := (.split 6 1 (.leaf [9,2,14,0,7,8] [10,3,5,6,1] 1 1) (.split 6 2 l29 (.split 6 3 (.leaf [9,1,2,14] [10,3,5,6] 1 1) (.split 6 4 l30 (.split 6 5 (.leaf [9,1,2,14] [10,3,5,6] 1 2) (.split 6 7 l31 (.split 6 8 l32 (.split 6 9 d2893 (.split 6 10 l33 (.split 6 11 l34 (.split 6 12 l35 (.split 6 13 (.leaf [9,1,2,14] [10,3,5,6,13] 1 3) (.dead 6)))))))))))))
noncomputable def d2899 : Cert := (.split 2 0 l7 (.split 2 1 d932 (.split 2 4 (.leaf [9,2,4,12] [10,3,5,6,0,1] 0 1) (.split 2 5 l8 (.split 2 6 d1931 (.split 2 7 l9 (.split 2 8 l10 (.split 2 9 l11 (.split 2 11 (.leaf [9,2,11,4,12] [10,3,5,6,0,1] 0 1) (.split 2 12 (.leaf [9,2,12] [10,3,5,6,0,1] 0 1) (.split 2 13 l12 (.split 2 14 d2898 (.dead 2)))))))))))))
noncomputable def d2915 : Cert := (.split 6 1 (.leaf [9,1,3,5,6] [10,11,4,12,14,0,7,8,2] 1 0) (.split 6 2 l29 (.split 6 3 (.leaf [9,1,3,5,6] [10,11,4,12,14,0,7,8,2] 2 0) (.split 6 4 l30 (.split 6 5 (.leaf [9,1,3,5,6] [10,11,4,12,14,0,7,8,2] 3 0) (.split 6 7 l31 (.split 6 8 l32 (.split 6 9 (.leaf [9,1,3,5,6] [10,11,4,12,14,0,7,8,2] 0 0) (.split 6 10 l33 (.split 6 11 l34 (.split 6 12 l35 (.split 6 13 (.leaf [9,1,3,5,6,13] [10,11,4,12,14,0,7,8,2] 4 0) (.dead 6)))))))))))))
noncomputable def d2916 : Cert := (.split 12 0 (.leaf [9,1,3,5,6,14] [10,11,4,12,0,7,8,2] 1 0) (.split 12 1 d265 (.split 12 2 (.leaf [9,1,3,5,6,0] [10,11,4,12,2] 1 0) (.split 12 3 d279 (.split 12 4 (.leaf [9,1,3,5,6,0] [10,11,4,12] 1 2) (.split 12 7 (.leaf [9,1,3,5,6,0] [10,11,4,12,7,8,2] 1 0) (.split 12 8 (.leaf [9,1,3,5,6,0] [10,11,4,12,8,2] 1 0) (.split 12 9 d2899 (.split 12 10 (.leaf [9,1,3,5,6,0] [10,11,4,12] 1 0) (.split 12 11 (.leaf [9,1,3,5,6,0] [10,11,4,12] 1 1) (.split 12 13 (.leaf [9,1,3,5,6,14] [10,11,4,12,13,0,7,8,2] 1 0) (.split 12 14 d2915 (.dead 12)))))))))))))
noncomputable def cert : Cert := d2916

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 9 10 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29768_aux

theorem PEqualNP.Outside.L_lib_29768 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29768_aux.sound 15 PEqualNP.Outside.L_lib_29768_aux.NN 9 10 PEqualNP.Outside.L_lib_29768_aux.arcs PEqualNP.Outside.L_lib_29768_aux.cert (by decide) PEqualNP.Outside.L_lib_29768_aux.ok
