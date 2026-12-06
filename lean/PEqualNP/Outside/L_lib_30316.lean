import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30316_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,35,67,73,100,106,133,139,160,166,192,204,225,232,257,258,291,292,324,325,357,358,384,385]

noncomputable def l0 : Cert := (.leaf [1,4,11,6,12] [7,8,2,3,10,5,0] 0 0)
noncomputable def l1 : Cert := (.leaf [1,6,12] [7,8,2,3,4,5,0] 0 0)
noncomputable def l2 : Cert := (.leaf [1,9,4,11,6,12] [7,8,2,3,10,5,0] 0 0)
noncomputable def l3 : Cert := (.leaf [1,11,6,12] [7,8,2,3,4,5,0] 0 0)
noncomputable def l4 : Cert := (.leaf [1,12] [7,8,2,3,4,5,0] 0 0)
noncomputable def l5 : Cert := (.leaf [1,3,4,5,6,12] [7,8,2,0] 0 0)
noncomputable def l6 : Cert := (.leaf [1,3,4,11,6,12] [7,8,2,5,0] 0 0)
noncomputable def l7 : Cert := (.leaf [1,3,4,5,0] [7,8,2] 0 0)
noncomputable def l8 : Cert := (.leaf [1,3,4,5,0] [7,8,2] 0 1)
noncomputable def l9 : Cert := (.leaf [1,3,4,11,6,12] [7,8,2,10,5,0] 0 0)
noncomputable def l10 : Cert := (.leaf [1,3] [7,8,2,9,4,5,0] 0 0)
noncomputable def l11 : Cert := (.leaf [1,3,6,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l12 : Cert := (.leaf [1,3,11,6,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l13 : Cert := (.leaf [1,3,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l14 : Cert := (.leaf [1,3,10,5,6,12] [7,8,2,9,4,0] 0 0)
noncomputable def l15 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4] 0 2)
noncomputable def l16 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4] 0 0)
noncomputable def l17 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4] 0 1)
noncomputable def l18 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4] 0 3)
noncomputable def l23 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 2)
noncomputable def l24 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 4)
noncomputable def l25 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 0)
noncomputable def l26 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 1)
noncomputable def l27 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 3)
noncomputable def l28 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6] 0 5)
noncomputable def l29 : Cert := (.leaf [1,3,4,5,6,12] [7,0] 0 0)
noncomputable def l30 : Cert := (.leaf [1,2,9,4,11,6,12] [7,3,10,5,0] 0 0)
noncomputable def l31 : Cert := (.leaf [1,3,4,11,6,12] [7,5,0] 0 0)
noncomputable def l32 : Cert := (.leaf [1,3,4,11,6,12] [7,10,5,0] 0 0)
noncomputable def l33 : Cert := (.leaf [1,3,4,5,6,12] [7,8,0] 0 0)
noncomputable def l34 : Cert := (.leaf [1,2,9,4,11,6,12] [7,8,3,10,5,0] 0 0)
noncomputable def l35 : Cert := (.leaf [1,3,4,11,6,12] [7,8,5,0] 0 0)
noncomputable def l36 : Cert := (.leaf [1,3,4,5,0] [7,8] 0 0)
noncomputable def l37 : Cert := (.leaf [1,3,4,11,6,12] [7,8,10,5,0] 0 0)
noncomputable def l38 : Cert := (.leaf [1,3,4,5,6,12] [7,8,2,9,0] 0 0)
noncomputable def l39 : Cert := (.leaf [1,3,4,5,0] [7,8,2,9] 0 2)
noncomputable def l40 : Cert := (.leaf [1,3,4,11,6,12] [7,8,2,9,5,0] 0 0)
noncomputable def l41 : Cert := (.leaf [1,3,4,5,0] [7,8,2,9] 0 0)
noncomputable def l42 : Cert := (.leaf [1,3,4,5,0] [7,8,2,9] 0 1)
noncomputable def l43 : Cert := (.leaf [1,3,4,11,6,12] [7,8,2,9,10,5,0] 0 0)
noncomputable def l44 : Cert := (.leaf [1,3,10] [7,8,2,9,4,5,0] 0 0)
noncomputable def l45 : Cert := (.leaf [1,3,10] [7,8,2,9,4,5,0] 1 0)
noncomputable def l46 : Cert := (.leaf [1,3,10,6,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l47 : Cert := (.leaf [1,3,10,11,6,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l48 : Cert := (.leaf [1,3,10,12] [7,8,2,9,4,5,0] 0 0)
noncomputable def l49 : Cert := (.leaf [1,3,10,5,6,12] [7,8,2,9,4,11,0] 0 0)
noncomputable def l50 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11] 0 2)
noncomputable def l51 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11] 0 4)
noncomputable def l52 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11] 0 0)
noncomputable def l53 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11] 0 1)
noncomputable def l54 : Cert := (.leaf [1,3,10,5,0] [7,8,2,9,4,11] 0 3)
noncomputable def l65 : Cert := (.leaf [1,3,4,5,6] [7,8,2,12,0] 0 0)
noncomputable def l66 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,12,0] 0 0)
noncomputable def l68 : Cert := (.leaf [1,3,4,5,6] [7,8,12,0] 0 0)
noncomputable def l69 : Cert := (.leaf [1,3,4,5,6] [7,8,2,9,12,0] 0 0)
noncomputable def l70 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,11,12,0] 0 0)
noncomputable def l74 : Cert := (.leaf [1,2,9] [7,8,4,5,0] 0 0)
noncomputable def l75 : Cert := (.leaf [1,2,9] [7,8,6,0] 0 0)
noncomputable def l76 : Cert := (.leaf [1,2,9] [7,8,11,5,0] 0 0)
noncomputable def l77 : Cert := (.leaf [1,2] [7,8,9,4,5,0] 0 0)
noncomputable def l93 : Cert := (.leaf [1,3,4,11] [7,8,2,9,6,0] 0 0)
noncomputable def l94 : Cert := (.leaf [1,3,4,11] [7,8,2,9,6,0] 1 0)
noncomputable def l95 : Cert := (.leaf [1,3,4,11,10] [7,8,2,9,6,0] 2 0)
noncomputable def l96 : Cert := (.leaf [1,3,4] [7,8,2,9,11,5,0] 0 0)
noncomputable def l97 : Cert := (.leaf [1,3,4] [7,8,2,9,11,5,0] 1 0)
noncomputable def l99 : Cert := (.leaf [1,3,4,10] [7,8,2,9,11,5,0] 2 0)
noncomputable def l103 : Cert := (.leaf [1,3,4,5,6] [7,8,2,12,0] 1 0)
noncomputable def l104 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,12,0] 1 0)
noncomputable def l106 : Cert := (.leaf [1,3,4,5,6] [7,8,12,0] 1 0)
noncomputable def l107 : Cert := (.leaf [1,3,4,5,6] [7,8,2,9,12,0] 1 0)
noncomputable def l108 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,11,12,0] 1 0)
noncomputable def l109 : Cert := (.leaf [1,2,4,11,6,12] [7,8,9,3,10,5,0] 0 0)
noncomputable def l110 : Cert := (.leaf [1,2,6,12] [7,8,9,4,5,0] 0 0)
noncomputable def l111 : Cert := (.leaf [1,2,11,6,12] [7,8,9,4,5,0] 0 0)
noncomputable def l119 : Cert := (.leaf [1,3,4,5,6] [7,8,2,12,0] 3 0)
noncomputable def l121 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,12,0] 3 0)
noncomputable def l123 : Cert := (.leaf [1,3,4,5,6] [7,8,12,0] 3 0)
noncomputable def l124 : Cert := (.leaf [1,3,4,5,6] [7,8,2,9,12,0] 3 0)
noncomputable def l126 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,11,12,0] 3 0)
noncomputable def l127 : Cert := (.leaf [1,3,4,6,12] [7,8,2,9,11,5,0] 0 0)
noncomputable def l128 : Cert := (.leaf [1,3,10,5,6] [7,8,2,12,0] 2 0)
noncomputable def l131 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,12,0] 2 0)
noncomputable def l133 : Cert := (.leaf [1,3,10,5,6] [7,8,12,0] 2 0)
noncomputable def l134 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,12,0] 2 0)
noncomputable def l135 : Cert := (.leaf [1,3,10,5,6] [7,8,2,9,4,11,12,0] 2 0)
noncomputable def l144 : Cert := (.leaf [1,8] [7,2,3,4,5,0] 0 0)
noncomputable def l145 : Cert := (.leaf [1,8] [7,4,5,0] 0 0)
noncomputable def l146 : Cert := (.leaf [1,8] [7,6,0] 0 0)
noncomputable def l147 : Cert := (.leaf [1,8] [7,9,4,5,0] 0 0)
noncomputable def l148 : Cert := (.leaf [1,8] [7,11,5,0] 0 0)
noncomputable def l149 : Cert := (.leaf [1,8] [7,12,0] 0 0)
noncomputable def l152 : Cert := (.leaf [1,3,10,0] [7,8,2,9,4,5,6,12] 0 5)
noncomputable def l167 : Cert := (.leaf [1,10,5,0] [7,8,2,3] 0 2)
noncomputable def l169 : Cert := (.leaf [1,10,5,0] [7,8,2,3] 0 0)
noncomputable def l170 : Cert := (.leaf [1,10,5,0] [7,8,2,3] 0 1)
noncomputable def l171 : Cert := (.leaf [1,10,5,0] [7,8,2,3,9] 0 3)
noncomputable def l177 : Cert := (.leaf [1,3,0] [7,8,2,9,4,5,6,12,10] 0 4)
noncomputable def l178 : Cert := (.leaf [1,3,5,0] [7,8,2,9,4,11,6,12,10] 0 4)
noncomputable def d22 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 (.leaf [1,2,4,11,6] [7,8,9,3,10,5,0] 0 0) (.split 2 5 l6 (.split 2 6 (.leaf [1,2,6] [7,8,9,4,5,0] 0 0) (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 (.leaf [1,2,11,6] [7,8,9,4,5,0] 0 0) (.split 2 12 l65 (.dead 2)))))))))))
noncomputable def d26 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d22 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l68 (.dead 8)))))))))))
noncomputable def d39 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l70 (.dead 11)))))))))))
noncomputable def d53 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 (.leaf [1,3,4,6] [7,8,2,9,11,5,0] 0 0) (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l66 (.dead 4)))))))))))
noncomputable def d55 : Cert := (.split 9 0 l38 (.split 9 1 d26 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d39 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d53 (.split 9 12 l69 (.dead 9)))))))))))
noncomputable def d74 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l103 (.dead 2)))))))))))
noncomputable def d78 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d74 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l106 (.dead 8)))))))))))
noncomputable def d91 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l108 (.dead 11)))))))))))
noncomputable def d105 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 (.leaf [1,3,4,6] [7,8,2,9,11,5,0] 1 0) (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l104 (.dead 4)))))))))))
noncomputable def d107 : Cert := (.split 9 0 l38 (.split 9 1 d78 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d91 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d105 (.split 9 12 l107 (.dead 9)))))))))))
noncomputable def d126 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l119 (.dead 2)))))))))))
noncomputable def d130 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d126 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l123 (.dead 8)))))))))))
noncomputable def d143 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l126 (.dead 11)))))))))))
noncomputable def d157 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l121 (.dead 4)))))))))))
noncomputable def d159 : Cert := (.split 9 0 l38 (.split 9 1 d130 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d143 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d157 (.split 9 12 l124 (.dead 9)))))))))))
noncomputable def d180 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l128 (.dead 2)))))))))))
noncomputable def d184 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d180 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l133 (.dead 8)))))))))))
noncomputable def d197 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l135 (.dead 11)))))))))))
noncomputable def d211 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l131 (.dead 4)))))))))))
noncomputable def d213 : Cert := (.split 9 0 l38 (.split 9 1 d184 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d197 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d211 (.split 9 12 l134 (.dead 9)))))))))))
noncomputable def d215 : Cert := (.split 6 1 d55 (.split 6 2 l23 (.split 6 3 d107 (.split 6 4 l24 (.split 6 5 d159 (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 d213 (.split 6 11 l28 (.dead 6)))))))))))
noncomputable def d226 : Cert := (.split 7 0 l29 (.split 7 2 l144 (.split 7 3 l30 (.split 7 4 l145 (.split 7 5 l31 (.split 7 6 l146 (.split 7 9 l147 (.split 7 10 l32 (.split 7 11 l148 (.split 7 12 l149 (.dead 7)))))))))))
noncomputable def d231 : Cert := (.split 1 0 (.leaf [1,0] [7,8,2,3,4,5,6,12] 0 3) (.split 1 4 l0 (.split 1 5 (.leaf [1,5,0] [7,8,2,3,4,11,6,12] 0 3) (.split 1 6 l1 (.split 1 7 d215 (.split 1 8 d226 (.split 1 9 l2 (.split 1 10 (.leaf [1,10,5,0] [7,8,2,3,4,11,6,12] 0 3) (.split 1 11 l3 (.split 1 12 l4 (.dead 1)))))))))))
noncomputable def d245 : Cert := (.split 10 0 l152 (.split 10 1 l44 (.split 10 2 (.leaf [1,5,0] [7,8,2,3,10] 0 2) (.split 10 3 l45 (.split 10 6 l46 (.split 10 7 (.leaf [1,5,0] [7,8,2,3,10] 0 0) (.split 10 8 (.leaf [1,5,0] [7,8,2,3,10] 0 1) (.split 10 9 (.leaf [1,5,0] [7,8,2,3,10,9] 0 3) (.split 10 11 l47 (.split 10 12 l48 (.dead 10)))))))))))
noncomputable def d264 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l65 (.dead 2)))))))))))
noncomputable def d268 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d264 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l68 (.dead 8)))))))))))
noncomputable def d281 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l70 (.dead 11)))))))))))
noncomputable def d295 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l66 (.dead 4)))))))))))
noncomputable def d297 : Cert := (.split 9 0 l38 (.split 9 1 d268 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d281 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d295 (.split 9 12 l69 (.dead 9)))))))))))
noncomputable def d316 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l103 (.dead 2)))))))))))
noncomputable def d320 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d316 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l106 (.dead 8)))))))))))
noncomputable def d333 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l108 (.dead 11)))))))))))
noncomputable def d347 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l104 (.dead 4)))))))))))
noncomputable def d349 : Cert := (.split 9 0 l38 (.split 9 1 d320 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d333 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d347 (.split 9 12 l107 (.dead 9)))))))))))
noncomputable def d368 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l119 (.dead 2)))))))))))
noncomputable def d372 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d368 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l123 (.dead 8)))))))))))
noncomputable def d385 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l126 (.dead 11)))))))))))
noncomputable def d399 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l121 (.dead 4)))))))))))
noncomputable def d401 : Cert := (.split 9 0 l38 (.split 9 1 d372 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d385 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d399 (.split 9 12 l124 (.dead 9)))))))))))
noncomputable def d422 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l128 (.dead 2)))))))))))
noncomputable def d426 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d422 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l133 (.dead 8)))))))))))
noncomputable def d439 : Cert := (.split 10 0 l152 (.split 10 1 l44 (.split 10 2 (.leaf [1,3,4,5,0] [7,8,2,9,6,10] 0 2) (.split 10 3 l45 (.split 10 6 l46 (.split 10 7 (.leaf [1,3,4,5,0] [7,8,2,9,6,10] 0 0) (.split 10 8 (.leaf [1,3,4,5,0] [7,8,2,9,6,10] 0 1) (.split 10 9 (.leaf [1,3,4,5,0] [7,8,2,9,6,10] 0 3) (.split 10 11 l47 (.split 10 12 l48 (.dead 10)))))))))))
noncomputable def d453 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l131 (.dead 4)))))))))))
noncomputable def d455 : Cert := (.split 9 0 l38 (.split 9 1 d426 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d439 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d453 (.split 9 12 l134 (.dead 9)))))))))))
noncomputable def d457 : Cert := (.split 6 1 d297 (.split 6 2 l23 (.split 6 3 d349 (.split 6 4 l24 (.split 6 5 d401 (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 d455 (.split 6 11 l28 (.dead 6)))))))))))
noncomputable def d468 : Cert := (.split 7 0 l29 (.split 7 2 l144 (.split 7 3 l30 (.split 7 4 l145 (.split 7 5 l31 (.split 7 6 l146 (.split 7 9 l147 (.split 7 10 l32 (.split 7 11 l148 (.split 7 12 l149 (.dead 7)))))))))))
noncomputable def d480 : Cert := (.split 3 0 (.leaf [1,3,0] [7,8,2,9,4,5,6,12] 0 5) (.split 3 1 l10 (.split 3 2 l167 (.split 3 5 (.leaf [1,10,4,11,6,12] [7,8,2,3,5,0] 0 0) (.split 3 6 l11 (.split 3 7 l169 (.split 3 8 l170 (.split 3 9 l171 (.split 3 11 l12 (.split 3 12 l13 (.dead 3)))))))))))
noncomputable def d483 : Cert := (.split 1 0 (.leaf [1,0] [7,8,2,3,4,5,6,12] 0 5) (.split 1 4 l0 (.split 1 5 d245 (.split 1 6 l1 (.split 1 7 d457 (.split 1 8 d468 (.split 1 9 l2 (.split 1 10 d480 (.split 1 11 l3 (.split 1 12 l4 (.dead 1)))))))))))
noncomputable def d504 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 (.leaf [1,2,3] [7,8,4,5,0] 1 0) (.split 8 5 l35 (.split 8 6 (.leaf [1,2,3] [7,8,6,0] 1 0) (.split 8 7 l36 (.split 8 9 (.leaf [1,2,3] [7,8,9,4,5,0] 1 0) (.split 8 10 l37 (.split 8 11 (.leaf [1,2,3] [7,8,11,5,0] 1 0) (.split 8 12 (.leaf [1,2,3] [7,8,12,0] 1 0) (.dead 8)))))))))))
noncomputable def d524 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l65 (.dead 2)))))))))))
noncomputable def d528 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d524 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l68 (.dead 8)))))))))))
noncomputable def d541 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l70 (.dead 11)))))))))))
noncomputable def d555 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l66 (.dead 4)))))))))))
noncomputable def d557 : Cert := (.split 9 0 l38 (.split 9 1 d528 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d541 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d555 (.split 9 12 l69 (.dead 9)))))))))))
noncomputable def d571 : Cert := (.split 9 0 l38 (.split 9 1 l74 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 (.leaf [1,2,9,6,12] [7,8,4,5,0] 0 0) (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 (.leaf [1,2,9,11,6,12] [7,8,4,5,0] 0 0) (.split 9 12 l107 (.dead 9)))))))))))
noncomputable def d585 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l103 (.dead 2)))))))))))
noncomputable def d589 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 d571 (.split 8 5 l35 (.split 8 6 (.leaf [1,2,9,4,5,0] [7,8,6,3] 0 0) (.split 8 7 l36 (.split 8 9 d585 (.split 8 10 l37 (.split 8 11 (.leaf [1,2,9,4,5,0] [7,8,11,6,3] 0 0) (.split 8 12 l106 (.dead 8)))))))))))
noncomputable def d608 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l119 (.dead 2)))))))))))
noncomputable def d612 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d608 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l123 (.dead 8)))))))))))
noncomputable def d625 : Cert := (.split 10 0 (.leaf [1,3,10,0] [7,8,2,9,4,5,6] 0 5) (.split 10 1 l44 (.split 10 2 (.leaf [1,3,4,5,0] [7,8,2,9,6,12,10] 0 2) (.split 10 3 l45 (.split 10 6 l46 (.split 10 7 (.leaf [1,3,4,5,0] [7,8,2,9,6,12,10] 0 0) (.split 10 8 (.leaf [1,3,4,5,0] [7,8,2,9,6,12,10] 0 1) (.split 10 9 (.leaf [1,3,4,5,0] [7,8,2,9,6,12,10] 0 3) (.split 10 11 l47 (.split 10 12 l48 (.dead 10)))))))))))
noncomputable def d639 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l121 (.dead 4)))))))))))
noncomputable def d641 : Cert := (.split 9 0 l38 (.split 9 1 d612 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d625 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d639 (.split 9 12 l124 (.dead 9)))))))))))
noncomputable def d662 : Cert := (.split 2 0 l5 (.split 2 1 l77 (.split 2 4 l109 (.split 2 5 l6 (.split 2 6 l110 (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 l111 (.split 2 12 l128 (.dead 2)))))))))))
noncomputable def d666 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 l74 (.split 8 5 l35 (.split 8 6 l75 (.split 8 7 l36 (.split 8 9 d662 (.split 8 10 l37 (.split 8 11 l76 (.split 8 12 l133 (.dead 8)))))))))))
noncomputable def d679 : Cert := (.split 11 0 l49 (.split 11 1 l93 (.split 11 2 l50 (.split 11 3 l94 (.split 11 4 l51 (.split 11 7 l52 (.split 11 8 l53 (.split 11 9 l54 (.split 11 10 l95 (.split 11 12 l135 (.dead 11)))))))))))
noncomputable def d693 : Cert := (.split 4 0 l14 (.split 4 1 l96 (.split 4 2 l15 (.split 4 3 l97 (.split 4 6 l127 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l99 (.split 4 12 l131 (.dead 4)))))))))))
noncomputable def d695 : Cert := (.split 9 0 l38 (.split 9 1 d666 (.split 9 2 l39 (.split 9 5 l40 (.split 9 6 d679 (.split 9 7 l41 (.split 9 8 l42 (.split 9 10 l43 (.split 9 11 d693 (.split 9 12 l134 (.dead 9)))))))))))
noncomputable def d697 : Cert := (.split 6 1 d557 (.split 6 2 l23 (.split 6 3 d589 (.split 6 4 l24 (.split 6 5 d641 (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 d695 (.split 6 11 l28 (.dead 6)))))))))))
noncomputable def d708 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [1,3,8] [7,2,9,4,5,0] 0 0) (.split 7 3 l30 (.split 7 4 (.leaf [1,3,8] [7,4,5,0] 0 0) (.split 7 5 l31 (.split 7 6 (.leaf [1,3,8] [7,6,0] 0 0) (.split 7 9 (.leaf [1,3,8] [7,9,4,5,0] 0 0) (.split 7 10 l32 (.split 7 11 (.leaf [1,3,8] [7,11,5,0] 0 0) (.split 7 12 (.leaf [1,3,8] [7,12,0] 0 0) (.dead 7)))))))))))
noncomputable def d720 : Cert := (.split 8 0 l33 (.split 8 3 l34 (.split 8 4 (.leaf [1,3,9] [7,8,4,5,0] 1 0) (.split 8 5 l35 (.split 8 6 (.leaf [1,3,9] [7,8,6,0] 1 0) (.split 8 7 l36 (.split 8 9 l77 (.split 8 10 l37 (.split 8 11 (.leaf [1,3,9] [7,8,11,5,0] 1 0) (.split 8 12 (.leaf [1,3,9] [7,8,12,0] 1 0) (.dead 8)))))))))))
noncomputable def d729 : Cert := (.split 2 0 l5 (.split 2 1 d720 (.split 2 4 (.leaf [1,3,9] [7,8,2,4,5,0] 1 0) (.split 2 5 l6 (.split 2 6 (.leaf [1,3,9] [7,8,2,6,0] 1 0) (.split 2 7 l7 (.split 2 8 l8 (.split 2 10 l9 (.split 2 11 (.leaf [1,3,9] [7,8,2,11,5,0] 1 0) (.split 2 12 (.leaf [1,3,9] [7,8,2,12,0] 1 0) (.dead 2)))))))))))
noncomputable def d732 : Cert := (.split 3 0 l177 (.split 3 1 l10 (.split 3 2 d504 (.split 3 5 l178 (.split 3 6 l11 (.split 3 7 d697 (.split 3 8 d708 (.split 3 9 d729 (.split 3 11 l12 (.split 3 12 l13 (.dead 3)))))))))))
noncomputable def d743 : Cert := (.split 7 0 l29 (.split 7 2 l144 (.split 7 3 l30 (.split 7 4 l145 (.split 7 5 l31 (.split 7 6 l146 (.split 7 9 l147 (.split 7 10 l32 (.split 7 11 l148 (.split 7 12 l149 (.dead 7)))))))))))
noncomputable def d755 : Cert := (.split 3 0 l177 (.split 3 1 l10 (.split 3 2 l167 (.split 3 5 l178 (.split 3 6 l11 (.split 3 7 l169 (.split 3 8 l170 (.split 3 9 l171 (.split 3 11 l12 (.split 3 12 l13 (.dead 3)))))))))))
noncomputable def d758 : Cert := (.split 1 0 (.leaf [1,0] [7,8,2,3,10,5,6,12] 0 4) (.split 1 4 l0 (.split 1 5 (.leaf [1,5,0] [7,8,2,3,4,11,6,12,10] 0 4) (.split 1 6 l1 (.split 1 7 d732 (.split 1 8 d743 (.split 1 9 l2 (.split 1 10 d755 (.split 1 11 l3 (.split 1 12 l4 (.dead 1)))))))))))
noncomputable def d760 : Cert := (.split 12 2 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 2) (.split 12 3 d231 (.split 12 4 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 4) (.split 12 5 d483 (.split 12 6 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 6) (.split 12 7 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 0) (.split 12 8 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 1) (.split 12 9 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 3) (.split 12 10 d758 (.split 12 11 (.leaf [1,3,10,5,0] [7,8,2,9,4,11,6,12] 0 5) (.dead 12)))))))))))
noncomputable def cert : Cert := d760

set_option maxRecDepth 100000 in
theorem ok : chkTop 13 NN 1 7 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30316_aux

theorem PEqualNP.Outside.L_lib_30316 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30316_aux.sound 13 PEqualNP.Outside.L_lib_30316_aux.NN 1 7 PEqualNP.Outside.L_lib_30316_aux.arcs PEqualNP.Outside.L_lib_30316_aux.cert (by decide) PEqualNP.Outside.L_lib_30316_aux.ok
