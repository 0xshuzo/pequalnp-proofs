import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30778_aux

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

def NN : List (List ℕ) := [[1, 9], [2, 10], [3, 11], [4, 12], [5, 13], [6, 14], [7, 15], [8, 16], [0, 9], [1, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 15], [7, 16], [0, 8]]

def arcs : List ℕ := [1,9,34,42,67,75,100,108,133,141,166,174,199,207,232,240,256,265,289,298,322,331,355,364,388,397,421,430,454,463,487,496,512,520]

noncomputable def l7 : Cert := (.leaf [0,1] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l8 : Cert := (.leaf [0,1,11,12,13,14,15,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l9 : Cert := (.leaf [0,1,12,13,14,15,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l10 : Cert := (.leaf [0,1,13,14,15,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l11 : Cert := (.leaf [0,1,14,15,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l12 : Cert := (.leaf [0,1,15,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l13 : Cert := (.leaf [0,1,16] [4,5,6,7,8,9,10,2,3] 0 0)
noncomputable def l14 : Cert := (.leaf [0,1,2] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l15 : Cert := (.leaf [0,1,2] [4,5,6,7,8,9,10,11,3] 1 0)
noncomputable def l16 : Cert := (.leaf [0,1,2,12,13,14,15,16] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l17 : Cert := (.leaf [0,1,2,13,14,15,16] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l18 : Cert := (.leaf [0,1,2,14,15,16] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l19 : Cert := (.leaf [0,1,2,15,16] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l20 : Cert := (.leaf [0,1,2,16] [4,5,6,7,8,9,10,11,3] 0 0)
noncomputable def l21 : Cert := (.leaf [0,1,2,3] [4,5,6,7,8,9,10,11,12] 0 0)
noncomputable def l22 : Cert := (.leaf [0,1,2,3] [4,5,6,7,8,9,10,11,12] 1 0)
noncomputable def l23 : Cert := (.leaf [0,1,2,3] [4,5,6,7,8,9,10,11,12] 2 0)
noncomputable def l24 : Cert := (.leaf [0,1,2,3,13,14,15,16] [4,5,6,7,8,9,10,11,12] 0 0)
noncomputable def l25 : Cert := (.leaf [0,1,2,3,14,15,16] [4,5,6,7,8,9,10,11,12] 0 0)
noncomputable def l26 : Cert := (.leaf [0,1,2,3,15,16] [4,5,6,7,8,9,10,11,12] 0 0)
noncomputable def l27 : Cert := (.leaf [0,1,2,3,16] [4,5,6,7,8,9,10,11,12] 0 0)
noncomputable def l28 : Cert := (.leaf [0,9,10,11,12,13,14,15,16] [4,1,2,3] 0 0)
noncomputable def l29 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,2,3] 0 0)
noncomputable def l30 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,3] 0 0)
noncomputable def l31 : Cert := (.leaf [0,9,10,11,12,13,14,15,16] [4,5,1,2,3] 0 0)
noncomputable def l32 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,5,2,3] 0 0)
noncomputable def l33 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,3] 0 0)
noncomputable def l34 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5] 0 0)
noncomputable def l35 : Cert := (.leaf [0,9,10,11,12,13,14,15,16] [4,5,6,1,2,3] 0 0)
noncomputable def l36 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,5,6,2,3] 0 0)
noncomputable def l37 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,6,3] 0 0)
noncomputable def l38 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6] 0 0)
noncomputable def l39 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6] 0 1)
noncomputable def l40 : Cert := (.leaf [0,9,10,11,12,13,14,15,16] [4,5,6,7,1,2,3] 0 0)
noncomputable def l41 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,5,6,7,2,3] 0 0)
noncomputable def l42 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,6,7,3] 0 0)
noncomputable def l43 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7] 0 0)
noncomputable def l44 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7] 0 1)
noncomputable def l45 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7] 0 2)
noncomputable def l46 : Cert := (.leaf [0,9,10,11,12,13,14,15,16] [4,5,6,7,8,1,2,3] 0 0)
noncomputable def l47 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,5,6,7,8,2,3] 0 0)
noncomputable def l48 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,6,7,8,3] 0 0)
noncomputable def l49 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8] 0 0)
noncomputable def l50 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8] 0 1)
noncomputable def l51 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8] 0 2)
noncomputable def l52 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8] 0 3)
noncomputable def l53 : Cert := (.leaf [0,1,10,11,12,13,14,15,16] [4,5,6,7,8,9,2,3] 0 0)
noncomputable def l54 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,6,7,8,9,3] 0 0)
noncomputable def l55 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9] 0 0)
noncomputable def l56 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9] 0 1)
noncomputable def l57 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9] 0 2)
noncomputable def l58 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9] 0 3)
noncomputable def l59 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9] 0 4)
noncomputable def l60 : Cert := (.leaf [0,1,2,11,12,13,14,15,16] [4,5,6,7,8,9,10,3] 0 0)
noncomputable def l61 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 0)
noncomputable def l62 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 1)
noncomputable def l63 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 2)
noncomputable def l64 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 3)
noncomputable def l65 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 4)
noncomputable def l66 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10] 0 5)
noncomputable def l67 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 0)
noncomputable def l68 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 1)
noncomputable def l69 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 2)
noncomputable def l70 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 3)
noncomputable def l71 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 4)
noncomputable def l72 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 5)
noncomputable def l73 : Cert := (.leaf [0,1,2,3,12,13,14,15,16] [4,5,6,7,8,9,10,11] 0 6)
noncomputable def l114 : Cert := (.leaf [0,1,2,3,5] [4,13,14,6,7,8,9,10,11,12] 0 0)
noncomputable def l117 : Cert := (.leaf [0,1,2,3,5,6] [4,13,14,15,7,8,9,10,11,12] 0 0)
noncomputable def l120 : Cert := (.leaf [0,9,10,2,3,5,6,7,8] [4,13,1] 0 0)
noncomputable def l121 : Cert := (.leaf [0,1,10,11,3,5,6,7,8] [4,13,2] 0 0)
noncomputable def l122 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13] 0 0)
noncomputable def l123 : Cert := (.leaf [0,1,2,3,5,14,15,16] [4,13,6,7,8,9,10,11,12] 0 0)
noncomputable def l124 : Cert := (.leaf [0,1,2,3,5,6,15,16] [4,13,7,8,9,10,11,12] 0 0)
noncomputable def l125 : Cert := (.leaf [0,1,2,3,5,6,7,16] [4,13,8,9,10,11,12] 0 0)
noncomputable def l126 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,9,10,11,12] 0 0)
noncomputable def l127 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,10,11,12] 0 0)
noncomputable def l128 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,11,12] 0 0)
noncomputable def l129 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,12] 0 0)
noncomputable def l130 : Cert := (.leaf [0,9,10,2,3,5,6,7,8] [4,13,14,1] 0 0)
noncomputable def l131 : Cert := (.leaf [0,1,10,11,3,5,6,7,8] [4,13,14,2] 0 0)
noncomputable def l132 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14] 0 0)
noncomputable def l133 : Cert := (.leaf [0,1,2,3,5,6,15,16] [4,13,14,7,8,9,10,11,12] 0 0)
noncomputable def l134 : Cert := (.leaf [0,1,2,3,5,6,7,16] [4,13,14,8,9,10,11,12] 0 0)
noncomputable def l135 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,9,10,11,12] 0 0)
noncomputable def l136 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,10,11,12] 0 0)
noncomputable def l137 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,11,12] 0 0)
noncomputable def l138 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,12] 0 0)
noncomputable def l139 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14] 0 1)
noncomputable def l140 : Cert := (.leaf [0,9,10,2,3,5,6,7,8] [4,13,14,15,1] 0 0)
noncomputable def l141 : Cert := (.leaf [0,1,10,11,3,5,6,7,8] [4,13,14,15,2] 0 0)
noncomputable def l142 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15] 0 0)
noncomputable def l143 : Cert := (.leaf [0,1,2,3,5,6,7,16] [4,13,14,15,8,9,10,11,12] 0 0)
noncomputable def l144 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,9,10,11,12] 0 0)
noncomputable def l145 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,10,11,12] 0 0)
noncomputable def l146 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,11,12] 0 0)
noncomputable def l147 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,12] 0 0)
noncomputable def l148 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15] 0 1)
noncomputable def l149 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15] 0 2)
noncomputable def l150 : Cert := (.leaf [0,9,10,2,3,5,6,7,8] [4,13,14,15,16,1] 0 0)
noncomputable def l151 : Cert := (.leaf [0,1,10,11,3,5,6,7,8] [4,13,14,15,16,2] 0 0)
noncomputable def l152 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16] 0 0)
noncomputable def l153 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16,9,10,11,12] 0 0)
noncomputable def l154 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16,10,11,12] 0 0)
noncomputable def l155 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16,11,12] 0 0)
noncomputable def l156 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16,12] 0 0)
noncomputable def l157 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l158 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16] 0 2)
noncomputable def l159 : Cert := (.leaf [0,1,2,3,5,6,7,8] [4,13,14,15,16] 0 3)
noncomputable def l176 : Cert := (.leaf [0,1,2,3,12,13] [4,5,14] 0 1)
noncomputable def l180 : Cert := (.leaf [0,1,2,11,12,13] [4,5,6,7,16,3] 0 0)
noncomputable def l181 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 0 1)
noncomputable def l182 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 0 2)
noncomputable def l183 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 0 3)
noncomputable def l202 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,14] 3 2)
noncomputable def l215 : Cert := (.leaf [0,1,2,11,12,14,15,16] [4,13,3] 0 0)
noncomputable def l228 : Cert := (.leaf [0,1,2,11,13,14,15,16] [4,5,6,7,8,9,12] 0 0)
noncomputable def l229 : Cert := (.leaf [0,1,2,11,13,14,15,16] [4,5,6,7,8,9,10,12] 0 0)
noncomputable def l230 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,10,11,13] 3 1)
noncomputable def l239 : Cert := (.leaf [0,1,2,3,5,14] [4,13,15,7,8,9,10,11,12] 4 0)
noncomputable def l275 : Cert := (.leaf [0,1,2,3,12,13,14] [4,5,6,15] 0 2)
noncomputable def l276 : Cert := (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 0 1)
noncomputable def l277 : Cert := (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 0 2)
noncomputable def l278 : Cert := (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 0 3)
noncomputable def l349 : Cert := (.leaf [0,1,2,3,6] [4,5,14,15,7,8,9,10,11,12] 0 0)
noncomputable def l361 : Cert := (.leaf [0,9,10,2,3,6,7,8] [4,5,14,1] 0 0)
noncomputable def l362 : Cert := (.leaf [0,1,10,11,3,6,7,8] [4,5,14,2] 0 0)
noncomputable def l363 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14] 0 0)
noncomputable def l364 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14] 0 1)
noncomputable def l365 : Cert := (.leaf [0,1,2,3,6,15,16] [4,5,14,7,8,9,10,11,12] 0 0)
noncomputable def l366 : Cert := (.leaf [0,1,2,3,6,7,16] [4,5,14,8,9,10,11,12] 0 0)
noncomputable def l367 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,9,10,11,12] 0 0)
noncomputable def l368 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,10,11,12] 0 0)
noncomputable def l369 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,11,12] 0 0)
noncomputable def l370 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,12] 0 0)
noncomputable def l371 : Cert := (.leaf [0,1,2,3,6,7,8] [4,13,14] 0 1)
noncomputable def l372 : Cert := (.leaf [0,9,10,2,3,6,7,8] [4,5,14,15,1] 0 0)
noncomputable def l373 : Cert := (.leaf [0,1,10,11,3,6,7,8] [4,5,14,15,2] 0 0)
noncomputable def l374 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15] 0 0)
noncomputable def l375 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15] 0 1)
noncomputable def l376 : Cert := (.leaf [0,1,2,3,6,7,16] [4,5,14,15,8,9,10,11,12] 0 0)
noncomputable def l377 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,9,10,11,12] 0 0)
noncomputable def l378 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,10,11,12] 0 0)
noncomputable def l379 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,11,12] 0 0)
noncomputable def l380 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,12] 0 0)
noncomputable def l381 : Cert := (.leaf [0,1,2,3,6,7,8] [4,13,14,15] 0 1)
noncomputable def l382 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15] 0 2)
noncomputable def l383 : Cert := (.leaf [0,9,10,2,3,6,7,8] [4,5,14,15,16,1] 0 0)
noncomputable def l384 : Cert := (.leaf [0,1,10,11,3,6,7,8] [4,5,14,15,16,2] 0 0)
noncomputable def l385 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16] 0 0)
noncomputable def l386 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16] 0 1)
noncomputable def l387 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16,9,10,11,12] 0 0)
noncomputable def l388 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16,10,11,12] 0 0)
noncomputable def l389 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16,11,12] 0 0)
noncomputable def l390 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16,12] 0 0)
noncomputable def l391 : Cert := (.leaf [0,1,2,3,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l392 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16] 0 2)
noncomputable def l393 : Cert := (.leaf [0,1,2,3,6,7,8] [4,5,14,15,16] 0 3)
noncomputable def l395 : Cert := (.leaf [0,1,2,11,12,13,14] [4,5,6,7,16,3] 0 0)
noncomputable def l409 : Cert := (.leaf [0,1,2,11,15,16] [4,5,14,3] 0 0)
noncomputable def l421 : Cert := (.leaf [0,1,2,11,12,15,16] [4,5,14,3] 0 0)
noncomputable def l424 : Cert := (.leaf [0,1,2,11,12,13,15,16] [4,5,14,3] 0 0)
noncomputable def l434 : Cert := (.leaf [0,1,2,3,6,15] [4,5,14,16,8,9,10,11,12] 4 0)
noncomputable def l447 : Cert := (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,16] 0 2)
noncomputable def l448 : Cert := (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,16] 0 3)
noncomputable def l516 : Cert := (.leaf [0,9,10,2,3,7,8] [4,5,6,15,1] 0 0)
noncomputable def l517 : Cert := (.leaf [0,1,10,11,3,7,8] [4,5,6,15,2] 0 0)
noncomputable def l518 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15] 0 0)
noncomputable def l519 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15] 0 1)
noncomputable def l520 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15] 0 2)
noncomputable def l521 : Cert := (.leaf [0,1,2,3,7,16] [4,5,6,15,8,9,10,11,12] 0 0)
noncomputable def l522 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,9,10,11,12] 0 0)
noncomputable def l523 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,10,11,12] 0 0)
noncomputable def l524 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,11,12] 0 0)
noncomputable def l525 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,12] 0 0)
noncomputable def l526 : Cert := (.leaf [0,1,2,3,7,8] [4,13,14,15] 0 1)
noncomputable def l527 : Cert := (.leaf [0,1,2,3,7,8] [4,5,14,15] 0 2)
noncomputable def l528 : Cert := (.leaf [0,9,10,2,3,7,8] [4,5,6,15,16,1] 0 0)
noncomputable def l529 : Cert := (.leaf [0,1,10,11,3,7,8] [4,5,6,15,16,2] 0 0)
noncomputable def l530 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16] 0 0)
noncomputable def l531 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16] 0 1)
noncomputable def l532 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16] 0 2)
noncomputable def l533 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16,9,10,11,12] 0 0)
noncomputable def l534 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16,10,11,12] 0 0)
noncomputable def l535 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16,11,12] 0 0)
noncomputable def l536 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16,12] 0 0)
noncomputable def l537 : Cert := (.leaf [0,1,2,3,7,8] [4,13,14,15,16] 0 1)
noncomputable def l538 : Cert := (.leaf [0,1,2,3,7,8] [4,5,14,15,16] 0 2)
noncomputable def l539 : Cert := (.leaf [0,1,2,3,7,8] [4,5,6,15,16] 0 3)
noncomputable def l540 : Cert := (.leaf [0,1,2,11,12,13,14,15] [4,5,6,7,16,3] 0 0)
noncomputable def l550 : Cert := (.leaf [0,1,2,11,16] [4,5,6,15,3] 0 0)
noncomputable def l561 : Cert := (.leaf [0,1,2,11,12,16] [4,5,6,15,3] 0 0)
noncomputable def l564 : Cert := (.leaf [0,1,2,11,12,13,16] [4,5,6,15,3] 0 0)
noncomputable def l566 : Cert := (.leaf [0,1,2,11,12,13,14,16] [4,5,6,15,3] 0 0)
noncomputable def l791 : Cert := (.leaf [0,9] [4,5,6,7,8,10,2] 0 0)
noncomputable def l863 : Cert := (.leaf [0,9,10,2,5,6,7,8] [4,13,1] 0 0)
noncomputable def l864 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,3] 0 0)
noncomputable def l865 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13] 0 0)
noncomputable def l866 : Cert := (.leaf [0,1,2,5,14,15,16] [4,13,6,7,8,9,10,11,3] 0 0)
noncomputable def l867 : Cert := (.leaf [0,1,2,5,6,15,16] [4,13,7,8,9,10,11,3] 0 0)
noncomputable def l868 : Cert := (.leaf [0,1,2,5,6,7,16] [4,13,8,9,10,11,3] 0 0)
noncomputable def l869 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,9,10,11,3] 0 0)
noncomputable def l870 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,10,11,3] 0 0)
noncomputable def l871 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,11,3] 0 0)
noncomputable def l872 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,12] 0 0)
noncomputable def l873 : Cert := (.leaf [0,9,10,2,5,6,7,8] [4,13,14,1] 0 0)
noncomputable def l874 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,3] 0 0)
noncomputable def l875 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14] 0 0)
noncomputable def l876 : Cert := (.leaf [0,1,2,5,6,15,16] [4,13,14,7,8,9,10,11,3] 0 0)
noncomputable def l877 : Cert := (.leaf [0,1,2,5,6,7,16] [4,13,14,8,9,10,11,3] 0 0)
noncomputable def l878 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,9,10,11,3] 0 0)
noncomputable def l879 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,10,11,3] 0 0)
noncomputable def l880 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,11,3] 0 0)
noncomputable def l881 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,12] 0 0)
noncomputable def l882 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14] 0 1)
noncomputable def l883 : Cert := (.leaf [0,9,10,2,5,6,7,8] [4,13,14,15,1] 0 0)
noncomputable def l884 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,3] 0 0)
noncomputable def l885 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15] 0 0)
noncomputable def l886 : Cert := (.leaf [0,1,2,5,6,7,16] [4,13,14,15,8,9,10,11,3] 0 0)
noncomputable def l887 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,9,10,11,3] 0 0)
noncomputable def l888 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,10,11,3] 0 0)
noncomputable def l889 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,11,3] 0 0)
noncomputable def l890 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,12] 0 0)
noncomputable def l891 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15] 0 1)
noncomputable def l892 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15] 0 2)
noncomputable def l893 : Cert := (.leaf [0,9,10,2,5,6,7,8] [4,13,14,15,16,1] 0 0)
noncomputable def l894 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16,3] 0 0)
noncomputable def l895 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16] 0 0)
noncomputable def l896 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16,9,10,11,3] 0 0)
noncomputable def l897 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16,10,11,3] 0 0)
noncomputable def l898 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16,11,3] 0 0)
noncomputable def l899 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16,12] 0 0)
noncomputable def l900 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l901 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16] 0 2)
noncomputable def l902 : Cert := (.leaf [0,1,2,5,6,7,8] [4,13,14,15,16] 0 3)
noncomputable def l918 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,14] 2 2)
noncomputable def l923 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,14] 2 2)
noncomputable def l935 : Cert := (.leaf [0,1,10,11,12,14,15,16] [4,13,2,3] 0 0)
noncomputable def l960 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,13] 2 1)
noncomputable def l961 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,10,13] 2 1)
noncomputable def l962 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,10,11,13] 2 1)
noncomputable def l967 : Cert := (.leaf [0,1,10,12,13,14,15,16] [4,5,6,7,8,9,11,3] 0 0)
noncomputable def l968 : Cert := (.leaf [0,1,2,11] [4,5,6,7,8,9,10,12] 2 0)
noncomputable def l973 : Cert := (.leaf [0,1,2,5,14] [4,13,15,7,8,9,10,11,3] 3 0)
noncomputable def l991 : Cert := (.leaf [0,1,10,11,12,13,5,6,7,8] [4,14,15,16,2,3] 0 0)
noncomputable def l1009 : Cert := (.leaf [0,1,10,11,12,13,5,6,7,8] [4,15,16,2,3] 0 0)
noncomputable def l1026 : Cert := (.leaf [0,1,10,11,12,13,5,6,7,8] [4,16,2,3] 0 0)
noncomputable def l1052 : Cert := (.leaf [0,9,10,2,6,7,8] [4,5,14,1] 0 0)
noncomputable def l1053 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,3] 0 0)
noncomputable def l1054 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14] 0 0)
noncomputable def l1055 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14] 0 1)
noncomputable def l1056 : Cert := (.leaf [0,1,2,6,15,16] [4,5,14,7,8,9,10,11,3] 0 0)
noncomputable def l1057 : Cert := (.leaf [0,1,2,6,7,16] [4,5,14,8,9,10,11,3] 0 0)
noncomputable def l1058 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,9,10,11,3] 0 0)
noncomputable def l1059 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,10,11,3] 0 0)
noncomputable def l1060 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,11,3] 0 0)
noncomputable def l1061 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,12] 0 0)
noncomputable def l1062 : Cert := (.leaf [0,1,2,6,7,8] [4,13,14] 0 1)
noncomputable def l1063 : Cert := (.leaf [0,9,10,2,6,7,8] [4,5,14,15,1] 0 0)
noncomputable def l1064 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,3] 0 0)
noncomputable def l1065 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15] 0 0)
noncomputable def l1066 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15] 0 1)
noncomputable def l1067 : Cert := (.leaf [0,1,2,6,7,16] [4,5,14,15,8,9,10,11,3] 0 0)
noncomputable def l1068 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,9,10,11,3] 0 0)
noncomputable def l1069 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,10,11,3] 0 0)
noncomputable def l1070 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,11,3] 0 0)
noncomputable def l1071 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,12] 0 0)
noncomputable def l1072 : Cert := (.leaf [0,1,2,6,7,8] [4,13,14,15] 0 1)
noncomputable def l1073 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15] 0 2)
noncomputable def l1074 : Cert := (.leaf [0,9,10,2,6,7,8] [4,5,14,15,16,1] 0 0)
noncomputable def l1075 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16,3] 0 0)
noncomputable def l1076 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16] 0 0)
noncomputable def l1077 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16] 0 1)
noncomputable def l1078 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16,9,10,11,3] 0 0)
noncomputable def l1079 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16,10,11,3] 0 0)
noncomputable def l1080 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16,11,3] 0 0)
noncomputable def l1081 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16,12] 0 0)
noncomputable def l1082 : Cert := (.leaf [0,1,2,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l1083 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16] 0 2)
noncomputable def l1084 : Cert := (.leaf [0,1,2,6,7,8] [4,5,14,15,16] 0 3)
noncomputable def l1095 : Cert := (.leaf [0,1,10,15,16] [4,5,14,2,3] 0 0)
noncomputable def l1099 : Cert := (.leaf [0,1,10,11,15,16] [4,5,14,2,3] 0 0)
noncomputable def l1110 : Cert := (.leaf [0,1,10,11,12,15,16] [4,5,14,2,3] 0 0)
noncomputable def l1114 : Cert := (.leaf [0,1,10,11,12,13,15,16] [4,5,14,2,3] 0 0)
noncomputable def l1136 : Cert := (.leaf [0,1,2,6,15] [4,5,14,16,8,9,10,11,3] 3 0)
noncomputable def l1144 : Cert := (.leaf [0,1,10,11,12,13,14,6,7,8] [4,5,15,16,2,3] 0 0)
noncomputable def l1159 : Cert := (.leaf [0,1,10,11,12,13,14,6,7,8] [4,5,16,2,3] 0 0)
noncomputable def l1197 : Cert := (.leaf [0,9,10,2,7,8] [4,5,6,15,1] 0 0)
noncomputable def l1198 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,3] 0 0)
noncomputable def l1199 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15] 0 0)
noncomputable def l1200 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15] 0 1)
noncomputable def l1201 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15] 0 2)
noncomputable def l1202 : Cert := (.leaf [0,1,2,7,16] [4,5,6,15,8,9,10,11,3] 0 0)
noncomputable def l1203 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,9,10,11,3] 0 0)
noncomputable def l1204 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,10,11,3] 0 0)
noncomputable def l1205 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,11,3] 0 0)
noncomputable def l1206 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,12] 0 0)
noncomputable def l1207 : Cert := (.leaf [0,1,2,7,8] [4,13,14,15] 0 1)
noncomputable def l1208 : Cert := (.leaf [0,1,2,7,8] [4,5,14,15] 0 2)
noncomputable def l1209 : Cert := (.leaf [0,9,10,2,7,8] [4,5,6,15,16,1] 0 0)
noncomputable def l1210 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16,3] 0 0)
noncomputable def l1211 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16] 0 0)
noncomputable def l1212 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16] 0 1)
noncomputable def l1213 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16] 0 2)
noncomputable def l1214 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16,9,10,11,3] 0 0)
noncomputable def l1215 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16,10,11,3] 0 0)
noncomputable def l1216 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16,11,3] 0 0)
noncomputable def l1217 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16,12] 0 0)
noncomputable def l1218 : Cert := (.leaf [0,1,2,7,8] [4,13,14,15,16] 0 1)
noncomputable def l1219 : Cert := (.leaf [0,1,2,7,8] [4,5,14,15,16] 0 2)
noncomputable def l1220 : Cert := (.leaf [0,1,2,7,8] [4,5,6,15,16] 0 3)
noncomputable def l1227 : Cert := (.leaf [0,1,10,16] [4,5,6,15,2,3] 0 0)
noncomputable def l1230 : Cert := (.leaf [0,1,10,11,16] [4,5,6,15,2,3] 0 0)
noncomputable def l1240 : Cert := (.leaf [0,1,10,11,12,16] [4,5,6,15,2,3] 0 0)
noncomputable def l1244 : Cert := (.leaf [0,1,10,11,12,13,16] [4,5,6,15,2,3] 0 0)
noncomputable def l1247 : Cert := (.leaf [0,1,10,11,12,13,14,16] [4,5,6,15,2,3] 0 0)
noncomputable def l1248 : Cert := (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,16] 2 3)
noncomputable def l1265 : Cert := (.leaf [0,1,10,11,12,13,14,15,7,8] [4,5,6,16,2,3] 0 0)
noncomputable def l1266 : Cert := (.leaf [0,1,2,8] [4,9,10,11,3] 0 0)
noncomputable def l1267 : Cert := (.leaf [0,1,2,8] [4,10,11,3] 0 0)
noncomputable def l1268 : Cert := (.leaf [0,1,2,8] [4,11,3] 0 0)
noncomputable def l1269 : Cert := (.leaf [0,1,2,8] [4,12] 0 0)
noncomputable def l1270 : Cert := (.leaf [0,1,2,8] [4,5,9,10,11,3] 0 0)
noncomputable def l1271 : Cert := (.leaf [0,1,2,8] [4,5,10,11,3] 0 0)
noncomputable def l1272 : Cert := (.leaf [0,1,2,8] [4,5,11,3] 0 0)
noncomputable def l1273 : Cert := (.leaf [0,1,2,8] [4,5,12] 0 0)
noncomputable def l1274 : Cert := (.leaf [0,1,2,8] [4,5,13] 0 1)
noncomputable def l1329 : Cert := (.leaf [0,1,10] [4,5,6,7,16,2,3] 0 0)
noncomputable def l1330 : Cert := (.leaf [0,1,10] [4,5,6,7,16,2,3] 1 0)
noncomputable def l1331 : Cert := (.leaf [0,1,10,11] [4,5,6,7,16,2,3] 0 0)
noncomputable def l1332 : Cert := (.leaf [0,1,10,11] [4,5,6,7,16,2,3] 1 0)
noncomputable def l1333 : Cert := (.leaf [0,1,10,11,12] [4,5,6,7,16,2,3] 0 0)
noncomputable def l1334 : Cert := (.leaf [0,1,10,11,12] [4,5,6,7,16,2,3] 1 0)
noncomputable def l1335 : Cert := (.leaf [0,1,10,11,12,5,6,7] [4,13,14,15,16,2,3] 0 0)
noncomputable def l1336 : Cert := (.leaf [0,1,10,11,12,6,7] [4,5,14,15,16,2,3] 0 0)
noncomputable def l1337 : Cert := (.leaf [0,1,10,11,12,7] [4,5,6,15,16,2,3] 0 0)
noncomputable def l1338 : Cert := (.leaf [0,1,10,11,12,8] [4,5,6,7,16,2,3] 0 0)
noncomputable def l1339 : Cert := (.leaf [0,9,10,11,12] [4,5,6,7,16,2,3] 1 0)
noncomputable def l1340 : Cert := (.leaf [0,1,10,11,12] [4,5,6,7,16,2,3] 2 0)
noncomputable def l1341 : Cert := (.leaf [0,1,10,11,12] [4,5,6,7,16,2,3] 3 0)
noncomputable def l1351 : Cert := (.leaf [0,1,10,11,12,13,5,6] [4,7,16,2,3] 0 0)
noncomputable def l1353 : Cert := (.leaf [0,1,10,11,12,13,5] [4,6,15,2,3] 0 0)
noncomputable def l1356 : Cert := (.leaf [0,1,10,13,14,15,16] [4,5,6,7,8,9,11,3] 0 0)
noncomputable def l1359 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,10,13] 3 1)
noncomputable def l1360 : Cert := (.leaf [0,1,10,11,12,13,5,8] [4,6,15,2,3] 0 0)
noncomputable def l1361 : Cert := (.leaf [0,1,10,11,12,13,5,6,8] [4,7,16,2,3] 0 0)
noncomputable def l1496 : Cert := (.leaf [0,1,5,6,7,8] [4,13,2,3] 0 0)
noncomputable def l1497 : Cert := (.leaf [0,1,5,6,7,8] [4,13,3] 0 0)
noncomputable def l1498 : Cert := (.leaf [0,1,5,6,7,8] [4,13] 0 0)
noncomputable def l1499 : Cert := (.leaf [0,1,5,14,15,16] [4,13,6,7,8,9,10,2,3] 0 0)
noncomputable def l1500 : Cert := (.leaf [0,1,5,6,15,16] [4,13,7,8,9,10,2,3] 0 0)
noncomputable def l1501 : Cert := (.leaf [0,1,5,6,7,16] [4,13,8,9,10,2,3] 0 0)
noncomputable def l1502 : Cert := (.leaf [0,1,5,6,7,8] [4,13,9,10,2,3] 0 0)
noncomputable def l1503 : Cert := (.leaf [0,1,5,6,7,8] [4,13,10,2,3] 0 0)
noncomputable def l1504 : Cert := (.leaf [0,1,5,6,7,8] [4,13,11,3] 0 0)
noncomputable def l1505 : Cert := (.leaf [0,1,5,6,7,8] [4,13,12] 0 0)
noncomputable def l1506 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,2,3] 0 0)
noncomputable def l1507 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,3] 0 0)
noncomputable def l1508 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14] 0 0)
noncomputable def l1509 : Cert := (.leaf [0,1,5,6,15,16] [4,13,14,7,8,9,10,2,3] 0 0)
noncomputable def l1510 : Cert := (.leaf [0,1,5,6,7,16] [4,13,14,8,9,10,2,3] 0 0)
noncomputable def l1511 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,9,10,2,3] 0 0)
noncomputable def l1512 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,10,2,3] 0 0)
noncomputable def l1513 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,11,3] 0 0)
noncomputable def l1514 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,12] 0 0)
noncomputable def l1515 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14] 0 1)
noncomputable def l1516 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,2,3] 0 0)
noncomputable def l1517 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,3] 0 0)
noncomputable def l1518 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15] 0 0)
noncomputable def l1519 : Cert := (.leaf [0,1,5,6,7,16] [4,13,14,15,8,9,10,2,3] 0 0)
noncomputable def l1520 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,9,10,2,3] 0 0)
noncomputable def l1521 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,10,2,3] 0 0)
noncomputable def l1522 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,11,3] 0 0)
noncomputable def l1523 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,12] 0 0)
noncomputable def l1524 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15] 0 1)
noncomputable def l1525 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15] 0 2)
noncomputable def l1526 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,2,3] 0 0)
noncomputable def l1527 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,3] 0 0)
noncomputable def l1528 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16] 0 0)
noncomputable def l1529 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,9,10,2,3] 0 0)
noncomputable def l1530 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,10,2,3] 0 0)
noncomputable def l1531 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,11,3] 0 0)
noncomputable def l1532 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16,12] 0 0)
noncomputable def l1533 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l1534 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16] 0 2)
noncomputable def l1535 : Cert := (.leaf [0,1,5,6,7,8] [4,13,14,15,16] 0 3)
noncomputable def l1542 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,14] 1 2)
noncomputable def l1546 : Cert := (.leaf [0,9,14,15,16] [4,13,1,2,3] 0 0)
noncomputable def l1550 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,14] 1 2)
noncomputable def l1554 : Cert := (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,14] 1 2)
noncomputable def l1565 : Cert := (.leaf [0,9,10,11,12,14,15,16] [4,13,1,2,3] 0 0)
noncomputable def l1600 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,13] 1 1)
noncomputable def l1601 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,13] 1 1)
noncomputable def l1603 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,10,11,13] 1 1)
noncomputable def l1605 : Cert := (.leaf [0,1,2,11] [4,5,6,7,8,12] 1 0)
noncomputable def l1606 : Cert := (.leaf [0,1,2,11] [4,5,6,7,8,9,12] 1 0)
noncomputable def l1616 : Cert := (.leaf [0,1,5,14] [4,13,15,7,8,9,10,2,3] 2 0)
noncomputable def l1637 : Cert := (.leaf [0,9,10,11,12,13,5,6,7,8] [4,14,15,16,1,2,3] 0 0)
noncomputable def l1658 : Cert := (.leaf [0,9,10,11,12,13,5,6,7,8] [4,15,16,1,2,3] 0 0)
noncomputable def l1678 : Cert := (.leaf [0,9,10,11,12,13,5,6,7,8] [4,16,1,2,3] 0 0)
noncomputable def l1704 : Cert := (.leaf [0,1,6,7,8] [4,5,14,2,3] 0 0)
noncomputable def l1705 : Cert := (.leaf [0,1,6,7,8] [4,5,14,3] 0 0)
noncomputable def l1706 : Cert := (.leaf [0,1,6,7,8] [4,5,14] 0 0)
noncomputable def l1707 : Cert := (.leaf [0,1,6,7,8] [4,5,14] 0 1)
noncomputable def l1708 : Cert := (.leaf [0,1,6,15,16] [4,5,14,7,8,9,10,2,3] 0 0)
noncomputable def l1709 : Cert := (.leaf [0,1,6,7,16] [4,5,14,8,9,10,2,3] 0 0)
noncomputable def l1710 : Cert := (.leaf [0,1,6,7,8] [4,5,14,9,10,2,3] 0 0)
noncomputable def l1711 : Cert := (.leaf [0,1,6,7,8] [4,5,14,10,2,3] 0 0)
noncomputable def l1712 : Cert := (.leaf [0,1,6,7,8] [4,5,14,11,3] 0 0)
noncomputable def l1713 : Cert := (.leaf [0,1,6,7,8] [4,5,14,12] 0 0)
noncomputable def l1714 : Cert := (.leaf [0,1,6,7,8] [4,13,14] 0 1)
noncomputable def l1715 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,2,3] 0 0)
noncomputable def l1716 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,3] 0 0)
noncomputable def l1717 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15] 0 0)
noncomputable def l1718 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15] 0 1)
noncomputable def l1719 : Cert := (.leaf [0,1,6,7,16] [4,5,14,15,8,9,10,2,3] 0 0)
noncomputable def l1720 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,9,10,2,3] 0 0)
noncomputable def l1721 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,10,2,3] 0 0)
noncomputable def l1722 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,11,3] 0 0)
noncomputable def l1723 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,12] 0 0)
noncomputable def l1724 : Cert := (.leaf [0,1,6,7,8] [4,13,14,15] 0 1)
noncomputable def l1725 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15] 0 2)
noncomputable def l1726 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,2,3] 0 0)
noncomputable def l1727 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,3] 0 0)
noncomputable def l1728 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16] 0 0)
noncomputable def l1729 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16] 0 1)
noncomputable def l1730 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,9,10,2,3] 0 0)
noncomputable def l1731 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,10,2,3] 0 0)
noncomputable def l1732 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,11,3] 0 0)
noncomputable def l1733 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16,12] 0 0)
noncomputable def l1734 : Cert := (.leaf [0,1,6,7,8] [4,13,14,15,16] 0 1)
noncomputable def l1735 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16] 0 2)
noncomputable def l1736 : Cert := (.leaf [0,1,6,7,8] [4,5,14,15,16] 0 3)
noncomputable def l1740 : Cert := (.leaf [0,1,2,3,12,13,14] [4,5,6,7,8,15] 1 3)
noncomputable def l1743 : Cert := (.leaf [0,9,15,16] [4,5,14,1,2,3] 0 0)
noncomputable def l1746 : Cert := (.leaf [0,9,10,15,16] [4,5,14,1,2,3] 0 0)
noncomputable def l1749 : Cert := (.leaf [0,9,10,11,15,16] [4,5,14,1,2,3] 0 0)
noncomputable def l1759 : Cert := (.leaf [0,9,10,11,12,15,16] [4,5,14,1,2,3] 0 0)
noncomputable def l1763 : Cert := (.leaf [0,9,10,11,12,13,15,16] [4,5,14,1,2,3] 0 0)
noncomputable def l1796 : Cert := (.leaf [0,1,6,15] [4,5,14,16,8,9,10,2,3] 2 0)
noncomputable def l1806 : Cert := (.leaf [0,9,10,11,12,13,14,6,7,8] [4,5,15,16,1,2,3] 0 0)
noncomputable def l1823 : Cert := (.leaf [0,9,10,11,12,13,14,6,7,8] [4,5,16,1,2,3] 0 0)
noncomputable def l1861 : Cert := (.leaf [0,1,7,8] [4,5,6,15,2,3] 0 0)
noncomputable def l1862 : Cert := (.leaf [0,1,7,8] [4,5,6,15,3] 0 0)
noncomputable def l1863 : Cert := (.leaf [0,1,7,8] [4,5,6,15] 0 0)
noncomputable def l1864 : Cert := (.leaf [0,1,7,8] [4,5,6,15] 0 1)
noncomputable def l1865 : Cert := (.leaf [0,1,7,8] [4,5,6,15] 0 2)
noncomputable def l1866 : Cert := (.leaf [0,1,7,16] [4,5,6,15,8,9,10,2,3] 0 0)
noncomputable def l1867 : Cert := (.leaf [0,1,7,8] [4,5,6,15,9,10,2,3] 0 0)
noncomputable def l1868 : Cert := (.leaf [0,1,7,8] [4,5,6,15,10,2,3] 0 0)
noncomputable def l1869 : Cert := (.leaf [0,1,7,8] [4,5,6,15,11,3] 0 0)
noncomputable def l1870 : Cert := (.leaf [0,1,7,8] [4,5,6,15,12] 0 0)
noncomputable def l1871 : Cert := (.leaf [0,1,7,8] [4,13,14,15] 0 1)
noncomputable def l1872 : Cert := (.leaf [0,1,7,8] [4,5,14,15] 0 2)
noncomputable def l1873 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,2,3] 0 0)
noncomputable def l1874 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,3] 0 0)
noncomputable def l1875 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16] 0 0)
noncomputable def l1876 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16] 0 1)
noncomputable def l1877 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16] 0 2)
noncomputable def l1878 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,9,10,2,3] 0 0)
noncomputable def l1879 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,10,2,3] 0 0)
noncomputable def l1880 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,11,3] 0 0)
noncomputable def l1881 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16,12] 0 0)
noncomputable def l1882 : Cert := (.leaf [0,1,7,8] [4,13,14,15,16] 0 1)
noncomputable def l1883 : Cert := (.leaf [0,1,7,8] [4,5,14,15,16] 0 2)
noncomputable def l1884 : Cert := (.leaf [0,1,7,8] [4,5,6,15,16] 0 3)
noncomputable def l1888 : Cert := (.leaf [0,9,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1890 : Cert := (.leaf [0,9,10,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1892 : Cert := (.leaf [0,9,10,11,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1901 : Cert := (.leaf [0,9,10,11,12,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1905 : Cert := (.leaf [0,9,10,11,12,13,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1908 : Cert := (.leaf [0,9,10,11,12,13,14,16] [4,5,6,15,1,2,3] 0 0)
noncomputable def l1909 : Cert := (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,16] 1 3)
noncomputable def l1936 : Cert := (.leaf [0,9,10,11,12,13,14,15,7,8] [4,5,6,16,1,2,3] 0 0)
noncomputable def l1937 : Cert := (.leaf [0,1,8] [4,9,10,2,3] 0 0)
noncomputable def l1938 : Cert := (.leaf [0,1,8] [4,10,2,3] 0 0)
noncomputable def l1939 : Cert := (.leaf [0,1,8] [4,11,3] 0 0)
noncomputable def l1940 : Cert := (.leaf [0,1,8] [4,12] 0 0)
noncomputable def l1941 : Cert := (.leaf [0,1,8] [4,5,9,10,2,3] 0 0)
noncomputable def l1942 : Cert := (.leaf [0,1,8] [4,5,10,2,3] 0 0)
noncomputable def l1943 : Cert := (.leaf [0,1,8] [4,5,11,3] 0 0)
noncomputable def l1944 : Cert := (.leaf [0,1,8] [4,5,12] 0 0)
noncomputable def l1945 : Cert := (.leaf [0,1,8] [4,5,13] 0 1)
noncomputable def l1999 : Cert := (.leaf [0,9] [4,5,6,7,16,1,2,3] 0 0)
noncomputable def l2000 : Cert := (.leaf [0,9,10] [4,5,6,7,16,1,2,3] 0 0)
noncomputable def l2001 : Cert := (.leaf [0,9,10,11] [4,5,6,7,16,1,2,3] 0 0)
noncomputable def l2002 : Cert := (.leaf [0,9,10,11,12] [4,5,6,7,16,1,2,3] 0 0)
noncomputable def l2003 : Cert := (.leaf [0,9,10,11,12,5,6,7] [4,13,14,15,16,1,2,3] 0 0)
noncomputable def l2004 : Cert := (.leaf [0,9,10,11,12,6,7] [4,5,14,15,16,1,2,3] 0 0)
noncomputable def l2005 : Cert := (.leaf [0,9,10,11,12,7] [4,5,6,15,16,1,2,3] 0 0)
noncomputable def l2006 : Cert := (.leaf [0,9,10,11,12,8] [4,5,6,7,16,1,2,3] 0 0)
noncomputable def l2007 : Cert := (.leaf [0,9,10,11,12] [4,5,6,7,16,1,2,3] 1 0)
noncomputable def l2008 : Cert := (.leaf [0,9,10,11,12] [4,5,6,7,16,1,2,3] 2 0)
noncomputable def l2009 : Cert := (.leaf [0,9,10,11,12] [4,5,6,7,16,1,2,3] 3 0)
noncomputable def l2019 : Cert := (.leaf [0,9,10,11,12,13,5,6] [4,7,16,1,2,3] 0 0)
noncomputable def l2021 : Cert := (.leaf [0,9,10,11,12,13,5] [4,6,15,1,2,3] 0 0)
noncomputable def l2023 : Cert := (.leaf [0,1,10] [4,5,6,7,8,9,11,3] 1 0)
noncomputable def l2027 : Cert := (.leaf [0,1,2,11] [4,5,6,7,8,9,12] 2 0)
noncomputable def l2034 : Cert := (.leaf [0,1,2,3,12] [4,5,6,7,8,9,13] 3 1)
noncomputable def l2035 : Cert := (.leaf [0,9,10,11,12,13,5,8] [4,6,15,1,2,3] 0 0)
noncomputable def l2036 : Cert := (.leaf [0,9,10,11,12,13,5,6,8] [4,7,16,1,2,3] 0 0)
noncomputable def d14 : Cert := (.split 1 0 l7 (.split 1 3 (.leaf [0,2,11,12,13,14,15,16] [4,5,6,7,8,9,1,3] 0 0) (.split 1 4 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 0) (.split 1 5 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 1) (.split 1 6 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 2) (.split 1 7 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 3) (.split 1 8 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 4) (.split 1 9 (.leaf [0,2,3,12,13,14,15,16] [4,5,6,7,8,9,1] 0 5) (.split 1 11 l8 (.split 1 12 l9 (.split 1 13 l10 (.split 1 14 l11 (.split 1 15 l12 (.split 1 16 l13 (.dead 1)))))))))))))))
noncomputable def d29 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 0) (.split 2 5 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 1) (.split 2 6 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 2) (.split 2 7 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 3) (.split 2 8 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 4) (.split 2 9 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,1,2] 0 5) (.split 2 10 (.leaf [0,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 6) (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d45 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 0) (.split 2 5 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 1) (.split 2 6 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 2) (.split 2 7 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 3) (.split 2 8 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 4) (.split 2 9 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 5) (.split 2 10 (.leaf [0,1,3,12,13,14,15,16] [4,5,6,7,8,9,10,2] 0 6) (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d65 : Cert := (.split 16 1 l150 (.split 16 2 l151 (.split 16 3 l180 (.split 16 4 l152 (.split 16 5 l181 (.split 16 6 l182 (.split 16 7 l183 (.split 16 9 l153 (.split 16 10 l154 (.split 16 11 l155 (.split 16 12 l156 (.split 16 13 l157 (.split 16 14 l158 (.split 16 15 l159 (.dead 16)))))))))))))))
noncomputable def d92 : Cert := (.split 12 0 (.leaf [0,1,2,11,12] [4,13,3] 0 0) (.split 12 1 (.leaf [0,1,2,11,12] [4,13,3] 1 0) (.split 12 2 (.leaf [0,1,2,11,12] [4,13,3] 2 0) (.split 12 3 l230 (.split 12 5 (.leaf [0,1,2,11,12,5,6,7,8] [4,13,3] 0 0) (.split 12 6 (.leaf [0,1,2,11,12,6,7,8] [4,13,3] 0 0) (.split 12 7 (.leaf [0,1,2,11,12,7,8] [4,13,3] 0 0) (.split 12 8 (.leaf [0,1,2,11,12,8] [4,13,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,13,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,13,3] 2 0) (.split 12 11 (.leaf [0,1,2,11,12] [4,13,3] 3 0) (.split 12 14 l215 (.split 12 15 (.leaf [0,1,2,11,12,15,16] [4,13,3] 0 0) (.split 12 16 (.leaf [0,1,2,11,12,16] [4,13,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d96 : Cert := (.split 11 0 (.leaf [0,1,2,11] [4,13,3] 0 0) (.split 11 1 (.leaf [0,1,2,11] [4,13,3] 1 0) (.split 11 2 (.leaf [0,1,2,11] [4,13,3] 2 0) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 d92 (.split 11 14 l202 (.split 11 15 (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,15] 3 3) (.split 11 16 (.leaf [0,1,2,11,16] [4,13,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d119 : Cert := (.split 14 0 (.leaf [0,1,2,3,5,14] [4,13,15,7,8,9,10,11,12] 0 0) (.split 14 1 l130 (.split 14 2 l131 (.split 14 3 (.leaf [0,1,2,3,5,14] [4,13,15,7,8,9,10,11,12] 3 0) (.split 14 4 l132 (.split 14 5 l239 (.split 14 7 l133 (.split 14 8 l134 (.split 14 9 l135 (.split 14 10 l136 (.split 14 11 l137 (.split 14 12 l138 (.split 14 13 l139 (.split 14 16 (.leaf [0,1,2,3,5,14,16] [4,13,15,7,8,9,10,11,12] 0 0) (.dead 14)))))))))))))))
noncomputable def d134 : Cert := (.split 15 0 (.leaf [0,1,2,3,5,6,15] [4,13,16,8,9,10,11,12] 0 0) (.split 15 1 l140 (.split 15 2 l141 (.split 15 3 (.leaf [0,1,2,3,5,6,15] [4,13,16,8,9,10,11,12] 3 0) (.split 15 4 l142 (.split 15 5 (.leaf [0,1,2,3,5,6,15] [4,13,16,8,9,10,11,12] 4 0) (.split 15 6 (.leaf [0,1,2,3,5,6,15] [4,13,16,8,9,10,11,12] 5 0) (.split 15 8 l143 (.split 15 9 l144 (.split 15 10 l145 (.split 15 11 l146 (.split 15 12 l147 (.split 15 13 l148 (.split 15 14 l149 (.dead 15)))))))))))))))
noncomputable def d135 : Cert := (.split 13 0 d65 (.split 13 1 l120 (.split 13 2 l121 (.split 13 3 d96 (.split 13 4 l122 (.split 13 6 l123 (.split 13 7 l124 (.split 13 8 l125 (.split 13 9 l126 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 15 d119 (.split 13 16 d134 (.dead 13)))))))))))))))
noncomputable def d160 : Cert := (.split 16 1 l150 (.split 16 2 l151 (.split 16 3 (.leaf [0,1,2,11,12,13,5,6,7,8] [4,14,15,16,3] 0 0) (.split 16 4 l152 (.split 16 5 l276 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l153 (.split 16 10 l154 (.split 16 11 l155 (.split 16 12 l156 (.split 16 13 l157 (.split 16 14 l158 (.split 16 15 l159 (.dead 16)))))))))))))))
noncomputable def d179 : Cert := (.split 13 0 l176 (.split 13 1 l120 (.split 13 2 l121 (.split 13 3 (.leaf [0,1,2,3,12,13] [4,5,14] 3 1) (.split 13 4 l122 (.split 13 6 l123 (.split 13 7 l124 (.split 13 8 l125 (.split 13 9 l126 (.split 13 10 l127 (.split 13 11 l128 (.split 13 12 l129 (.split 13 15 l239 (.split 13 16 (.leaf [0,1,2,3,5,14] [4,13,16,8,9,10,11,12] 4 0) (.dead 13)))))))))))))))
noncomputable def d201 : Cert := (.split 15 0 (.leaf [0,1,2,3,5,6,15] [4,14,16,8,9,10,11,12] 0 0) (.split 15 1 l140 (.split 15 2 l141 (.split 15 3 (.leaf [0,1,2,11,12,13,5,6,7,8] [4,14,15,3] 0 0) (.split 15 4 l142 (.split 15 5 (.leaf [0,1,2,3,5,6,15] [4,14,16,8,9,10,11,12] 4 0) (.split 15 6 (.leaf [0,1,2,3,5,6,15] [4,14,16,8,9,10,11,12] 5 0) (.split 15 8 l143 (.split 15 9 l144 (.split 15 10 l145 (.split 15 11 l146 (.split 15 12 l147 (.split 15 13 l148 (.split 15 14 l149 (.dead 15)))))))))))))))
noncomputable def d202 : Cert := (.split 14 0 d160 (.split 14 1 l130 (.split 14 2 l131 (.split 14 3 (.leaf [0,1,2,11,12,13,5,6,7,8] [4,14,3] 0 0) (.split 14 4 l132 (.split 14 5 d179 (.split 14 7 l133 (.split 14 8 l134 (.split 14 9 l135 (.split 14 10 l136 (.split 14 11 l137 (.split 14 12 l138 (.split 14 13 l139 (.split 14 16 d201 (.dead 14)))))))))))))))
noncomputable def d217 : Cert := (.split 14 0 (.leaf [0,1,2,3,5,14] [4,15,7,8,9,10,11,12] 0 0) (.split 14 1 l130 (.split 14 2 l131 (.split 14 3 (.leaf [0,1,2,3,5,14] [4,15,7,8,9,10,11,12] 3 0) (.split 14 4 l132 (.split 14 5 (.leaf [0,1,2,3,5,14] [4,15,7,8,9,10,11,12] 4 0) (.split 14 7 l133 (.split 14 8 l134 (.split 14 9 l135 (.split 14 10 l136 (.split 14 11 l137 (.split 14 12 l138 (.split 14 13 l139 (.split 14 16 (.leaf [0,1,2,3,5,14,16] [4,15,7,8,9,10,11,12] 0 0) (.dead 14)))))))))))))))
noncomputable def d232 : Cert := (.split 15 0 (.leaf [0,1,2,3,5,6,15] [4,16,8,9,10,11,12] 0 0) (.split 15 1 l140 (.split 15 2 l141 (.split 15 3 (.leaf [0,1,2,3,5,6,15] [4,16,8,9,10,11,12] 3 0) (.split 15 4 l142 (.split 15 5 (.leaf [0,1,2,3,5,6,15] [4,16,8,9,10,11,12] 4 0) (.split 15 6 (.leaf [0,1,2,3,5,6,15] [4,16,8,9,10,11,12] 5 0) (.split 15 8 l143 (.split 15 9 l144 (.split 15 10 l145 (.split 15 11 l146 (.split 15 12 l147 (.split 15 13 l148 (.split 15 14 l149 (.dead 15)))))))))))))))
noncomputable def d233 : Cert := (.split 4 0 d135 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,1,2,3,5,14,15,16] [4,6,7,8,9,10,11,12] 0 0) (.split 4 7 (.leaf [0,1,2,3,5,6,15,16] [4,7,8,9,10,11,12] 0 0) (.split 4 8 (.leaf [0,1,2,3,5,6,7,16] [4,8,9,10,11,12] 0 0) (.split 4 9 (.leaf [0,1,2,3,5,6,7,8] [4,9,10,11,12] 0 0) (.split 4 10 (.leaf [0,1,2,3,5,6,7,8] [4,10,11,12] 0 0) (.split 4 11 (.leaf [0,1,2,3,5,6,7,8] [4,11,12] 0 0) (.split 4 12 (.leaf [0,1,2,3,5,6,7,8] [4,12] 0 0) (.split 4 14 d202 (.split 4 15 d217 (.split 4 16 d232 (.dead 4)))))))))))))))
noncomputable def d248 : Cert := (.split 16 1 l383 (.split 16 2 l384 (.split 16 3 l395 (.split 16 4 l385 (.split 16 5 l386 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l387 (.split 16 10 l388 (.split 16 11 l389 (.split 16 12 l390 (.split 16 13 l391 (.split 16 14 l392 (.split 16 15 l393 (.dead 16)))))))))))))))
noncomputable def d278 : Cert := (.split 12 0 (.leaf [0,1,2,11,12] [4,5,14,3] 0 0) (.split 12 1 (.leaf [0,1,2,11,12] [4,5,14,3] 1 0) (.split 12 2 (.leaf [0,1,2,11,12] [4,5,14,3] 2 0) (.split 12 3 l230 (.split 12 5 (.leaf [0,1,2,11,12,5] [4,13,14,3] 0 0) (.split 12 6 (.leaf [0,1,2,11,12,6,7,8] [4,5,14,3] 0 0) (.split 12 7 (.leaf [0,1,2,11,12,7,8] [4,5,14,3] 0 0) (.split 12 8 (.leaf [0,1,2,11,12,8] [4,5,14,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,14,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,5,14,3] 2 0) (.split 12 11 (.leaf [0,1,2,11,12] [4,5,14,3] 3 0) (.split 12 14 l215 (.split 12 15 l421 (.split 12 16 (.leaf [0,1,2,11,12,16] [4,5,14,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d282 : Cert := (.split 11 0 (.leaf [0,1,2,11] [4,5,14,3] 0 0) (.split 11 1 (.leaf [0,1,2,11] [4,5,14,3] 1 0) (.split 11 2 (.leaf [0,1,2,11] [4,5,14,3] 2 0) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 d278 (.split 11 14 l202 (.split 11 15 l409 (.split 11 16 (.leaf [0,1,2,11,16] [4,5,14,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d293 : Cert := (.split 13 0 (.leaf [0,1,2,11,12,13] [4,5,14,3] 0 0) (.split 13 1 (.leaf [0,9,10,2,3,6,7,8] [4,13,1] 0 0) (.split 13 2 (.leaf [0,1,10,11,3,6,7,8] [4,13,2] 0 0) (.split 13 3 d282 (.split 13 4 (.leaf [0,1,2,3,6,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,2,11,12,13,6,7,8] [4,5,14,3] 0 0) (.split 13 7 (.leaf [0,1,2,3,6,15,16] [4,13,7,8,9,10,11,12] 0 0) (.split 13 8 (.leaf [0,1,2,3,6,7,16] [4,13,8,9,10,11,12] 0 0) (.split 13 9 (.leaf [0,1,2,3,6,7,8] [4,13,9,10,11,12] 0 0) (.split 13 10 (.leaf [0,1,2,3,6,7,8] [4,13,10,11,12] 0 0) (.split 13 11 (.leaf [0,1,2,3,6,7,8] [4,13,11,12] 0 0) (.split 13 12 (.leaf [0,1,2,3,6,7,8] [4,13,12] 0 0) (.split 13 15 l424 (.split 13 16 (.leaf [0,1,2,11,12,13,16] [4,5,14,3] 0 0) (.dead 13)))))))))))))))
noncomputable def d317 : Cert := (.split 15 0 (.leaf [0,1,2,3,6,15] [4,5,14,16,8,9,10,11,12] 0 0) (.split 15 1 l372 (.split 15 2 l373 (.split 15 3 (.leaf [0,1,2,3,6,15] [4,5,14,16,8,9,10,11,12] 3 0) (.split 15 4 l374 (.split 15 5 l375 (.split 15 6 l434 (.split 15 8 l376 (.split 15 9 l377 (.split 15 10 l378 (.split 15 11 l379 (.split 15 12 l380 (.split 15 13 l381 (.split 15 14 l382 (.dead 15)))))))))))))))
noncomputable def d318 : Cert := (.split 14 0 d248 (.split 14 1 l361 (.split 14 2 l362 (.split 14 3 d293 (.split 14 4 l363 (.split 14 5 l364 (.split 14 7 l365 (.split 14 8 l366 (.split 14 9 l367 (.split 14 10 l368 (.split 14 11 l369 (.split 14 12 l370 (.split 14 13 l371 (.split 14 16 d317 (.dead 14)))))))))))))))
noncomputable def d344 : Cert := (.split 16 1 l383 (.split 16 2 l384 (.split 16 3 (.leaf [0,1,2,11,12,13,14,6,7,8] [4,5,15,16,3] 0 0) (.split 16 4 l385 (.split 16 5 l386 (.split 16 6 l447 (.split 16 7 l448 (.split 16 9 l387 (.split 16 10 l388 (.split 16 11 l389 (.split 16 12 l390 (.split 16 13 l391 (.split 16 14 l392 (.split 16 15 l393 (.dead 16)))))))))))))))
noncomputable def d364 : Cert := (.split 14 0 l275 (.split 14 1 l361 (.split 14 2 l362 (.split 14 3 (.leaf [0,1,2,3,12,13,14] [4,5,6,15] 3 2) (.split 14 4 l363 (.split 14 5 l364 (.split 14 7 l365 (.split 14 8 l366 (.split 14 9 l367 (.split 14 10 l368 (.split 14 11 l369 (.split 14 12 l370 (.split 14 13 l371 (.split 14 16 l434 (.dead 14)))))))))))))))
noncomputable def d372 : Cert := (.split 15 0 d344 (.split 15 1 l372 (.split 15 2 l373 (.split 15 3 (.leaf [0,1,2,11,12,13,14,6,7,8] [4,5,15,3] 0 0) (.split 15 4 l374 (.split 15 5 l375 (.split 15 6 d364 (.split 15 8 l376 (.split 15 9 l377 (.split 15 10 l378 (.split 15 11 l379 (.split 15 12 l380 (.split 15 13 l381 (.split 15 14 l382 (.dead 15)))))))))))))))
noncomputable def d387 : Cert := (.split 15 0 (.leaf [0,1,2,3,6,15] [4,5,16,8,9,10,11,12] 0 0) (.split 15 1 l372 (.split 15 2 l373 (.split 15 3 (.leaf [0,1,2,3,6,15] [4,5,16,8,9,10,11,12] 3 0) (.split 15 4 l374 (.split 15 5 l375 (.split 15 6 (.leaf [0,1,2,3,6,15] [4,5,16,8,9,10,11,12] 4 0) (.split 15 8 l376 (.split 15 9 l377 (.split 15 10 l378 (.split 15 11 l379 (.split 15 12 l380 (.split 15 13 l381 (.split 15 14 l382 (.dead 15)))))))))))))))
noncomputable def d388 : Cert := (.split 5 0 d318 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,2,3,6,15,16] [4,5,7,8,9,10,11,12] 0 0) (.split 5 8 (.leaf [0,1,2,3,6,7,16] [4,5,8,9,10,11,12] 0 0) (.split 5 9 (.leaf [0,1,2,3,6,7,8] [4,5,9,10,11,12] 0 0) (.split 5 10 (.leaf [0,1,2,3,6,7,8] [4,5,10,11,12] 0 0) (.split 5 11 (.leaf [0,1,2,3,6,7,8] [4,5,11,12] 0 0) (.split 5 12 (.leaf [0,1,2,3,6,7,8] [4,5,12] 0 0) (.split 5 13 (.leaf [0,1,2,3,6,7,8] [4,5,13] 0 1) (.split 5 15 d372 (.split 5 16 d387 (.dead 5)))))))))))))))
noncomputable def d403 : Cert := (.split 16 1 l528 (.split 16 2 l529 (.split 16 3 l540 (.split 16 4 l530 (.split 16 5 l531 (.split 16 6 l532 (.split 16 7 l448 (.split 16 9 l533 (.split 16 10 l534 (.split 16 11 l535 (.split 16 12 l536 (.split 16 13 l537 (.split 16 14 l538 (.split 16 15 l539 (.dead 16)))))))))))))))
noncomputable def d436 : Cert := (.split 12 0 (.leaf [0,1,2,11,12] [4,5,6,15,3] 0 0) (.split 12 1 (.leaf [0,1,2,11,12] [4,5,6,15,3] 1 0) (.split 12 2 (.leaf [0,1,2,11,12] [4,5,6,15,3] 2 0) (.split 12 3 l230 (.split 12 5 (.leaf [0,1,2,11,12,5,6] [4,13,14,15,3] 0 0) (.split 12 6 (.leaf [0,1,2,11,12,6] [4,5,14,15,3] 0 0) (.split 12 7 (.leaf [0,1,2,11,12,7,8] [4,5,6,15,3] 0 0) (.split 12 8 (.leaf [0,1,2,11,12,8] [4,5,6,15,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,6,15,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,5,6,15,3] 2 0) (.split 12 11 (.leaf [0,1,2,11,12] [4,5,6,15,3] 3 0) (.split 12 14 l215 (.split 12 15 l421 (.split 12 16 l561 (.dead 12)))))))))))))))
noncomputable def d440 : Cert := (.split 11 0 (.leaf [0,1,2,11] [4,5,6,15,3] 0 0) (.split 11 1 (.leaf [0,1,2,11] [4,5,6,15,3] 1 0) (.split 11 2 (.leaf [0,1,2,11] [4,5,6,15,3] 2 0) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 d436 (.split 11 14 l202 (.split 11 15 l409 (.split 11 16 l550 (.dead 11)))))))))))))))
noncomputable def d451 : Cert := (.split 13 0 (.leaf [0,1,2,11,12,13] [4,5,6,15,3] 0 0) (.split 13 1 (.leaf [0,9,10,2,3,7,8] [4,13,1] 0 0) (.split 13 2 (.leaf [0,1,10,11,3,7,8] [4,13,2] 0 0) (.split 13 3 d440 (.split 13 4 (.leaf [0,1,2,3,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,2,11,12,13,6] [4,5,14,15,3] 0 0) (.split 13 7 (.leaf [0,1,2,11,12,13,7,8] [4,5,6,15,3] 0 0) (.split 13 8 (.leaf [0,1,2,3,7,16] [4,13,8,9,10,11,12] 0 0) (.split 13 9 (.leaf [0,1,2,3,7,8] [4,13,9,10,11,12] 0 0) (.split 13 10 (.leaf [0,1,2,3,7,8] [4,13,10,11,12] 0 0) (.split 13 11 (.leaf [0,1,2,3,7,8] [4,13,11,12] 0 0) (.split 13 12 (.leaf [0,1,2,3,7,8] [4,13,12] 0 0) (.split 13 15 l424 (.split 13 16 l564 (.dead 13)))))))))))))))
noncomputable def d462 : Cert := (.split 14 0 (.leaf [0,1,2,11,12,13,14] [4,5,6,15,3] 0 0) (.split 14 1 (.leaf [0,9,10,2,3,7,8] [4,5,14,1] 0 0) (.split 14 2 (.leaf [0,1,10,11,3,7,8] [4,5,14,2] 0 0) (.split 14 3 d451 (.split 14 4 (.leaf [0,1,2,3,7,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,2,3,7,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,1,2,11,12,13,14,7,8] [4,5,6,15,3] 0 0) (.split 14 8 (.leaf [0,1,2,3,7,16] [4,5,14,8,9,10,11,12] 0 0) (.split 14 9 (.leaf [0,1,2,3,7,8] [4,5,14,9,10,11,12] 0 0) (.split 14 10 (.leaf [0,1,2,3,7,8] [4,5,14,10,11,12] 0 0) (.split 14 11 (.leaf [0,1,2,3,7,8] [4,5,14,11,12] 0 0) (.split 14 12 (.leaf [0,1,2,3,7,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,2,3,7,8] [4,13,14] 0 1) (.split 14 16 l566 (.dead 14)))))))))))))))
noncomputable def d473 : Cert := (.split 15 0 d403 (.split 15 1 l516 (.split 15 2 l517 (.split 15 3 d462 (.split 15 4 l518 (.split 15 5 l519 (.split 15 6 l520 (.split 15 8 l521 (.split 15 9 l522 (.split 15 10 l523 (.split 15 11 l524 (.split 15 12 l525 (.split 15 13 l526 (.split 15 14 l527 (.dead 15)))))))))))))))
noncomputable def d506 : Cert := (.split 15 0 l448 (.split 15 1 l516 (.split 15 2 l517 (.split 15 3 (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,16] 3 3) (.split 15 4 l518 (.split 15 5 l519 (.split 15 6 l520 (.split 15 8 l521 (.split 15 9 l522 (.split 15 10 l523 (.split 15 11 l524 (.split 15 12 l525 (.split 15 13 l526 (.split 15 14 l527 (.dead 15)))))))))))))))
noncomputable def d514 : Cert := (.split 16 1 l528 (.split 16 2 l529 (.split 16 3 (.leaf [0,1,2,11,12,13,14,15,7,8] [4,5,6,16,3] 0 0) (.split 16 4 l530 (.split 16 5 l531 (.split 16 6 l532 (.split 16 7 d506 (.split 16 9 l533 (.split 16 10 l534 (.split 16 11 l535 (.split 16 12 l536 (.split 16 13 l537 (.split 16 14 l538 (.split 16 15 l539 (.dead 16)))))))))))))))
noncomputable def d515 : Cert := (.split 6 0 d473 (.split 6 1 l35 (.split 6 2 l36 (.split 6 3 l37 (.split 6 4 l38 (.split 6 5 l39 (.split 6 8 (.leaf [0,1,2,3,7,16] [4,5,6,8,9,10,11,12] 0 0) (.split 6 9 (.leaf [0,1,2,3,7,8] [4,5,6,9,10,11,12] 0 0) (.split 6 10 (.leaf [0,1,2,3,7,8] [4,5,6,10,11,12] 0 0) (.split 6 11 (.leaf [0,1,2,3,7,8] [4,5,6,11,12] 0 0) (.split 6 12 (.leaf [0,1,2,3,7,8] [4,5,6,12] 0 0) (.split 6 13 (.leaf [0,1,2,3,7,8] [4,5,6,13] 0 1) (.split 6 14 (.leaf [0,1,2,3,7,8] [4,5,6,14] 0 2) (.split 6 16 d514 (.dead 6)))))))))))))))
noncomputable def d551 : Cert := (.split 12 0 (.leaf [0,1,2,11,12] [4,5,6,7,16,3] 0 0) (.split 12 1 (.leaf [0,1,2,11,12] [4,5,6,7,16,3] 1 0) (.split 12 2 (.leaf [0,1,2,11,12] [4,5,6,7,16,3] 2 0) (.split 12 3 l230 (.split 12 5 (.leaf [0,1,2,11,12,5,6,7] [4,13,14,15,16,3] 0 0) (.split 12 6 (.leaf [0,1,2,11,12,6,7] [4,5,14,15,16,3] 0 0) (.split 12 7 (.leaf [0,1,2,11,12,7] [4,5,6,15,16,3] 0 0) (.split 12 8 (.leaf [0,1,2,11,12,8] [4,5,6,7,16,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,6,7,16,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,5,6,7,16,3] 2 0) (.split 12 11 (.leaf [0,1,2,11,12] [4,5,6,7,16,3] 3 0) (.split 12 14 l215 (.split 12 15 l421 (.split 12 16 l561 (.dead 12)))))))))))))))
noncomputable def d555 : Cert := (.split 11 0 (.leaf [0,1,2,11] [4,5,6,7,16,3] 0 0) (.split 11 1 (.leaf [0,1,2,11] [4,5,6,7,16,3] 1 0) (.split 11 2 (.leaf [0,1,2,11] [4,5,6,7,16,3] 2 0) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 d551 (.split 11 14 l202 (.split 11 15 l409 (.split 11 16 l550 (.dead 11)))))))))))))))
noncomputable def d566 : Cert := (.split 13 0 l180 (.split 13 1 (.leaf [0,9,10,2,3,8] [4,13,1] 0 0) (.split 13 2 (.leaf [0,1,10,11,3,8] [4,13,2] 0 0) (.split 13 3 d555 (.split 13 4 (.leaf [0,1,2,3,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,2,11,12,13,6,7] [4,5,14,15,16,3] 0 0) (.split 13 7 (.leaf [0,1,2,11,12,13,7] [4,5,6,15,16,3] 0 0) (.split 13 8 (.leaf [0,1,2,11,12,13,8] [4,5,6,7,16,3] 0 0) (.split 13 9 (.leaf [0,1,2,3,8] [4,13,9,10,11,12] 0 0) (.split 13 10 (.leaf [0,1,2,3,8] [4,13,10,11,12] 0 0) (.split 13 11 (.leaf [0,1,2,3,8] [4,13,11,12] 0 0) (.split 13 12 (.leaf [0,1,2,3,8] [4,13,12] 0 0) (.split 13 15 l424 (.split 13 16 l564 (.dead 13)))))))))))))))
noncomputable def d577 : Cert := (.split 14 0 l395 (.split 14 1 (.leaf [0,9,10,2,3,8] [4,5,14,1] 0 0) (.split 14 2 (.leaf [0,1,10,11,3,8] [4,5,14,2] 0 0) (.split 14 3 d566 (.split 14 4 (.leaf [0,1,2,3,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,2,3,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,1,2,11,12,13,14,7] [4,5,6,15,16,3] 0 0) (.split 14 8 (.leaf [0,1,2,11,12,13,14,8] [4,5,6,7,16,3] 0 0) (.split 14 9 (.leaf [0,1,2,3,8] [4,5,14,9,10,11,12] 0 0) (.split 14 10 (.leaf [0,1,2,3,8] [4,5,14,10,11,12] 0 0) (.split 14 11 (.leaf [0,1,2,3,8] [4,5,14,11,12] 0 0) (.split 14 12 (.leaf [0,1,2,3,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,2,3,8] [4,13,14] 0 1) (.split 14 16 l566 (.dead 14)))))))))))))))
noncomputable def d588 : Cert := (.split 15 0 l540 (.split 15 1 (.leaf [0,9,10,2,3,8] [4,5,6,15,1] 0 0) (.split 15 2 (.leaf [0,1,10,11,3,8] [4,5,6,15,2] 0 0) (.split 15 3 d577 (.split 15 4 (.leaf [0,1,2,3,8] [4,5,6,15] 0 0) (.split 15 5 (.leaf [0,1,2,3,8] [4,5,6,15] 0 1) (.split 15 6 (.leaf [0,1,2,3,8] [4,5,6,15] 0 2) (.split 15 8 (.leaf [0,1,2,11,12,13,14,15,8] [4,5,6,7,16,3] 0 0) (.split 15 9 (.leaf [0,1,2,3,8] [4,5,6,15,9,10,11,12] 0 0) (.split 15 10 (.leaf [0,1,2,3,8] [4,5,6,15,10,11,12] 0 0) (.split 15 11 (.leaf [0,1,2,3,8] [4,5,6,15,11,12] 0 0) (.split 15 12 (.leaf [0,1,2,3,8] [4,5,6,15,12] 0 0) (.split 15 13 (.leaf [0,1,2,3,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,1,2,3,8] [4,5,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d600 : Cert := (.split 16 1 (.leaf [0,9,10,2,3,8] [4,5,6,7,16,1] 0 0) (.split 16 2 (.leaf [0,1,10,11,3,8] [4,5,6,7,16,2] 0 0) (.split 16 3 d588 (.split 16 4 (.leaf [0,1,2,3,8] [4,5,6,7,16] 0 0) (.split 16 5 (.leaf [0,1,2,3,8] [4,5,6,7,16] 0 1) (.split 16 6 (.leaf [0,1,2,3,8] [4,5,6,7,16] 0 2) (.split 16 7 (.leaf [0,1,2,3,8] [4,5,6,7,16] 0 3) (.split 16 9 (.leaf [0,1,2,3,8] [4,5,6,7,16,9,10,11,12] 0 0) (.split 16 10 (.leaf [0,1,2,3,8] [4,5,6,7,16,10,11,12] 0 0) (.split 16 11 (.leaf [0,1,2,3,8] [4,5,6,7,16,11,12] 0 0) (.split 16 12 (.leaf [0,1,2,3,8] [4,5,6,7,16,12] 0 0) (.split 16 13 (.leaf [0,1,2,3,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,1,2,3,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,1,2,3,8] [4,5,6,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d614 : Cert := (.split 7 0 d600 (.split 7 1 l40 (.split 7 2 l41 (.split 7 3 l42 (.split 7 4 l43 (.split 7 5 l44 (.split 7 6 l45 (.split 7 9 (.leaf [0,1,2,3,8] [4,5,6,7,9,10,11,12] 0 0) (.split 7 10 (.leaf [0,1,2,3,8] [4,5,6,7,10,11,12] 0 0) (.split 7 11 (.leaf [0,1,2,3,8] [4,5,6,7,11,12] 0 0) (.split 7 12 (.leaf [0,1,2,3,8] [4,5,6,7,12] 0 0) (.split 7 13 (.leaf [0,1,2,3,8] [4,5,6,7,13] 0 1) (.split 7 14 (.leaf [0,1,2,3,8] [4,5,6,7,14] 0 2) (.split 7 15 (.leaf [0,1,2,3,8] [4,5,6,7,15] 0 3) (.dead 7)))))))))))))))
noncomputable def d629 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 (.leaf [0,1,2,3,9] [4,5,6,7,8,10,11,12] 1 0) (.split 8 11 (.leaf [0,1,2,3,9] [4,5,6,7,8,11,12] 1 0) (.split 8 12 (.leaf [0,1,2,3,9] [4,5,6,7,8,12] 1 0) (.split 8 13 (.leaf [0,1,2,3,9] [4,5,6,7,8,13] 1 1) (.split 8 14 (.leaf [0,1,2,3,9] [4,5,6,7,8,14] 1 2) (.split 8 15 (.leaf [0,1,2,3,9] [4,5,6,7,8,15] 1 3) (.split 8 16 (.leaf [0,1,2,3,9] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d651 : Cert := (.split 9 0 l791 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,11,12] 2 0) (.split 9 12 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,12] 2 0) (.split 9 13 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,13] 2 1) (.split 9 14 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,14] 2 2) (.split 9 15 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,15] 2 3) (.split 9 16 (.leaf [0,1,2,3,10] [4,5,6,7,8,9,16] 2 4) (.dead 9)))))))))))))))
noncomputable def d658 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d651 (.split 8 11 (.leaf [0,1,2,3,10] [4,5,6,7,8,11,12] 2 0) (.split 8 12 (.leaf [0,1,2,3,10] [4,5,6,7,8,12] 2 0) (.split 8 13 (.leaf [0,1,2,3,10] [4,5,6,7,8,13] 2 1) (.split 8 14 (.leaf [0,1,2,3,10] [4,5,6,7,8,14] 2 2) (.split 8 15 (.leaf [0,1,2,3,10] [4,5,6,7,8,15] 2 3) (.split 8 16 (.leaf [0,1,2,3,10] [4,5,6,7,8,16] 2 4) (.dead 8)))))))))))))))
noncomputable def d680 : Cert := (.split 9 0 l791 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,9,11,3] [4,5,6,7,8,10,2] 2 0) (.split 9 12 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,12] 3 0) (.split 9 13 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,13] 3 1) (.split 9 14 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,14] 3 2) (.split 9 15 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,15] 3 3) (.split 9 16 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,16] 3 4) (.dead 9)))))))))))))))
noncomputable def d695 : Cert := (.split 10 0 (.leaf [0,1,10] [4,5,6,7,8,11,3] 0 0) (.split 10 1 (.leaf [0,1,10] [4,5,6,7,8,11,3] 1 0) (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,10,12] 3 0) (.split 10 13 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,10,13] 3 1) (.split 10 14 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,10,14] 3 2) (.split 10 15 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,10,15] 3 3) (.split 10 16 (.leaf [0,1,2,3,11] [4,5,6,7,8,9,10,16] 3 4) (.dead 10)))))))))))))))
noncomputable def d701 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d680 (.split 8 11 d695 (.split 8 12 (.leaf [0,1,2,3,11] [4,5,6,7,8,12] 3 0) (.split 8 13 (.leaf [0,1,2,3,11] [4,5,6,7,8,13] 3 1) (.split 8 14 (.leaf [0,1,2,3,11] [4,5,6,7,8,14] 3 2) (.split 8 15 (.leaf [0,1,2,3,11] [4,5,6,7,8,15] 3 3) (.split 8 16 (.leaf [0,1,2,3,11] [4,5,6,7,8,16] 3 4) (.dead 8)))))))))))))))
noncomputable def d706 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 d233 (.split 3 6 d388 (.split 3 7 d515 (.split 3 8 d614 (.split 3 9 d629 (.split 3 10 d658 (.split 3 11 d701 (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d721 : Cert := (.split 16 1 l893 (.split 16 2 (.leaf [0,1,10,11,12,13] [4,5,6,7,16,2] 0 1) (.split 16 3 l894 (.split 16 4 l895 (.split 16 5 l181 (.split 16 6 l182 (.split 16 7 l183 (.split 16 9 l896 (.split 16 10 l897 (.split 16 11 l898 (.split 16 12 l899 (.split 16 13 l900 (.split 16 14 l901 (.split 16 15 l902 (.dead 16)))))))))))))))
noncomputable def d752 : Cert := (.split 11 0 (.leaf [0,1,10,11] [4,13,2,3] 0 0) (.split 11 1 (.leaf [0,1,10,11] [4,13,2,3] 1 0) (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l962 (.split 11 14 l923 (.split 11 15 (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,15] 2 3) (.split 11 16 (.leaf [0,1,10,11,16] [4,13,2,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d757 : Cert := (.split 10 0 (.leaf [0,1,10] [4,13,2,3] 0 0) (.split 10 1 (.leaf [0,1,10] [4,13,2,3] 1 0) (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d752 (.split 10 13 l961 (.split 10 14 l918 (.split 10 15 (.leaf [0,1,10,15,16] [4,13,2,3] 0 0) (.split 10 16 (.leaf [0,1,10,16] [4,13,2,3] 0 0) (.dead 10)))))))))))))))
noncomputable def d769 : Cert := (.split 12 0 (.leaf [0,1,10,11,12] [4,13,2,3] 0 0) (.split 12 1 (.leaf [0,1,10,11,12] [4,13,2,3] 1 0) (.split 12 2 d757 (.split 12 3 (.leaf [0,1,10,11,3,12] [4,5,6,7,16,2] 4 1) (.split 12 5 (.leaf [0,1,10,11,12,5,6,7,8] [4,13,2,3] 0 0) (.split 12 6 (.leaf [0,1,10,11,12,6,7,8] [4,13,2,3] 0 0) (.split 12 7 (.leaf [0,1,10,11,12,7,8] [4,13,2,3] 0 0) (.split 12 8 (.leaf [0,1,10,11,12,8] [4,13,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,13,2,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,13,2,3] 2 0) (.split 12 11 (.leaf [0,1,10,11,12] [4,13,2,3] 3 0) (.split 12 14 l935 (.split 12 15 (.leaf [0,1,10,11,12,15,16] [4,13,2,3] 0 0) (.split 12 16 (.leaf [0,1,10,11,12,16] [4,13,2,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d780 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 d769 (.split 3 6 (.leaf [0,1,10,11,3,6,7,8] [4,5,14,15,16,2] 0 1) (.split 3 7 (.leaf [0,1,10,11,3,7,8] [4,5,6,15,16,2] 0 1) (.split 3 8 (.leaf [0,1,10,11,3,8] [4,5,6,7,16,2] 0 1) (.split 3 9 (.leaf [0,9,10,11,3] [4,5,6,7,16,2] 1 1) (.split 3 10 (.leaf [0,1,10,11,3] [4,5,6,7,16,2] 2 1) (.split 3 11 (.leaf [0,1,10,11,3] [4,5,6,7,16,2] 3 1) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d793 : Cert := (.split 16 1 l893 (.split 16 2 d780 (.split 16 3 l894 (.split 16 4 l895 (.split 16 5 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 2 1) (.split 16 6 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 2 2) (.split 16 7 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 2 3) (.split 16 9 l896 (.split 16 10 l897 (.split 16 11 l898 (.split 16 12 l899 (.split 16 13 l900 (.split 16 14 l901 (.split 16 15 l902 (.dead 16)))))))))))))))
noncomputable def d817 : Cert := (.split 14 0 (.leaf [0,1,2,5,14] [4,13,15,7,8,9,10,11,3] 0 0) (.split 14 1 l873 (.split 14 2 (.leaf [0,1,2,5,14] [4,13,15,7,8,9,10,11,3] 2 0) (.split 14 3 l874 (.split 14 4 l875 (.split 14 5 l973 (.split 14 7 l876 (.split 14 8 l877 (.split 14 9 l878 (.split 14 10 l879 (.split 14 11 l880 (.split 14 12 l881 (.split 14 13 l882 (.split 14 16 (.leaf [0,1,2,5,14,16] [4,13,15,7,8,9,10,11,3] 0 0) (.dead 14)))))))))))))))
noncomputable def d832 : Cert := (.split 15 0 (.leaf [0,1,2,5,6,15] [4,13,16,8,9,10,11,3] 0 0) (.split 15 1 l883 (.split 15 2 (.leaf [0,1,2,5,6,15] [4,13,16,8,9,10,11,3] 2 0) (.split 15 3 l884 (.split 15 4 l885 (.split 15 5 (.leaf [0,1,2,5,6,15] [4,13,16,8,9,10,11,3] 3 0) (.split 15 6 (.leaf [0,1,2,5,6,15] [4,13,16,8,9,10,11,3] 4 0) (.split 15 8 l886 (.split 15 9 l887 (.split 15 10 l888 (.split 15 11 l889 (.split 15 12 l890 (.split 15 13 l891 (.split 15 14 l892 (.dead 15)))))))))))))))
noncomputable def d833 : Cert := (.split 13 0 d721 (.split 13 1 l863 (.split 13 2 d793 (.split 13 3 l864 (.split 13 4 l865 (.split 13 6 l866 (.split 13 7 l867 (.split 13 8 l868 (.split 13 9 l869 (.split 13 10 l870 (.split 13 11 l871 (.split 13 12 l872 (.split 13 15 d817 (.split 13 16 d832 (.dead 13)))))))))))))))
noncomputable def d858 : Cert := (.split 16 1 l893 (.split 16 2 l991 (.split 16 3 l894 (.split 16 4 l895 (.split 16 5 l276 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l896 (.split 16 10 l897 (.split 16 11 l898 (.split 16 12 l899 (.split 16 13 l900 (.split 16 14 l901 (.split 16 15 l902 (.dead 16)))))))))))))))
noncomputable def d877 : Cert := (.split 13 0 l176 (.split 13 1 l863 (.split 13 2 (.leaf [0,1,2,3,12,13] [4,5,14] 2 1) (.split 13 3 l864 (.split 13 4 l865 (.split 13 6 l866 (.split 13 7 l867 (.split 13 8 l868 (.split 13 9 l869 (.split 13 10 l870 (.split 13 11 l871 (.split 13 12 l872 (.split 13 15 l973 (.split 13 16 (.leaf [0,1,2,5,14] [4,13,16,8,9,10,11,3] 3 0) (.dead 13)))))))))))))))
noncomputable def d899 : Cert := (.split 15 0 (.leaf [0,1,2,5,6,15] [4,14,16,8,9,10,11,3] 0 0) (.split 15 1 l883 (.split 15 2 (.leaf [0,1,10,11,12,13,5,6,7,8] [4,14,15,2,3] 0 0) (.split 15 3 l884 (.split 15 4 l885 (.split 15 5 (.leaf [0,1,2,5,6,15] [4,14,16,8,9,10,11,3] 3 0) (.split 15 6 (.leaf [0,1,2,5,6,15] [4,14,16,8,9,10,11,3] 4 0) (.split 15 8 l886 (.split 15 9 l887 (.split 15 10 l888 (.split 15 11 l889 (.split 15 12 l890 (.split 15 13 l891 (.split 15 14 l892 (.dead 15)))))))))))))))
noncomputable def d900 : Cert := (.split 14 0 d858 (.split 14 1 l873 (.split 14 2 (.leaf [0,1,10,11,12,13,5,6,7,8] [4,14,2,3] 0 0) (.split 14 3 l874 (.split 14 4 l875 (.split 14 5 d877 (.split 14 7 l876 (.split 14 8 l877 (.split 14 9 l878 (.split 14 10 l879 (.split 14 11 l880 (.split 14 12 l881 (.split 14 13 l882 (.split 14 16 d899 (.dead 14)))))))))))))))
noncomputable def d915 : Cert := (.split 14 0 (.leaf [0,1,2,5,14] [4,15,7,8,9,10,11,3] 0 0) (.split 14 1 l873 (.split 14 2 (.leaf [0,1,2,5,14] [4,15,7,8,9,10,11,3] 2 0) (.split 14 3 l874 (.split 14 4 l875 (.split 14 5 (.leaf [0,1,2,5,14] [4,15,7,8,9,10,11,3] 3 0) (.split 14 7 l876 (.split 14 8 l877 (.split 14 9 l878 (.split 14 10 l879 (.split 14 11 l880 (.split 14 12 l881 (.split 14 13 l882 (.split 14 16 (.leaf [0,1,2,5,14,16] [4,15,7,8,9,10,11,3] 0 0) (.dead 14)))))))))))))))
noncomputable def d930 : Cert := (.split 15 0 (.leaf [0,1,2,5,6,15] [4,16,8,9,10,11,3] 0 0) (.split 15 1 l883 (.split 15 2 (.leaf [0,1,2,5,6,15] [4,16,8,9,10,11,3] 2 0) (.split 15 3 l884 (.split 15 4 l885 (.split 15 5 (.leaf [0,1,2,5,6,15] [4,16,8,9,10,11,3] 3 0) (.split 15 6 (.leaf [0,1,2,5,6,15] [4,16,8,9,10,11,3] 4 0) (.split 15 8 l886 (.split 15 9 l887 (.split 15 10 l888 (.split 15 11 l889 (.split 15 12 l890 (.split 15 13 l891 (.split 15 14 l892 (.dead 15)))))))))))))))
noncomputable def d931 : Cert := (.split 4 0 d833 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,1,2,5,14,15,16] [4,6,7,8,9,10,11,3] 0 0) (.split 4 7 (.leaf [0,1,2,5,6,15,16] [4,7,8,9,10,11,3] 0 0) (.split 4 8 (.leaf [0,1,2,5,6,7,16] [4,8,9,10,11,3] 0 0) (.split 4 9 (.leaf [0,1,2,5,6,7,8] [4,9,10,11,3] 0 0) (.split 4 10 (.leaf [0,1,2,5,6,7,8] [4,10,11,3] 0 0) (.split 4 11 (.leaf [0,1,2,5,6,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,2,5,6,7,8] [4,12] 0 0) (.split 4 14 d900 (.split 4 15 d915 (.split 4 16 d930 (.dead 4)))))))))))))))
noncomputable def d946 : Cert := (.split 16 1 l1074 (.split 16 2 (.leaf [0,1,10,11,12,13,14] [4,5,6,7,16,2] 0 2) (.split 16 3 l1075 (.split 16 4 l1076 (.split 16 5 l1077 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l1078 (.split 16 10 l1079 (.split 16 11 l1080 (.split 16 12 l1081 (.split 16 13 l1082 (.split 16 14 l1083 (.split 16 15 l1084 (.dead 16)))))))))))))))
noncomputable def d980 : Cert := (.split 11 0 (.leaf [0,1,10,11] [4,5,14,2,3] 0 0) (.split 11 1 (.leaf [0,1,10,11] [4,5,14,2,3] 1 0) (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l962 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 (.leaf [0,1,10,11,16] [4,5,14,2,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d985 : Cert := (.split 10 0 (.leaf [0,1,10] [4,5,14,2,3] 0 0) (.split 10 1 (.leaf [0,1,10] [4,5,14,2,3] 1 0) (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d980 (.split 10 13 l961 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 (.leaf [0,1,10,16] [4,5,14,2,3] 0 0) (.dead 10)))))))))))))))
noncomputable def d997 : Cert := (.split 12 0 (.leaf [0,1,10,11,12] [4,5,14,2,3] 0 0) (.split 12 1 (.leaf [0,1,10,11,12] [4,5,14,2,3] 1 0) (.split 12 2 d985 (.split 12 3 (.leaf [0,1,10,11,3,12] [4,5,6,7,16,2] 4 2) (.split 12 5 (.leaf [0,1,10,11,12,5] [4,13,14,2,3] 0 0) (.split 12 6 (.leaf [0,1,10,11,12,6,7,8] [4,5,14,2,3] 0 0) (.split 12 7 (.leaf [0,1,10,11,12,7,8] [4,5,14,2,3] 0 0) (.split 12 8 (.leaf [0,1,10,11,12,8] [4,5,14,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,14,2,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,5,14,2,3] 2 0) (.split 12 11 (.leaf [0,1,10,11,12] [4,5,14,2,3] 3 0) (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 (.leaf [0,1,10,11,12,16] [4,5,14,2,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d1011 : Cert := (.split 4 0 d997 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,1,10,11,12,13,5] [4,6,7,16,2] 0 1) (.split 4 7 (.leaf [0,1,2,6,15,16] [4,7,8,9,10,11,3] 0 0) (.split 4 8 (.leaf [0,1,2,6,7,16] [4,8,9,10,11,3] 0 0) (.split 4 9 (.leaf [0,1,2,6,7,8] [4,9,10,11,3] 0 0) (.split 4 10 (.leaf [0,1,2,6,7,8] [4,10,11,3] 0 0) (.split 4 11 (.leaf [0,1,2,6,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,2,6,7,8] [4,12] 0 0) (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1021 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 l114 (.split 3 6 d1011 (.split 3 7 (.leaf [0,1,10,11,3,7,8] [4,5,6,15,16,2] 0 2) (.split 3 8 (.leaf [0,1,10,11,3,8] [4,5,6,7,16,2] 0 2) (.split 3 9 (.leaf [0,9,10,11,3] [4,5,6,7,16,2] 1 2) (.split 3 10 (.leaf [0,1,10,11,3] [4,5,6,7,16,2] 2 2) (.split 3 11 (.leaf [0,1,10,11,3] [4,5,6,7,16,2] 3 2) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d1034 : Cert := (.split 16 1 l1074 (.split 16 2 d1021 (.split 16 3 l1075 (.split 16 4 l1076 (.split 16 5 l1077 (.split 16 6 (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 2 2) (.split 16 7 (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 2 3) (.split 16 9 l1078 (.split 16 10 l1079 (.split 16 11 l1080 (.split 16 12 l1081 (.split 16 13 l1082 (.split 16 14 l1083 (.split 16 15 l1084 (.dead 16)))))))))))))))
noncomputable def d1046 : Cert := (.split 13 0 (.leaf [0,1,10,11,12,13] [4,5,14,2,3] 0 0) (.split 13 1 (.leaf [0,9,10,2,6,7,8] [4,13,1] 0 0) (.split 13 2 d1034 (.split 13 3 (.leaf [0,1,2,6,7,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,2,6,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,10,11,12,13,6,7,8] [4,5,14,2,3] 0 0) (.split 13 7 (.leaf [0,1,2,6,15,16] [4,13,7,8,9,10,11,3] 0 0) (.split 13 8 (.leaf [0,1,2,6,7,16] [4,13,8,9,10,11,3] 0 0) (.split 13 9 (.leaf [0,1,2,6,7,8] [4,13,9,10,11,3] 0 0) (.split 13 10 (.leaf [0,1,2,6,7,8] [4,13,10,11,3] 0 0) (.split 13 11 (.leaf [0,1,2,6,7,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,2,6,7,8] [4,13,12] 0 0) (.split 13 15 l1114 (.split 13 16 (.leaf [0,1,10,11,12,13,16] [4,5,14,2,3] 0 0) (.dead 13)))))))))))))))
noncomputable def d1071 : Cert := (.split 15 0 (.leaf [0,1,2,6,15] [4,5,14,16,8,9,10,11,3] 0 0) (.split 15 1 l1063 (.split 15 2 (.leaf [0,1,2,6,15] [4,5,14,16,8,9,10,11,3] 2 0) (.split 15 3 l1064 (.split 15 4 l1065 (.split 15 5 l1066 (.split 15 6 l1136 (.split 15 8 l1067 (.split 15 9 l1068 (.split 15 10 l1069 (.split 15 11 l1070 (.split 15 12 l1071 (.split 15 13 l1072 (.split 15 14 l1073 (.dead 15)))))))))))))))
noncomputable def d1072 : Cert := (.split 14 0 d946 (.split 14 1 l1052 (.split 14 2 d1046 (.split 14 3 l1053 (.split 14 4 l1054 (.split 14 5 l1055 (.split 14 7 l1056 (.split 14 8 l1057 (.split 14 9 l1058 (.split 14 10 l1059 (.split 14 11 l1060 (.split 14 12 l1061 (.split 14 13 l1062 (.split 14 16 d1071 (.dead 14)))))))))))))))
noncomputable def d1098 : Cert := (.split 16 1 l1074 (.split 16 2 l1144 (.split 16 3 l1075 (.split 16 4 l1076 (.split 16 5 l1077 (.split 16 6 l447 (.split 16 7 l448 (.split 16 9 l1078 (.split 16 10 l1079 (.split 16 11 l1080 (.split 16 12 l1081 (.split 16 13 l1082 (.split 16 14 l1083 (.split 16 15 l1084 (.dead 16)))))))))))))))
noncomputable def d1118 : Cert := (.split 14 0 l275 (.split 14 1 l1052 (.split 14 2 (.leaf [0,1,2,3,12,13,14] [4,5,6,15] 2 2) (.split 14 3 l1053 (.split 14 4 l1054 (.split 14 5 l1055 (.split 14 7 l1056 (.split 14 8 l1057 (.split 14 9 l1058 (.split 14 10 l1059 (.split 14 11 l1060 (.split 14 12 l1061 (.split 14 13 l1062 (.split 14 16 l1136 (.dead 14)))))))))))))))
noncomputable def d1126 : Cert := (.split 15 0 d1098 (.split 15 1 l1063 (.split 15 2 (.leaf [0,1,10,11,12,13,14,6,7,8] [4,5,15,2,3] 0 0) (.split 15 3 l1064 (.split 15 4 l1065 (.split 15 5 l1066 (.split 15 6 d1118 (.split 15 8 l1067 (.split 15 9 l1068 (.split 15 10 l1069 (.split 15 11 l1070 (.split 15 12 l1071 (.split 15 13 l1072 (.split 15 14 l1073 (.dead 15)))))))))))))))
noncomputable def d1141 : Cert := (.split 15 0 (.leaf [0,1,2,6,15] [4,5,16,8,9,10,11,3] 0 0) (.split 15 1 l1063 (.split 15 2 (.leaf [0,1,2,6,15] [4,5,16,8,9,10,11,3] 2 0) (.split 15 3 l1064 (.split 15 4 l1065 (.split 15 5 l1066 (.split 15 6 (.leaf [0,1,2,6,15] [4,5,16,8,9,10,11,3] 3 0) (.split 15 8 l1067 (.split 15 9 l1068 (.split 15 10 l1069 (.split 15 11 l1070 (.split 15 12 l1071 (.split 15 13 l1072 (.split 15 14 l1073 (.dead 15)))))))))))))))
noncomputable def d1142 : Cert := (.split 5 0 d1072 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,2,6,15,16] [4,5,7,8,9,10,11,3] 0 0) (.split 5 8 (.leaf [0,1,2,6,7,16] [4,5,8,9,10,11,3] 0 0) (.split 5 9 (.leaf [0,1,2,6,7,8] [4,5,9,10,11,3] 0 0) (.split 5 10 (.leaf [0,1,2,6,7,8] [4,5,10,11,3] 0 0) (.split 5 11 (.leaf [0,1,2,6,7,8] [4,5,11,3] 0 0) (.split 5 12 (.leaf [0,1,2,6,7,8] [4,5,12] 0 0) (.split 5 13 (.leaf [0,1,2,6,7,8] [4,5,13] 0 1) (.split 5 15 d1126 (.split 5 16 d1141 (.dead 5)))))))))))))))
noncomputable def d1157 : Cert := (.split 16 1 l1209 (.split 16 2 (.leaf [0,1,10,11,12,13,14,15] [4,5,6,7,16,2] 0 3) (.split 16 3 l1210 (.split 16 4 l1211 (.split 16 5 l1212 (.split 16 6 l1213 (.split 16 7 l448 (.split 16 9 l1214 (.split 16 10 l1215 (.split 16 11 l1216 (.split 16 12 l1217 (.split 16 13 l1218 (.split 16 14 l1219 (.split 16 15 l1220 (.dead 16)))))))))))))))
noncomputable def d1194 : Cert := (.split 11 0 (.leaf [0,1,10,11] [4,5,6,15,2,3] 0 0) (.split 11 1 (.leaf [0,1,10,11] [4,5,6,15,2,3] 1 0) (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l962 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1199 : Cert := (.split 10 0 (.leaf [0,1,10] [4,5,6,15,2,3] 0 0) (.split 10 1 (.leaf [0,1,10] [4,5,6,15,2,3] 1 0) (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1194 (.split 10 13 l961 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1211 : Cert := (.split 12 0 (.leaf [0,1,10,11,12] [4,5,6,15,2,3] 0 0) (.split 12 1 (.leaf [0,1,10,11,12] [4,5,6,15,2,3] 1 0) (.split 12 2 d1199 (.split 12 3 (.leaf [0,1,10,11,3,12] [4,13,2,7,16] 4 2) (.split 12 5 (.leaf [0,1,10,11,12,5,6] [4,13,14,15,2,3] 0 0) (.split 12 6 (.leaf [0,1,10,11,12,6] [4,5,14,15,2,3] 0 0) (.split 12 7 (.leaf [0,1,10,11,12,7,8] [4,5,6,15,2,3] 0 0) (.split 12 8 (.leaf [0,1,10,11,12,8] [4,5,6,15,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,6,15,2,3] 1 0) (.split 12 10 (.leaf [0,1,10,11,12] [4,5,6,15,2,3] 2 0) (.split 12 11 (.leaf [0,1,10,11,12] [4,5,6,15,2,3] 3 0) (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1225 : Cert := (.split 4 0 d1211 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,1,10,11,12,13,5] [4,6,7,16,2] 0 2) (.split 4 7 (.leaf [0,1,10,11,12,13,5,6] [4,7,16,2] 0 1) (.split 4 8 (.leaf [0,1,2,7,16] [4,8,9,10,11,3] 0 0) (.split 4 9 (.leaf [0,1,2,7,8] [4,9,10,11,3] 0 0) (.split 4 10 (.leaf [0,1,2,7,8] [4,10,11,3] 0 0) (.split 4 11 (.leaf [0,1,2,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,2,7,8] [4,12] 0 0) (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1239 : Cert := (.split 5 0 d1225 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,10,11,12,13,14,6] [4,5,7,16,2] 0 2) (.split 5 8 (.leaf [0,1,2,7,16] [4,5,8,9,10,11,3] 0 0) (.split 5 9 (.leaf [0,1,2,7,8] [4,5,9,10,11,3] 0 0) (.split 5 10 (.leaf [0,1,2,7,8] [4,5,10,11,3] 0 0) (.split 5 11 (.leaf [0,1,2,7,8] [4,5,11,3] 0 0) (.split 5 12 (.leaf [0,1,2,7,8] [4,5,12] 0 0) (.split 5 13 (.leaf [0,1,2,7,8] [4,5,13] 0 1) (.split 5 15 l1144 (.split 5 16 l1159 (.dead 5)))))))))))))))
noncomputable def d1248 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 l117 (.split 3 6 l349 (.split 3 7 d1239 (.split 3 8 (.leaf [0,1,10,11,3,8] [4,13,2,7,16] 0 2) (.split 3 9 (.leaf [0,9,10,11,3] [4,13,2,7,16] 1 2) (.split 3 10 (.leaf [0,1,10,11,3] [4,13,2,7,16] 2 2) (.split 3 11 (.leaf [0,1,10,11,3] [4,13,2,7,16] 3 2) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d1261 : Cert := (.split 16 1 l1209 (.split 16 2 d1248 (.split 16 3 l1210 (.split 16 4 l1211 (.split 16 5 l1212 (.split 16 6 l1213 (.split 16 7 l1248 (.split 16 9 l1214 (.split 16 10 l1215 (.split 16 11 l1216 (.split 16 12 l1217 (.split 16 13 l1218 (.split 16 14 l1219 (.split 16 15 l1220 (.dead 16)))))))))))))))
noncomputable def d1273 : Cert := (.split 13 0 (.leaf [0,1,10,11,12,13] [4,5,6,15,2,3] 0 0) (.split 13 1 (.leaf [0,9,10,2,7,8] [4,13,1] 0 0) (.split 13 2 d1261 (.split 13 3 (.leaf [0,1,2,7,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,2,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,10,11,12,13,6] [4,5,14,15,2,3] 0 0) (.split 13 7 (.leaf [0,1,10,11,12,13,7,8] [4,5,6,15,2,3] 0 0) (.split 13 8 (.leaf [0,1,2,7,16] [4,13,8,9,10,11,3] 0 0) (.split 13 9 (.leaf [0,1,2,7,8] [4,13,9,10,11,3] 0 0) (.split 13 10 (.leaf [0,1,2,7,8] [4,13,10,11,3] 0 0) (.split 13 11 (.leaf [0,1,2,7,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,2,7,8] [4,13,12] 0 0) (.split 13 15 l1114 (.split 13 16 l1244 (.dead 13)))))))))))))))
noncomputable def d1285 : Cert := (.split 14 0 (.leaf [0,1,10,11,12,13,14] [4,5,6,15,2,3] 0 0) (.split 14 1 (.leaf [0,9,10,2,7,8] [4,5,14,1] 0 0) (.split 14 2 d1273 (.split 14 3 (.leaf [0,1,2,7,8] [4,5,14,3] 0 0) (.split 14 4 (.leaf [0,1,2,7,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,2,7,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,1,10,11,12,13,14,7,8] [4,5,6,15,2,3] 0 0) (.split 14 8 (.leaf [0,1,2,7,16] [4,5,14,8,9,10,11,3] 0 0) (.split 14 9 (.leaf [0,1,2,7,8] [4,5,14,9,10,11,3] 0 0) (.split 14 10 (.leaf [0,1,2,7,8] [4,5,14,10,11,3] 0 0) (.split 14 11 (.leaf [0,1,2,7,8] [4,5,14,11,3] 0 0) (.split 14 12 (.leaf [0,1,2,7,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,2,7,8] [4,13,14] 0 1) (.split 14 16 l1247 (.dead 14)))))))))))))))
noncomputable def d1297 : Cert := (.split 15 0 d1157 (.split 15 1 l1197 (.split 15 2 d1285 (.split 15 3 l1198 (.split 15 4 l1199 (.split 15 5 l1200 (.split 15 6 l1201 (.split 15 8 l1202 (.split 15 9 l1203 (.split 15 10 l1204 (.split 15 11 l1205 (.split 15 12 l1206 (.split 15 13 l1207 (.split 15 14 l1208 (.dead 15)))))))))))))))
noncomputable def d1330 : Cert := (.split 15 0 l448 (.split 15 1 l1197 (.split 15 2 l1248 (.split 15 3 l1198 (.split 15 4 l1199 (.split 15 5 l1200 (.split 15 6 l1201 (.split 15 8 l1202 (.split 15 9 l1203 (.split 15 10 l1204 (.split 15 11 l1205 (.split 15 12 l1206 (.split 15 13 l1207 (.split 15 14 l1208 (.dead 15)))))))))))))))
noncomputable def d1338 : Cert := (.split 16 1 l1209 (.split 16 2 l1265 (.split 16 3 l1210 (.split 16 4 l1211 (.split 16 5 l1212 (.split 16 6 l1213 (.split 16 7 d1330 (.split 16 9 l1214 (.split 16 10 l1215 (.split 16 11 l1216 (.split 16 12 l1217 (.split 16 13 l1218 (.split 16 14 l1219 (.split 16 15 l1220 (.dead 16)))))))))))))))
noncomputable def d1339 : Cert := (.split 6 0 d1297 (.split 6 1 l35 (.split 6 2 l36 (.split 6 3 l37 (.split 6 4 l38 (.split 6 5 l39 (.split 6 8 (.leaf [0,1,2,7,16] [4,5,6,8,9,10,11,3] 0 0) (.split 6 9 (.leaf [0,1,2,7,8] [4,5,6,9,10,11,3] 0 0) (.split 6 10 (.leaf [0,1,2,7,8] [4,5,6,10,11,3] 0 0) (.split 6 11 (.leaf [0,1,2,7,8] [4,5,6,11,3] 0 0) (.split 6 12 (.leaf [0,1,2,7,8] [4,5,6,12] 0 0) (.split 6 13 (.leaf [0,1,2,7,8] [4,5,6,13] 0 1) (.split 6 14 (.leaf [0,1,2,7,8] [4,5,6,14] 0 2) (.split 6 16 d1338 (.dead 6)))))))))))))))
noncomputable def d1370 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1385 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1389 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1370 (.split 10 13 d1385 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1418 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1433 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1437 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1418 (.split 10 13 d1433 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1445 : Cert := (.split 4 0 d1389 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l1353 (.split 4 7 l1351 (.split 4 8 d1437 (.split 4 9 l1266 (.split 4 10 l1267 (.split 4 11 l1268 (.split 4 12 l1269 (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1474 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1489 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1493 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1474 (.split 10 13 d1489 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1522 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1537 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1541 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1522 (.split 10 13 d1537 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1549 : Cert := (.split 4 0 d1493 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l1360 (.split 4 7 l1351 (.split 4 8 d1541 (.split 4 9 l1266 (.split 4 10 l1267 (.split 4 11 l1268 (.split 4 12 l1269 (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1557 : Cert := (.split 5 0 d1445 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,10,11,12,13,14,6] [4,5,7,16,2,3] 0 0) (.split 5 8 d1549 (.split 5 9 l1270 (.split 5 10 l1271 (.split 5 11 l1272 (.split 5 12 l1273 (.split 5 13 l1274 (.split 5 15 l1144 (.split 5 16 l1159 (.dead 5)))))))))))))))
noncomputable def d1586 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1601 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1605 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1586 (.split 10 13 d1601 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1634 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1649 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1653 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1634 (.split 10 13 d1649 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1661 : Cert := (.split 4 0 d1605 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l1353 (.split 4 7 l1361 (.split 4 8 d1653 (.split 4 9 l1266 (.split 4 10 l1267 (.split 4 11 l1268 (.split 4 12 l1269 (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1690 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1705 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1709 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1690 (.split 10 13 d1705 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1738 : Cert := (.split 11 0 l1331 (.split 11 1 l1332 (.split 11 2 l968 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l229 (.split 11 14 l923 (.split 11 15 l1099 (.split 11 16 l1230 (.dead 11)))))))))))))))
noncomputable def d1753 : Cert := (.split 12 0 l1333 (.split 12 1 l1334 (.split 12 2 l961 (.split 12 3 l1359 (.split 12 5 l1335 (.split 12 6 l1336 (.split 12 7 l1337 (.split 12 8 l1338 (.split 12 9 l1339 (.split 12 10 l1340 (.split 12 11 l1341 (.split 12 14 l935 (.split 12 15 l1110 (.split 12 16 l1240 (.dead 12)))))))))))))))
noncomputable def d1757 : Cert := (.split 10 0 l1329 (.split 10 1 l1330 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 d1738 (.split 10 13 d1753 (.split 10 14 l918 (.split 10 15 l1095 (.split 10 16 l1227 (.dead 10)))))))))))))))
noncomputable def d1765 : Cert := (.split 4 0 d1709 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l1360 (.split 4 7 l1361 (.split 4 8 d1757 (.split 4 9 l1266 (.split 4 10 l1267 (.split 4 11 l1268 (.split 4 12 l1269 (.split 4 14 l991 (.split 4 15 l1009 (.split 4 16 l1026 (.dead 4)))))))))))))))
noncomputable def d1773 : Cert := (.split 5 0 d1661 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,10,11,12,13,14,6,8] [4,5,7,16,2,3] 0 0) (.split 5 8 d1765 (.split 5 9 l1270 (.split 5 10 l1271 (.split 5 11 l1272 (.split 5 12 l1273 (.split 5 13 l1274 (.split 5 15 l1144 (.split 5 16 l1159 (.dead 5)))))))))))))))
noncomputable def d1781 : Cert := (.split 6 0 d1557 (.split 6 1 l35 (.split 6 2 l36 (.split 6 3 l37 (.split 6 4 l38 (.split 6 5 l39 (.split 6 8 d1773 (.split 6 9 (.leaf [0,1,2,8] [4,5,6,9,10,11,3] 0 0) (.split 6 10 (.leaf [0,1,2,8] [4,5,6,10,11,3] 0 0) (.split 6 11 (.leaf [0,1,2,8] [4,5,6,11,3] 0 0) (.split 6 12 (.leaf [0,1,2,8] [4,5,6,12] 0 0) (.split 6 13 (.leaf [0,1,2,8] [4,5,6,13] 0 1) (.split 6 14 (.leaf [0,1,2,8] [4,5,6,14] 0 2) (.split 6 16 l1265 (.dead 6)))))))))))))))
noncomputable def d1793 : Cert := (.split 13 0 (.leaf [0,1,10,11,12,13] [4,5,6,7,16,2,3] 0 0) (.split 13 1 (.leaf [0,9,10,2,8] [4,13,1] 0 0) (.split 13 2 d1781 (.split 13 3 (.leaf [0,1,2,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,2,8] [4,13] 0 0) (.split 13 6 (.leaf [0,1,10,11,12,13,6,7] [4,5,14,15,16,2,3] 0 0) (.split 13 7 (.leaf [0,1,10,11,12,13,7] [4,5,6,15,16,2,3] 0 0) (.split 13 8 (.leaf [0,1,10,11,12,13,8] [4,5,6,7,16,2,3] 0 0) (.split 13 9 (.leaf [0,1,2,8] [4,13,9,10,11,3] 0 0) (.split 13 10 (.leaf [0,1,2,8] [4,13,10,11,3] 0 0) (.split 13 11 (.leaf [0,1,2,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,2,8] [4,13,12] 0 0) (.split 13 15 l1114 (.split 13 16 l1244 (.dead 13)))))))))))))))
noncomputable def d1805 : Cert := (.split 14 0 (.leaf [0,1,10,11,12,13,14] [4,5,6,7,16,2,3] 0 0) (.split 14 1 (.leaf [0,9,10,2,8] [4,5,14,1] 0 0) (.split 14 2 d1793 (.split 14 3 (.leaf [0,1,2,8] [4,5,14,3] 0 0) (.split 14 4 (.leaf [0,1,2,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,2,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,1,10,11,12,13,14,7] [4,5,6,15,16,2,3] 0 0) (.split 14 8 (.leaf [0,1,10,11,12,13,14,8] [4,5,6,7,16,2,3] 0 0) (.split 14 9 (.leaf [0,1,2,8] [4,5,14,9,10,11,3] 0 0) (.split 14 10 (.leaf [0,1,2,8] [4,5,14,10,11,3] 0 0) (.split 14 11 (.leaf [0,1,2,8] [4,5,14,11,3] 0 0) (.split 14 12 (.leaf [0,1,2,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,2,8] [4,13,14] 0 1) (.split 14 16 l1247 (.dead 14)))))))))))))))
noncomputable def d1817 : Cert := (.split 15 0 (.leaf [0,1,10,11,12,13,14,15] [4,5,6,7,16,2,3] 0 0) (.split 15 1 (.leaf [0,9,10,2,8] [4,5,6,15,1] 0 0) (.split 15 2 d1805 (.split 15 3 (.leaf [0,1,2,8] [4,5,6,15,3] 0 0) (.split 15 4 (.leaf [0,1,2,8] [4,5,6,15] 0 0) (.split 15 5 (.leaf [0,1,2,8] [4,5,6,15] 0 1) (.split 15 6 (.leaf [0,1,2,8] [4,5,6,15] 0 2) (.split 15 8 (.leaf [0,1,10,11,12,13,14,15,8] [4,5,6,7,16,2,3] 0 0) (.split 15 9 (.leaf [0,1,2,8] [4,5,6,15,9,10,11,3] 0 0) (.split 15 10 (.leaf [0,1,2,8] [4,5,6,15,10,11,3] 0 0) (.split 15 11 (.leaf [0,1,2,8] [4,5,6,15,11,3] 0 0) (.split 15 12 (.leaf [0,1,2,8] [4,5,6,15,12] 0 0) (.split 15 13 (.leaf [0,1,2,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,1,2,8] [4,5,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d1830 : Cert := (.split 16 1 (.leaf [0,9,10,2,8] [4,5,6,7,16,1] 0 0) (.split 16 2 d1817 (.split 16 3 (.leaf [0,1,2,8] [4,5,6,7,16,3] 0 0) (.split 16 4 (.leaf [0,1,2,8] [4,5,6,7,16] 0 0) (.split 16 5 (.leaf [0,1,2,8] [4,5,6,7,16] 0 1) (.split 16 6 (.leaf [0,1,2,8] [4,5,6,7,16] 0 2) (.split 16 7 (.leaf [0,1,2,8] [4,5,6,7,16] 0 3) (.split 16 9 (.leaf [0,1,2,8] [4,5,6,7,16,9,10,11,3] 0 0) (.split 16 10 (.leaf [0,1,2,8] [4,5,6,7,16,10,11,3] 0 0) (.split 16 11 (.leaf [0,1,2,8] [4,5,6,7,16,11,3] 0 0) (.split 16 12 (.leaf [0,1,2,8] [4,5,6,7,16,12] 0 0) (.split 16 13 (.leaf [0,1,2,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,1,2,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,1,2,8] [4,5,6,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d1844 : Cert := (.split 7 0 d1830 (.split 7 1 l40 (.split 7 2 l41 (.split 7 3 l42 (.split 7 4 l43 (.split 7 5 l44 (.split 7 6 l45 (.split 7 9 (.leaf [0,1,2,8] [4,5,6,7,9,10,11,3] 0 0) (.split 7 10 (.leaf [0,1,2,8] [4,5,6,7,10,11,3] 0 0) (.split 7 11 (.leaf [0,1,2,8] [4,5,6,7,11,3] 0 0) (.split 7 12 (.leaf [0,1,2,8] [4,5,6,7,12] 0 0) (.split 7 13 (.leaf [0,1,2,8] [4,5,6,7,13] 0 1) (.split 7 14 (.leaf [0,1,2,8] [4,5,6,7,14] 0 2) (.split 7 15 (.leaf [0,1,2,8] [4,5,6,7,15] 0 3) (.dead 7)))))))))))))))
noncomputable def d1859 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 (.leaf [0,1,2,9] [4,5,6,7,8,10,11,3] 1 0) (.split 8 11 (.leaf [0,1,2,9] [4,5,6,7,8,11,3] 1 0) (.split 8 12 (.leaf [0,1,2,9] [4,5,6,7,8,12] 1 0) (.split 8 13 (.leaf [0,1,2,9] [4,5,6,7,8,13] 1 1) (.split 8 14 (.leaf [0,1,2,9] [4,5,6,7,8,14] 1 2) (.split 8 15 (.leaf [0,1,2,9] [4,5,6,7,8,15] 1 3) (.split 8 16 (.leaf [0,1,2,9] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d1881 : Cert := (.split 9 0 (.leaf [0,9] [4,5,6,7,8,10,2] 0 5) (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,1,2,10] [4,5,6,7,8,9,11,3] 2 0) (.split 9 12 (.leaf [0,1,2,10] [4,5,6,7,8,9,12] 2 0) (.split 9 13 (.leaf [0,1,2,10] [4,5,6,7,8,9,13] 2 1) (.split 9 14 (.leaf [0,1,2,10] [4,5,6,7,8,9,14] 2 2) (.split 9 15 (.leaf [0,1,2,10] [4,5,6,7,8,9,15] 2 3) (.split 9 16 (.leaf [0,1,2,10] [4,5,6,7,8,9,16] 2 4) (.dead 9)))))))))))))))
noncomputable def d1888 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d1881 (.split 8 11 (.leaf [0,1,2,10] [4,5,6,7,8,11,3] 2 0) (.split 8 12 (.leaf [0,1,2,10] [4,5,6,7,8,12] 2 0) (.split 8 13 (.leaf [0,1,2,10] [4,5,6,7,8,13] 2 1) (.split 8 14 (.leaf [0,1,2,10] [4,5,6,7,8,14] 2 2) (.split 8 15 (.leaf [0,1,2,10] [4,5,6,7,8,15] 2 3) (.split 8 16 (.leaf [0,1,2,10] [4,5,6,7,8,16] 2 4) (.dead 8)))))))))))))))
noncomputable def d1894 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 d706 (.split 2 5 d931 (.split 2 6 d1142 (.split 2 7 d1339 (.split 2 8 d1844 (.split 2 9 d1859 (.split 2 10 d1888 (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d1909 : Cert := (.split 16 1 (.leaf [0,9,10,11,12,13] [4,5,6,7,16,1] 0 1) (.split 16 2 l1526 (.split 16 3 l1527 (.split 16 4 l1528 (.split 16 5 l181 (.split 16 6 l182 (.split 16 7 l183 (.split 16 9 l1529 (.split 16 10 l1530 (.split 16 11 l1531 (.split 16 12 l1532 (.split 16 13 l1533 (.split 16 14 l1534 (.split 16 15 l1535 (.dead 16)))))))))))))))
noncomputable def d1939 : Cert := (.split 9 0 (.leaf [0,9] [4,13,1,2,3] 0 0) (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,9,11,12,13,14,15,16] [4,5,6,7,8,10,2] 0 1) (.split 9 12 l1606 (.split 9 13 l1601 (.split 9 14 l1546 (.split 9 15 (.leaf [0,9,15,16] [4,13,1,2,3] 0 0) (.split 9 16 (.leaf [0,9,16] [4,13,1,2,3] 0 0) (.dead 9)))))))))))))))
noncomputable def d1946 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d1939 (.split 8 11 (.leaf [0,9,10,2,3,12,13,14,15,16] [4,5,6,7,8,11,1] 0 1) (.split 8 12 l1605 (.split 8 13 l1600 (.split 8 14 l1542 (.split 8 15 (.leaf [0,1,2,3,12,13] [4,5,6,7,8,15] 1 3) (.split 8 16 (.leaf [0,1,2,3,12,13] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d1959 : Cert := (.split 11 0 (.leaf [0,9,10,11] [4,13,1,2,3] 0 0) (.split 11 1 d1946 (.split 11 2 (.leaf [0,9,10,2,11] [4,5,6,7,16,1] 3 1) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l1603 (.split 11 14 l1554 (.split 11 15 (.leaf [0,1,2,3,12,13] [4,5,6,7,8,9,10,11,15] 1 3) (.split 11 16 (.leaf [0,9,10,11,16] [4,13,1,2,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d1972 : Cert := (.split 12 0 (.leaf [0,9,10,11,12] [4,13,1,2,3] 0 0) (.split 12 1 d1959 (.split 12 2 (.leaf [0,9,10,2,3,12] [4,5,6,7,16,1] 3 1) (.split 12 3 (.leaf [0,9,10,2,3,12] [4,5,6,7,16,1] 4 1) (.split 12 5 (.leaf [0,9,10,11,12,5,6,7,8] [4,13,1,2,3] 0 0) (.split 12 6 (.leaf [0,9,10,11,12,6,7,8] [4,13,1,2,3] 0 0) (.split 12 7 (.leaf [0,9,10,11,12,7,8] [4,13,1,2,3] 0 0) (.split 12 8 (.leaf [0,9,10,11,12,8] [4,13,1,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,13,1,2,3] 1 0) (.split 12 10 (.leaf [0,9,10,11,12] [4,13,1,2,3] 2 0) (.split 12 11 (.leaf [0,9,10,11,12] [4,13,1,2,3] 3 0) (.split 12 14 l1565 (.split 12 15 (.leaf [0,9,10,11,12,15,16] [4,13,1,2,3] 0 0) (.split 12 16 (.leaf [0,9,10,11,12,16] [4,13,1,2,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d1983 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 (.leaf [0,9,10,11,3,5,6,7,8] [4,13,1,2] 0 0) (.split 2 5 d1972 (.split 2 6 (.leaf [0,9,10,2,6,7,8] [4,5,14,15,16,1] 0 1) (.split 2 7 (.leaf [0,9,10,2,7,8] [4,5,6,15,16,1] 0 1) (.split 2 8 (.leaf [0,9,10,2,8] [4,5,6,7,16,1] 0 1) (.split 2 9 (.leaf [0,9,10,2] [4,5,6,7,16,1] 1 1) (.split 2 10 (.leaf [0,9,10,2] [4,5,6,7,16,1] 2 1) (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d1994 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 d1983 (.split 3 6 (.leaf [0,9,10,2,3,6,7,8] [4,5,14,15,16,1] 0 1) (.split 3 7 (.leaf [0,9,10,2,3,7,8] [4,5,6,15,16,1] 0 1) (.split 3 8 (.leaf [0,9,10,2,3,8] [4,5,6,7,16,1] 0 1) (.split 3 9 (.leaf [0,9,10,2,3] [4,5,6,7,16,1] 1 1) (.split 3 10 (.leaf [0,9,10,2,3] [4,5,6,7,16,1] 2 1) (.split 3 11 (.leaf [0,9,10,11,3] [4,5,6,7,16,1] 3 1) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d2008 : Cert := (.split 16 1 d1994 (.split 16 2 l1526 (.split 16 3 l1527 (.split 16 4 l1528 (.split 16 5 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 1 1) (.split 16 6 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 1 2) (.split 16 7 (.leaf [0,1,2,3,12,13] [4,5,6,7,16] 1 3) (.split 16 9 l1529 (.split 16 10 l1530 (.split 16 11 l1531 (.split 16 12 l1532 (.split 16 13 l1533 (.split 16 14 l1534 (.split 16 15 l1535 (.dead 16)))))))))))))))
noncomputable def d2033 : Cert := (.split 14 0 (.leaf [0,1,5,14] [4,13,15,7,8,9,10,2,3] 0 0) (.split 14 1 (.leaf [0,1,5,14] [4,13,15,7,8,9,10,2,3] 1 0) (.split 14 2 l1506 (.split 14 3 l1507 (.split 14 4 l1508 (.split 14 5 l1616 (.split 14 7 l1509 (.split 14 8 l1510 (.split 14 9 l1511 (.split 14 10 l1512 (.split 14 11 l1513 (.split 14 12 l1514 (.split 14 13 l1515 (.split 14 16 (.leaf [0,1,5,14,16] [4,13,15,7,8,9,10,2,3] 0 0) (.dead 14)))))))))))))))
noncomputable def d2048 : Cert := (.split 15 0 (.leaf [0,1,5,6,15] [4,13,16,8,9,10,2,3] 0 0) (.split 15 1 (.leaf [0,1,5,6,15] [4,13,16,8,9,10,2,3] 1 0) (.split 15 2 l1516 (.split 15 3 l1517 (.split 15 4 l1518 (.split 15 5 (.leaf [0,1,5,6,15] [4,13,16,8,9,10,2,3] 2 0) (.split 15 6 (.leaf [0,1,5,6,15] [4,13,16,8,9,10,2,3] 3 0) (.split 15 8 l1519 (.split 15 9 l1520 (.split 15 10 l1521 (.split 15 11 l1522 (.split 15 12 l1523 (.split 15 13 l1524 (.split 15 14 l1525 (.dead 15)))))))))))))))
noncomputable def d2049 : Cert := (.split 13 0 d1909 (.split 13 1 d2008 (.split 13 2 l1496 (.split 13 3 l1497 (.split 13 4 l1498 (.split 13 6 l1499 (.split 13 7 l1500 (.split 13 8 l1501 (.split 13 9 l1502 (.split 13 10 l1503 (.split 13 11 l1504 (.split 13 12 l1505 (.split 13 15 d2033 (.split 13 16 d2048 (.dead 13)))))))))))))))
noncomputable def d2074 : Cert := (.split 16 1 l1637 (.split 16 2 l1526 (.split 16 3 l1527 (.split 16 4 l1528 (.split 16 5 l276 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l1529 (.split 16 10 l1530 (.split 16 11 l1531 (.split 16 12 l1532 (.split 16 13 l1533 (.split 16 14 l1534 (.split 16 15 l1535 (.dead 16)))))))))))))))
noncomputable def d2093 : Cert := (.split 13 0 l176 (.split 13 1 (.leaf [0,1,2,3,12,13] [4,5,14] 1 1) (.split 13 2 l1496 (.split 13 3 l1497 (.split 13 4 l1498 (.split 13 6 l1499 (.split 13 7 l1500 (.split 13 8 l1501 (.split 13 9 l1502 (.split 13 10 l1503 (.split 13 11 l1504 (.split 13 12 l1505 (.split 13 15 l1616 (.split 13 16 (.leaf [0,1,5,14] [4,13,16,8,9,10,2,3] 2 0) (.dead 13)))))))))))))))
noncomputable def d2115 : Cert := (.split 15 0 (.leaf [0,1,5,6,15] [4,14,16,8,9,10,2,3] 0 0) (.split 15 1 (.leaf [0,9,10,11,12,13,5,6,7,8] [4,14,15,1,2,3] 0 0) (.split 15 2 l1516 (.split 15 3 l1517 (.split 15 4 l1518 (.split 15 5 (.leaf [0,1,5,6,15] [4,14,16,8,9,10,2,3] 2 0) (.split 15 6 (.leaf [0,1,5,6,15] [4,14,16,8,9,10,2,3] 3 0) (.split 15 8 l1519 (.split 15 9 l1520 (.split 15 10 l1521 (.split 15 11 l1522 (.split 15 12 l1523 (.split 15 13 l1524 (.split 15 14 l1525 (.dead 15)))))))))))))))
noncomputable def d2116 : Cert := (.split 14 0 d2074 (.split 14 1 (.leaf [0,9,10,11,12,13,5,6,7,8] [4,14,1,2,3] 0 0) (.split 14 2 l1506 (.split 14 3 l1507 (.split 14 4 l1508 (.split 14 5 d2093 (.split 14 7 l1509 (.split 14 8 l1510 (.split 14 9 l1511 (.split 14 10 l1512 (.split 14 11 l1513 (.split 14 12 l1514 (.split 14 13 l1515 (.split 14 16 d2115 (.dead 14)))))))))))))))
noncomputable def d2131 : Cert := (.split 14 0 (.leaf [0,1,5,14] [4,15,7,8,9,10,2,3] 0 0) (.split 14 1 (.leaf [0,1,5,14] [4,15,7,8,9,10,2,3] 1 0) (.split 14 2 l1506 (.split 14 3 l1507 (.split 14 4 l1508 (.split 14 5 (.leaf [0,1,5,14] [4,15,7,8,9,10,2,3] 2 0) (.split 14 7 l1509 (.split 14 8 l1510 (.split 14 9 l1511 (.split 14 10 l1512 (.split 14 11 l1513 (.split 14 12 l1514 (.split 14 13 l1515 (.split 14 16 (.leaf [0,1,5,14,16] [4,15,7,8,9,10,2,3] 0 0) (.dead 14)))))))))))))))
noncomputable def d2146 : Cert := (.split 15 0 (.leaf [0,1,5,6,15] [4,16,8,9,10,2,3] 0 0) (.split 15 1 (.leaf [0,1,5,6,15] [4,16,8,9,10,2,3] 1 0) (.split 15 2 l1516 (.split 15 3 l1517 (.split 15 4 l1518 (.split 15 5 (.leaf [0,1,5,6,15] [4,16,8,9,10,2,3] 2 0) (.split 15 6 (.leaf [0,1,5,6,15] [4,16,8,9,10,2,3] 3 0) (.split 15 8 l1519 (.split 15 9 l1520 (.split 15 10 l1521 (.split 15 11 l1522 (.split 15 12 l1523 (.split 15 13 l1524 (.split 15 14 l1525 (.dead 15)))))))))))))))
noncomputable def d2147 : Cert := (.split 4 0 d2049 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,1,5,14,15,16] [4,6,7,8,9,10,2,3] 0 0) (.split 4 7 (.leaf [0,1,5,6,15,16] [4,7,8,9,10,2,3] 0 0) (.split 4 8 (.leaf [0,1,5,6,7,16] [4,8,9,10,2,3] 0 0) (.split 4 9 (.leaf [0,1,5,6,7,8] [4,9,10,2,3] 0 0) (.split 4 10 (.leaf [0,1,5,6,7,8] [4,10,2,3] 0 0) (.split 4 11 (.leaf [0,1,5,6,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,5,6,7,8] [4,12] 0 0) (.split 4 14 d2116 (.split 4 15 d2131 (.split 4 16 d2146 (.dead 4)))))))))))))))
noncomputable def d2162 : Cert := (.split 16 1 (.leaf [0,9,10,11,12,13,14] [4,5,6,7,16,1] 0 2) (.split 16 2 l1726 (.split 16 3 l1727 (.split 16 4 l1728 (.split 16 5 l1729 (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 l1730 (.split 16 10 l1731 (.split 16 11 l1732 (.split 16 12 l1733 (.split 16 13 l1734 (.split 16 14 l1735 (.split 16 15 l1736 (.dead 16)))))))))))))))
noncomputable def d2195 : Cert := (.split 9 0 (.leaf [0,9] [4,5,14,1,2,3] 0 0) (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,9,11,12,13,14,15,16] [4,5,6,7,8,10,2] 0 2) (.split 9 12 l1606 (.split 9 13 l1601 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 (.leaf [0,9,16] [4,5,14,1,2,3] 0 0) (.dead 9)))))))))))))))
noncomputable def d2202 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d2195 (.split 8 11 (.leaf [0,9,10,2,3,12,13,14,15,16] [4,5,6,7,8,11,1] 0 2) (.split 8 12 l1605 (.split 8 13 l1600 (.split 8 14 l1542 (.split 8 15 l1740 (.split 8 16 (.leaf [0,1,2,3,12,13,14] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d2215 : Cert := (.split 11 0 (.leaf [0,9,10,11] [4,5,14,1,2,3] 0 0) (.split 11 1 d2202 (.split 11 2 (.leaf [0,9,10,2,11] [4,5,6,7,16,1] 3 2) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l1603 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 (.leaf [0,9,10,11,16] [4,5,14,1,2,3] 0 0) (.dead 11)))))))))))))))
noncomputable def d2228 : Cert := (.split 12 0 (.leaf [0,9,10,11,12] [4,5,14,1,2,3] 0 0) (.split 12 1 d2215 (.split 12 2 (.leaf [0,9,10,2,3,12] [4,5,6,7,16,1] 3 2) (.split 12 3 (.leaf [0,9,10,2,3,12] [4,5,6,7,16,1] 4 2) (.split 12 5 (.leaf [0,9,10,11,12,5] [4,13,14,1,2,3] 0 0) (.split 12 6 (.leaf [0,9,10,11,12,6,7,8] [4,5,14,1,2,3] 0 0) (.split 12 7 (.leaf [0,9,10,11,12,7,8] [4,5,14,1,2,3] 0 0) (.split 12 8 (.leaf [0,9,10,11,12,8] [4,5,14,1,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,14,1,2,3] 1 0) (.split 12 10 (.leaf [0,9,10,11,12] [4,5,14,1,2,3] 2 0) (.split 12 11 (.leaf [0,9,10,11,12] [4,5,14,1,2,3] 3 0) (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 (.leaf [0,9,10,11,12,16] [4,5,14,1,2,3] 0 0) (.dead 12)))))))))))))))
noncomputable def d2242 : Cert := (.split 4 0 d2228 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,9,10,11,12,13,5] [4,6,7,16,1] 0 1) (.split 4 7 (.leaf [0,1,6,15,16] [4,7,8,9,10,2,3] 0 0) (.split 4 8 (.leaf [0,1,6,7,16] [4,8,9,10,2,3] 0 0) (.split 4 9 (.leaf [0,1,6,7,8] [4,9,10,2,3] 0 0) (.split 4 10 (.leaf [0,1,6,7,8] [4,10,2,3] 0 0) (.split 4 11 (.leaf [0,1,6,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,6,7,8] [4,12] 0 0) (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d2252 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 (.leaf [0,9,10,11,3,6,7,8] [4,13,1,2] 0 0) (.split 2 5 (.leaf [0,1,2,5] [4,13,14,6,7,8,9,10,11,3] 0 0) (.split 2 6 d2242 (.split 2 7 (.leaf [0,9,10,2,7,8] [4,5,6,15,16,1] 0 2) (.split 2 8 (.leaf [0,9,10,2,8] [4,5,6,7,16,1] 0 2) (.split 2 9 (.leaf [0,9,10,2] [4,5,6,7,16,1] 1 2) (.split 2 10 (.leaf [0,9,10,2] [4,5,6,7,16,1] 2 2) (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d2262 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 l114 (.split 3 6 d2252 (.split 3 7 (.leaf [0,9,10,2,3,7,8] [4,5,6,15,16,1] 0 2) (.split 3 8 (.leaf [0,9,10,2,3,8] [4,5,6,7,16,1] 0 2) (.split 3 9 (.leaf [0,9,10,2,3] [4,5,6,7,16,1] 1 2) (.split 3 10 (.leaf [0,9,10,2,3] [4,5,6,7,16,1] 2 2) (.split 3 11 (.leaf [0,9,10,11,3] [4,5,6,7,16,1] 3 2) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d2276 : Cert := (.split 16 1 d2262 (.split 16 2 l1726 (.split 16 3 l1727 (.split 16 4 l1728 (.split 16 5 l1729 (.split 16 6 (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 1 2) (.split 16 7 (.leaf [0,1,2,3,12,13,14] [4,5,6,7,16] 1 3) (.split 16 9 l1730 (.split 16 10 l1731 (.split 16 11 l1732 (.split 16 12 l1733 (.split 16 13 l1734 (.split 16 14 l1735 (.split 16 15 l1736 (.dead 16)))))))))))))))
noncomputable def d2289 : Cert := (.split 13 0 (.leaf [0,9,10,11,12,13] [4,5,14,1,2,3] 0 0) (.split 13 1 d2276 (.split 13 2 (.leaf [0,1,6,7,8] [4,13,2,3] 0 0) (.split 13 3 (.leaf [0,1,6,7,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,6,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,9,10,11,12,13,6,7,8] [4,5,14,1,2,3] 0 0) (.split 13 7 (.leaf [0,1,6,15,16] [4,13,7,8,9,10,2,3] 0 0) (.split 13 8 (.leaf [0,1,6,7,16] [4,13,8,9,10,2,3] 0 0) (.split 13 9 (.leaf [0,1,6,7,8] [4,13,9,10,2,3] 0 0) (.split 13 10 (.leaf [0,1,6,7,8] [4,13,10,2,3] 0 0) (.split 13 11 (.leaf [0,1,6,7,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,6,7,8] [4,13,12] 0 0) (.split 13 15 l1763 (.split 13 16 (.leaf [0,9,10,11,12,13,16] [4,5,14,1,2,3] 0 0) (.dead 13)))))))))))))))
noncomputable def d2315 : Cert := (.split 15 0 (.leaf [0,1,6,15] [4,5,14,16,8,9,10,2,3] 0 0) (.split 15 1 (.leaf [0,1,6,15] [4,5,14,16,8,9,10,2,3] 1 0) (.split 15 2 l1715 (.split 15 3 l1716 (.split 15 4 l1717 (.split 15 5 l1718 (.split 15 6 l1796 (.split 15 8 l1719 (.split 15 9 l1720 (.split 15 10 l1721 (.split 15 11 l1722 (.split 15 12 l1723 (.split 15 13 l1724 (.split 15 14 l1725 (.dead 15)))))))))))))))
noncomputable def d2316 : Cert := (.split 14 0 d2162 (.split 14 1 d2289 (.split 14 2 l1704 (.split 14 3 l1705 (.split 14 4 l1706 (.split 14 5 l1707 (.split 14 7 l1708 (.split 14 8 l1709 (.split 14 9 l1710 (.split 14 10 l1711 (.split 14 11 l1712 (.split 14 12 l1713 (.split 14 13 l1714 (.split 14 16 d2315 (.dead 14)))))))))))))))
noncomputable def d2342 : Cert := (.split 16 1 l1806 (.split 16 2 l1726 (.split 16 3 l1727 (.split 16 4 l1728 (.split 16 5 l1729 (.split 16 6 l447 (.split 16 7 l448 (.split 16 9 l1730 (.split 16 10 l1731 (.split 16 11 l1732 (.split 16 12 l1733 (.split 16 13 l1734 (.split 16 14 l1735 (.split 16 15 l1736 (.dead 16)))))))))))))))
noncomputable def d2362 : Cert := (.split 14 0 l275 (.split 14 1 (.leaf [0,1,2,3,12,13,14] [4,5,6,15] 1 2) (.split 14 2 l1704 (.split 14 3 l1705 (.split 14 4 l1706 (.split 14 5 l1707 (.split 14 7 l1708 (.split 14 8 l1709 (.split 14 9 l1710 (.split 14 10 l1711 (.split 14 11 l1712 (.split 14 12 l1713 (.split 14 13 l1714 (.split 14 16 l1796 (.dead 14)))))))))))))))
noncomputable def d2370 : Cert := (.split 15 0 d2342 (.split 15 1 (.leaf [0,9,10,11,12,13,14,6,7,8] [4,5,15,1,2,3] 0 0) (.split 15 2 l1715 (.split 15 3 l1716 (.split 15 4 l1717 (.split 15 5 l1718 (.split 15 6 d2362 (.split 15 8 l1719 (.split 15 9 l1720 (.split 15 10 l1721 (.split 15 11 l1722 (.split 15 12 l1723 (.split 15 13 l1724 (.split 15 14 l1725 (.dead 15)))))))))))))))
noncomputable def d2385 : Cert := (.split 15 0 (.leaf [0,1,6,15] [4,5,16,8,9,10,2,3] 0 0) (.split 15 1 (.leaf [0,1,6,15] [4,5,16,8,9,10,2,3] 1 0) (.split 15 2 l1715 (.split 15 3 l1716 (.split 15 4 l1717 (.split 15 5 l1718 (.split 15 6 (.leaf [0,1,6,15] [4,5,16,8,9,10,2,3] 2 0) (.split 15 8 l1719 (.split 15 9 l1720 (.split 15 10 l1721 (.split 15 11 l1722 (.split 15 12 l1723 (.split 15 13 l1724 (.split 15 14 l1725 (.dead 15)))))))))))))))
noncomputable def d2386 : Cert := (.split 5 0 d2316 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,1,6,15,16] [4,5,7,8,9,10,2,3] 0 0) (.split 5 8 (.leaf [0,1,6,7,16] [4,5,8,9,10,2,3] 0 0) (.split 5 9 (.leaf [0,1,6,7,8] [4,5,9,10,2,3] 0 0) (.split 5 10 (.leaf [0,1,6,7,8] [4,5,10,2,3] 0 0) (.split 5 11 (.leaf [0,1,6,7,8] [4,5,11,3] 0 0) (.split 5 12 (.leaf [0,1,6,7,8] [4,5,12] 0 0) (.split 5 13 (.leaf [0,1,6,7,8] [4,5,13] 0 1) (.split 5 15 d2370 (.split 5 16 d2385 (.dead 5)))))))))))))))
noncomputable def d2401 : Cert := (.split 16 1 (.leaf [0,9,10,11,12,13,14,15] [4,5,6,7,16,1] 0 3) (.split 16 2 l1873 (.split 16 3 l1874 (.split 16 4 l1875 (.split 16 5 l1876 (.split 16 6 l1877 (.split 16 7 l448 (.split 16 9 l1878 (.split 16 10 l1879 (.split 16 11 l1880 (.split 16 12 l1881 (.split 16 13 l1882 (.split 16 14 l1883 (.split 16 15 l1884 (.dead 16)))))))))))))))
noncomputable def d2437 : Cert := (.split 9 0 (.leaf [0,9] [4,5,6,15,1,2,3] 0 0) (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 (.leaf [0,9,11,12,13,14,15,16] [4,5,6,7,8,10,2] 0 3) (.split 9 12 l1606 (.split 9 13 l1601 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2444 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 d2437 (.split 8 11 (.leaf [0,9,10,2,3,12,13,14,15,16] [4,5,6,7,8,11,1] 0 3) (.split 8 12 l1605 (.split 8 13 l1600 (.split 8 14 l1542 (.split 8 15 l1740 (.split 8 16 (.leaf [0,1,2,3,12,13,14,15] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d2457 : Cert := (.split 11 0 (.leaf [0,9,10,11] [4,5,6,15,1,2,3] 0 0) (.split 11 1 d2444 (.split 11 2 (.leaf [0,9,10,2,11] [4,13,1,7,16] 3 2) (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l1603 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2470 : Cert := (.split 12 0 (.leaf [0,9,10,11,12] [4,5,6,15,1,2,3] 0 0) (.split 12 1 d2457 (.split 12 2 (.leaf [0,9,10,2,3,12] [4,13,1,7,16] 3 2) (.split 12 3 (.leaf [0,9,10,2,3,12] [4,13,1,7,16] 4 2) (.split 12 5 (.leaf [0,9,10,11,12,5,6] [4,13,14,15,1,2,3] 0 0) (.split 12 6 (.leaf [0,9,10,11,12,6] [4,5,14,15,1,2,3] 0 0) (.split 12 7 (.leaf [0,9,10,11,12,7,8] [4,5,6,15,1,2,3] 0 0) (.split 12 8 (.leaf [0,9,10,11,12,8] [4,5,6,15,1,2,3] 0 0) (.split 12 9 (.leaf [0,9,10,11,12] [4,5,6,15,1,2,3] 1 0) (.split 12 10 (.leaf [0,9,10,11,12] [4,5,6,15,1,2,3] 2 0) (.split 12 11 (.leaf [0,9,10,11,12] [4,5,6,15,1,2,3] 3 0) (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2484 : Cert := (.split 4 0 d2470 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 (.leaf [0,9,10,11,12,13,5] [4,6,7,16,1] 0 2) (.split 4 7 (.leaf [0,9,10,11,12,13,5,6] [4,7,16,1] 0 1) (.split 4 8 (.leaf [0,1,7,16] [4,8,9,10,2,3] 0 0) (.split 4 9 (.leaf [0,1,7,8] [4,9,10,2,3] 0 0) (.split 4 10 (.leaf [0,1,7,8] [4,10,2,3] 0 0) (.split 4 11 (.leaf [0,1,7,8] [4,11,3] 0 0) (.split 4 12 (.leaf [0,1,7,8] [4,12] 0 0) (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d2498 : Cert := (.split 5 0 d2484 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,9,10,11,12,13,14,6] [4,5,7,16,1] 0 2) (.split 5 8 (.leaf [0,1,7,16] [4,5,8,9,10,2,3] 0 0) (.split 5 9 (.leaf [0,1,7,8] [4,5,9,10,2,3] 0 0) (.split 5 10 (.leaf [0,1,7,8] [4,5,10,2,3] 0 0) (.split 5 11 (.leaf [0,1,7,8] [4,5,11,3] 0 0) (.split 5 12 (.leaf [0,1,7,8] [4,5,12] 0 0) (.split 5 13 (.leaf [0,1,7,8] [4,5,13] 0 1) (.split 5 15 l1806 (.split 5 16 l1823 (.dead 5)))))))))))))))
noncomputable def d2507 : Cert := (.split 2 0 l14 (.split 2 1 l15 (.split 2 4 (.leaf [0,9,10,11,3,7,8] [4,13,1,2] 0 0) (.split 2 5 (.leaf [0,1,2,5,6] [4,13,14,15,7,8,9,10,11,3] 0 0) (.split 2 6 (.leaf [0,1,2,6] [4,5,14,15,7,8,9,10,11,3] 0 0) (.split 2 7 d2498 (.split 2 8 (.leaf [0,9,10,2,8] [4,13,1,7,16] 0 2) (.split 2 9 (.leaf [0,9,10,2] [4,13,1,7,16] 1 2) (.split 2 10 (.leaf [0,9,10,2] [4,13,1,7,16] 2 2) (.split 2 12 l16 (.split 2 13 l17 (.split 2 14 l18 (.split 2 15 l19 (.split 2 16 l20 (.dead 2)))))))))))))))
noncomputable def d2516 : Cert := (.split 3 0 l21 (.split 3 1 l22 (.split 3 2 l23 (.split 3 5 l117 (.split 3 6 l349 (.split 3 7 d2507 (.split 3 8 (.leaf [0,9,10,2,3,8] [4,13,1,7,16] 0 2) (.split 3 9 (.leaf [0,9,10,2,3] [4,13,1,7,16] 1 2) (.split 3 10 (.leaf [0,9,10,2,3] [4,13,1,7,16] 2 2) (.split 3 11 (.leaf [0,9,10,11,3] [4,13,1,7,16] 3 2) (.split 3 13 l24 (.split 3 14 l25 (.split 3 15 l26 (.split 3 16 l27 (.dead 3)))))))))))))))
noncomputable def d2530 : Cert := (.split 16 1 d2516 (.split 16 2 l1873 (.split 16 3 l1874 (.split 16 4 l1875 (.split 16 5 l1876 (.split 16 6 l1877 (.split 16 7 l1909 (.split 16 9 l1878 (.split 16 10 l1879 (.split 16 11 l1880 (.split 16 12 l1881 (.split 16 13 l1882 (.split 16 14 l1883 (.split 16 15 l1884 (.dead 16)))))))))))))))
noncomputable def d2543 : Cert := (.split 13 0 (.leaf [0,9,10,11,12,13] [4,5,6,15,1,2,3] 0 0) (.split 13 1 d2530 (.split 13 2 (.leaf [0,1,7,8] [4,13,2,3] 0 0) (.split 13 3 (.leaf [0,1,7,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,9,10,11,12,13,6] [4,5,14,15,1,2,3] 0 0) (.split 13 7 (.leaf [0,9,10,11,12,13,7,8] [4,5,6,15,1,2,3] 0 0) (.split 13 8 (.leaf [0,1,7,16] [4,13,8,9,10,2,3] 0 0) (.split 13 9 (.leaf [0,1,7,8] [4,13,9,10,2,3] 0 0) (.split 13 10 (.leaf [0,1,7,8] [4,13,10,2,3] 0 0) (.split 13 11 (.leaf [0,1,7,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,7,8] [4,13,12] 0 0) (.split 13 15 l1763 (.split 13 16 l1905 (.dead 13)))))))))))))))
noncomputable def d2556 : Cert := (.split 14 0 (.leaf [0,9,10,11,12,13,14] [4,5,6,15,1,2,3] 0 0) (.split 14 1 d2543 (.split 14 2 (.leaf [0,1,7,8] [4,5,14,2,3] 0 0) (.split 14 3 (.leaf [0,1,7,8] [4,5,14,3] 0 0) (.split 14 4 (.leaf [0,1,7,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,7,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,9,10,11,12,13,14,7,8] [4,5,6,15,1,2,3] 0 0) (.split 14 8 (.leaf [0,1,7,16] [4,5,14,8,9,10,2,3] 0 0) (.split 14 9 (.leaf [0,1,7,8] [4,5,14,9,10,2,3] 0 0) (.split 14 10 (.leaf [0,1,7,8] [4,5,14,10,2,3] 0 0) (.split 14 11 (.leaf [0,1,7,8] [4,5,14,11,3] 0 0) (.split 14 12 (.leaf [0,1,7,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,7,8] [4,13,14] 0 1) (.split 14 16 l1908 (.dead 14)))))))))))))))
noncomputable def d2569 : Cert := (.split 15 0 d2401 (.split 15 1 d2556 (.split 15 2 l1861 (.split 15 3 l1862 (.split 15 4 l1863 (.split 15 5 l1864 (.split 15 6 l1865 (.split 15 8 l1866 (.split 15 9 l1867 (.split 15 10 l1868 (.split 15 11 l1869 (.split 15 12 l1870 (.split 15 13 l1871 (.split 15 14 l1872 (.dead 15)))))))))))))))
noncomputable def d2602 : Cert := (.split 15 0 l448 (.split 15 1 l1909 (.split 15 2 l1861 (.split 15 3 l1862 (.split 15 4 l1863 (.split 15 5 l1864 (.split 15 6 l1865 (.split 15 8 l1866 (.split 15 9 l1867 (.split 15 10 l1868 (.split 15 11 l1869 (.split 15 12 l1870 (.split 15 13 l1871 (.split 15 14 l1872 (.dead 15)))))))))))))))
noncomputable def d2610 : Cert := (.split 16 1 l1936 (.split 16 2 l1873 (.split 16 3 l1874 (.split 16 4 l1875 (.split 16 5 l1876 (.split 16 6 l1877 (.split 16 7 d2602 (.split 16 9 l1878 (.split 16 10 l1879 (.split 16 11 l1880 (.split 16 12 l1881 (.split 16 13 l1882 (.split 16 14 l1883 (.split 16 15 l1884 (.dead 16)))))))))))))))
noncomputable def d2611 : Cert := (.split 6 0 d2569 (.split 6 1 l35 (.split 6 2 l36 (.split 6 3 l37 (.split 6 4 l38 (.split 6 5 l39 (.split 6 8 (.leaf [0,1,7,16] [4,5,6,8,9,10,2,3] 0 0) (.split 6 9 (.leaf [0,1,7,8] [4,5,6,9,10,2,3] 0 0) (.split 6 10 (.leaf [0,1,7,8] [4,5,6,10,2,3] 0 0) (.split 6 11 (.leaf [0,1,7,8] [4,5,6,11,3] 0 0) (.split 6 12 (.leaf [0,1,7,8] [4,5,6,12] 0 0) (.split 6 13 (.leaf [0,1,7,8] [4,5,6,13] 0 1) (.split 6 14 (.leaf [0,1,7,8] [4,5,6,14] 0 2) (.split 6 16 d2610 (.dead 6)))))))))))))))
noncomputable def d2637 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2652 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2667 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2671 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2637 (.split 9 12 d2652 (.split 9 13 d2667 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2699 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2714 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2729 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2733 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2699 (.split 9 12 d2714 (.split 9 13 d2729 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2741 : Cert := (.split 4 0 d2671 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l2021 (.split 4 7 l2019 (.split 4 8 d2733 (.split 4 9 l1937 (.split 4 10 l1938 (.split 4 11 l1939 (.split 4 12 l1940 (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d2769 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2784 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2799 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2803 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2769 (.split 9 12 d2784 (.split 9 13 d2799 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2831 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2846 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2861 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2865 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2831 (.split 9 12 d2846 (.split 9 13 d2861 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2873 : Cert := (.split 4 0 d2803 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l2035 (.split 4 7 l2019 (.split 4 8 d2865 (.split 4 9 l1937 (.split 4 10 l1938 (.split 4 11 l1939 (.split 4 12 l1940 (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d2881 : Cert := (.split 5 0 d2741 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,9,10,11,12,13,14,6] [4,5,7,16,1,2,3] 0 0) (.split 5 8 d2873 (.split 5 9 l1941 (.split 5 10 l1942 (.split 5 11 l1943 (.split 5 12 l1944 (.split 5 13 l1945 (.split 5 15 l1806 (.split 5 16 l1823 (.dead 5)))))))))))))))
noncomputable def d2909 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2924 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d2939 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d2943 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2909 (.split 9 12 d2924 (.split 9 13 d2939 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d2971 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d2986 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d3001 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d3005 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d2971 (.split 9 12 d2986 (.split 9 13 d3001 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d3013 : Cert := (.split 4 0 d2943 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l2021 (.split 4 7 l2036 (.split 4 8 d3005 (.split 4 9 l1937 (.split 4 10 l1938 (.split 4 11 l1939 (.split 4 12 l1940 (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d3041 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d3056 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d3071 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d3075 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d3041 (.split 9 12 d3056 (.split 9 13 d3071 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d3103 : Cert := (.split 10 0 l2000 (.split 10 1 l2023 (.split 10 3 l60 (.split 10 4 l61 (.split 10 5 l62 (.split 10 6 l63 (.split 10 7 l64 (.split 10 8 l65 (.split 10 9 l66 (.split 10 12 l967 (.split 10 13 l1356 (.split 10 14 l1550 (.split 10 15 l1746 (.split 10 16 l1890 (.dead 10)))))))))))))))
noncomputable def d3118 : Cert := (.split 11 0 l2001 (.split 11 1 l1606 (.split 11 2 l2027 (.split 11 4 l67 (.split 11 5 l68 (.split 11 6 l69 (.split 11 7 l70 (.split 11 8 l71 (.split 11 9 l72 (.split 11 10 l73 (.split 11 13 l228 (.split 11 14 l1554 (.split 11 15 l1749 (.split 11 16 l1892 (.dead 11)))))))))))))))
noncomputable def d3133 : Cert := (.split 12 0 l2002 (.split 12 1 l1601 (.split 12 2 l960 (.split 12 3 l2034 (.split 12 5 l2003 (.split 12 6 l2004 (.split 12 7 l2005 (.split 12 8 l2006 (.split 12 9 l2007 (.split 12 10 l2008 (.split 12 11 l2009 (.split 12 14 l1565 (.split 12 15 l1759 (.split 12 16 l1901 (.dead 12)))))))))))))))
noncomputable def d3137 : Cert := (.split 9 0 l1999 (.split 9 2 l53 (.split 9 3 l54 (.split 9 4 l55 (.split 9 5 l56 (.split 9 6 l57 (.split 9 7 l58 (.split 9 8 l59 (.split 9 11 d3103 (.split 9 12 d3118 (.split 9 13 d3133 (.split 9 14 l1546 (.split 9 15 l1743 (.split 9 16 l1888 (.dead 9)))))))))))))))
noncomputable def d3145 : Cert := (.split 4 0 d3075 (.split 4 1 l28 (.split 4 2 l29 (.split 4 3 l30 (.split 4 6 l2035 (.split 4 7 l2036 (.split 4 8 d3137 (.split 4 9 l1937 (.split 4 10 l1938 (.split 4 11 l1939 (.split 4 12 l1940 (.split 4 14 l1637 (.split 4 15 l1658 (.split 4 16 l1678 (.dead 4)))))))))))))))
noncomputable def d3153 : Cert := (.split 5 0 d3013 (.split 5 1 l31 (.split 5 2 l32 (.split 5 3 l33 (.split 5 4 l34 (.split 5 7 (.leaf [0,9,10,11,12,13,14,6,8] [4,5,7,16,1,2,3] 0 0) (.split 5 8 d3145 (.split 5 9 l1941 (.split 5 10 l1942 (.split 5 11 l1943 (.split 5 12 l1944 (.split 5 13 l1945 (.split 5 15 l1806 (.split 5 16 l1823 (.dead 5)))))))))))))))
noncomputable def d3161 : Cert := (.split 6 0 d2881 (.split 6 1 l35 (.split 6 2 l36 (.split 6 3 l37 (.split 6 4 l38 (.split 6 5 l39 (.split 6 8 d3153 (.split 6 9 (.leaf [0,1,8] [4,5,6,9,10,2,3] 0 0) (.split 6 10 (.leaf [0,1,8] [4,5,6,10,2,3] 0 0) (.split 6 11 (.leaf [0,1,8] [4,5,6,11,3] 0 0) (.split 6 12 (.leaf [0,1,8] [4,5,6,12] 0 0) (.split 6 13 (.leaf [0,1,8] [4,5,6,13] 0 1) (.split 6 14 (.leaf [0,1,8] [4,5,6,14] 0 2) (.split 6 16 l1936 (.dead 6)))))))))))))))
noncomputable def d3174 : Cert := (.split 13 0 (.leaf [0,9,10,11,12,13] [4,5,6,7,16,1,2,3] 0 0) (.split 13 1 d3161 (.split 13 2 (.leaf [0,1,8] [4,13,2,3] 0 0) (.split 13 3 (.leaf [0,1,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,1,8] [4,13] 0 0) (.split 13 6 (.leaf [0,9,10,11,12,13,6,7] [4,5,14,15,16,1,2,3] 0 0) (.split 13 7 (.leaf [0,9,10,11,12,13,7] [4,5,6,15,16,1,2,3] 0 0) (.split 13 8 (.leaf [0,9,10,11,12,13,8] [4,5,6,7,16,1,2,3] 0 0) (.split 13 9 (.leaf [0,1,8] [4,13,9,10,2,3] 0 0) (.split 13 10 (.leaf [0,1,8] [4,13,10,2,3] 0 0) (.split 13 11 (.leaf [0,1,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,1,8] [4,13,12] 0 0) (.split 13 15 l1763 (.split 13 16 l1905 (.dead 13)))))))))))))))
noncomputable def d3187 : Cert := (.split 14 0 (.leaf [0,9,10,11,12,13,14] [4,5,6,7,16,1,2,3] 0 0) (.split 14 1 d3174 (.split 14 2 (.leaf [0,1,8] [4,5,14,2,3] 0 0) (.split 14 3 (.leaf [0,1,8] [4,5,14,3] 0 0) (.split 14 4 (.leaf [0,1,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,1,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,9,10,11,12,13,14,7] [4,5,6,15,16,1,2,3] 0 0) (.split 14 8 (.leaf [0,9,10,11,12,13,14,8] [4,5,6,7,16,1,2,3] 0 0) (.split 14 9 (.leaf [0,1,8] [4,5,14,9,10,2,3] 0 0) (.split 14 10 (.leaf [0,1,8] [4,5,14,10,2,3] 0 0) (.split 14 11 (.leaf [0,1,8] [4,5,14,11,3] 0 0) (.split 14 12 (.leaf [0,1,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,1,8] [4,13,14] 0 1) (.split 14 16 l1908 (.dead 14)))))))))))))))
noncomputable def d3200 : Cert := (.split 15 0 (.leaf [0,9,10,11,12,13,14,15] [4,5,6,7,16,1,2,3] 0 0) (.split 15 1 d3187 (.split 15 2 (.leaf [0,1,8] [4,5,6,15,2,3] 0 0) (.split 15 3 (.leaf [0,1,8] [4,5,6,15,3] 0 0) (.split 15 4 (.leaf [0,1,8] [4,5,6,15] 0 0) (.split 15 5 (.leaf [0,1,8] [4,5,6,15] 0 1) (.split 15 6 (.leaf [0,1,8] [4,5,6,15] 0 2) (.split 15 8 (.leaf [0,9,10,11,12,13,14,15,8] [4,5,6,7,16,1,2,3] 0 0) (.split 15 9 (.leaf [0,1,8] [4,5,6,15,9,10,2,3] 0 0) (.split 15 10 (.leaf [0,1,8] [4,5,6,15,10,2,3] 0 0) (.split 15 11 (.leaf [0,1,8] [4,5,6,15,11,3] 0 0) (.split 15 12 (.leaf [0,1,8] [4,5,6,15,12] 0 0) (.split 15 13 (.leaf [0,1,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,1,8] [4,5,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d3214 : Cert := (.split 16 1 d3200 (.split 16 2 (.leaf [0,1,8] [4,5,6,7,16,2,3] 0 0) (.split 16 3 (.leaf [0,1,8] [4,5,6,7,16,3] 0 0) (.split 16 4 (.leaf [0,1,8] [4,5,6,7,16] 0 0) (.split 16 5 (.leaf [0,1,8] [4,5,6,7,16] 0 1) (.split 16 6 (.leaf [0,1,8] [4,5,6,7,16] 0 2) (.split 16 7 (.leaf [0,1,8] [4,5,6,7,16] 0 3) (.split 16 9 (.leaf [0,1,8] [4,5,6,7,16,9,10,2,3] 0 0) (.split 16 10 (.leaf [0,1,8] [4,5,6,7,16,10,2,3] 0 0) (.split 16 11 (.leaf [0,1,8] [4,5,6,7,16,11,3] 0 0) (.split 16 12 (.leaf [0,1,8] [4,5,6,7,16,12] 0 0) (.split 16 13 (.leaf [0,1,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,1,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,1,8] [4,5,6,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d3228 : Cert := (.split 7 0 d3214 (.split 7 1 l40 (.split 7 2 l41 (.split 7 3 l42 (.split 7 4 l43 (.split 7 5 l44 (.split 7 6 l45 (.split 7 9 (.leaf [0,1,8] [4,5,6,7,9,10,2,3] 0 0) (.split 7 10 (.leaf [0,1,8] [4,5,6,7,10,2,3] 0 0) (.split 7 11 (.leaf [0,1,8] [4,5,6,7,11,3] 0 0) (.split 7 12 (.leaf [0,1,8] [4,5,6,7,12] 0 0) (.split 7 13 (.leaf [0,1,8] [4,5,6,7,13] 0 1) (.split 7 14 (.leaf [0,1,8] [4,5,6,7,14] 0 2) (.split 7 15 (.leaf [0,1,8] [4,5,6,7,15] 0 3) (.dead 7)))))))))))))))
noncomputable def d3243 : Cert := (.split 8 1 l46 (.split 8 2 l47 (.split 8 3 l48 (.split 8 4 l49 (.split 8 5 l50 (.split 8 6 l51 (.split 8 7 l52 (.split 8 10 (.leaf [0,1,9] [4,5,6,7,8,10,2,3] 1 0) (.split 8 11 (.leaf [0,1,9] [4,5,6,7,8,11,3] 1 0) (.split 8 12 (.leaf [0,1,9] [4,5,6,7,8,12] 1 0) (.split 8 13 (.leaf [0,1,9] [4,5,6,7,8,13] 1 1) (.split 8 14 (.leaf [0,1,9] [4,5,6,7,8,14] 1 2) (.split 8 15 (.leaf [0,1,9] [4,5,6,7,8,15] 1 3) (.split 8 16 (.leaf [0,1,9] [4,5,6,7,8,16] 1 4) (.dead 8)))))))))))))))
noncomputable def d3250 : Cert := (.split 1 0 l7 (.split 1 3 d45 (.split 1 4 d1894 (.split 1 5 d2147 (.split 1 6 d2386 (.split 1 7 d2611 (.split 1 8 d3228 (.split 1 9 d3243 (.split 1 11 l8 (.split 1 12 l9 (.split 1 13 l10 (.split 1 14 l11 (.split 1 15 l12 (.split 1 16 l13 (.dead 1)))))))))))))))
noncomputable def d3265 : Cert := (.split 16 1 (.leaf [0,5,6,7,8] [4,13,14,15,16,1,2,3] 0 0) (.split 16 2 (.leaf [0,5,6,7,8] [4,13,14,15,16,2,3] 0 0) (.split 16 3 (.leaf [0,5,6,7,8] [4,13,14,15,16,3] 0 0) (.split 16 4 (.leaf [0,5,6,7,8] [4,13,14,15,16] 0 0) (.split 16 5 l181 (.split 16 6 l182 (.split 16 7 l183 (.split 16 9 (.leaf [0,5,6,7,8] [4,13,14,15,16,9,1,2,3] 0 0) (.split 16 10 (.leaf [0,5,6,7,8] [4,13,14,15,16,10,2,3] 0 0) (.split 16 11 (.leaf [0,5,6,7,8] [4,13,14,15,16,11,3] 0 0) (.split 16 12 (.leaf [0,5,6,7,8] [4,13,14,15,16,12] 0 0) (.split 16 13 (.leaf [0,5,6,7,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,5,6,7,8] [4,13,14,15,16] 0 2) (.split 16 15 (.leaf [0,5,6,7,8] [4,13,14,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d3291 : Cert := (.split 14 0 (.leaf [0,5,14] [4,13,15,7,8,9,1,2,3] 0 0) (.split 14 1 (.leaf [0,5,6,7,8] [4,13,14,1,2,3] 0 0) (.split 14 2 (.leaf [0,5,6,7,8] [4,13,14,2,3] 0 0) (.split 14 3 (.leaf [0,5,6,7,8] [4,13,14,3] 0 0) (.split 14 4 (.leaf [0,5,6,7,8] [4,13,14] 0 0) (.split 14 5 (.leaf [0,5,14] [4,13,15,7,8,9,1,2,3] 1 0) (.split 14 7 (.leaf [0,5,6,15,16] [4,13,14,7,8,9,1,2,3] 0 0) (.split 14 8 (.leaf [0,5,6,7,16] [4,13,14,8,9,1,2,3] 0 0) (.split 14 9 (.leaf [0,5,6,7,8] [4,13,14,9,1,2,3] 0 0) (.split 14 10 (.leaf [0,5,6,7,8] [4,13,14,10,2,3] 0 0) (.split 14 11 (.leaf [0,5,6,7,8] [4,13,14,11,3] 0 0) (.split 14 12 (.leaf [0,5,6,7,8] [4,13,14,12] 0 0) (.split 14 13 (.leaf [0,5,6,7,8] [4,13,14] 0 1) (.split 14 16 (.leaf [0,5,14,16] [4,13,15,7,8,9,1,2,3] 0 0) (.dead 14)))))))))))))))
noncomputable def d3306 : Cert := (.split 15 0 (.leaf [0,5,6,15] [4,13,16,8,9,1,2,3] 0 0) (.split 15 1 (.leaf [0,5,6,7,8] [4,13,14,15,1,2,3] 0 0) (.split 15 2 (.leaf [0,5,6,7,8] [4,13,14,15,2,3] 0 0) (.split 15 3 (.leaf [0,5,6,7,8] [4,13,14,15,3] 0 0) (.split 15 4 (.leaf [0,5,6,7,8] [4,13,14,15] 0 0) (.split 15 5 (.leaf [0,5,6,15] [4,13,16,8,9,1,2,3] 1 0) (.split 15 6 (.leaf [0,5,6,15] [4,13,16,8,9,1,2,3] 2 0) (.split 15 8 (.leaf [0,5,6,7,16] [4,13,14,15,8,9,1,2,3] 0 0) (.split 15 9 (.leaf [0,5,6,7,8] [4,13,14,15,9,1,2,3] 0 0) (.split 15 10 (.leaf [0,5,6,7,8] [4,13,14,15,10,2,3] 0 0) (.split 15 11 (.leaf [0,5,6,7,8] [4,13,14,15,11,3] 0 0) (.split 15 12 (.leaf [0,5,6,7,8] [4,13,14,15,12] 0 0) (.split 15 13 (.leaf [0,5,6,7,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,5,6,7,8] [4,13,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d3307 : Cert := (.split 13 0 d3265 (.split 13 1 (.leaf [0,5,6,7,8] [4,13,1,2,3] 0 0) (.split 13 2 (.leaf [0,5,6,7,8] [4,13,2,3] 0 0) (.split 13 3 (.leaf [0,5,6,7,8] [4,13,3] 0 0) (.split 13 4 (.leaf [0,5,6,7,8] [4,13] 0 0) (.split 13 6 (.leaf [0,5,14,15,16] [4,13,6,7,8,9,1,2,3] 0 0) (.split 13 7 (.leaf [0,5,6,15,16] [4,13,7,8,9,1,2,3] 0 0) (.split 13 8 (.leaf [0,5,6,7,16] [4,13,8,9,1,2,3] 0 0) (.split 13 9 (.leaf [0,5,6,7,8] [4,13,9,1,2,3] 0 0) (.split 13 10 (.leaf [0,5,6,7,8] [4,13,10,2,3] 0 0) (.split 13 11 (.leaf [0,5,6,7,8] [4,13,11,3] 0 0) (.split 13 12 (.leaf [0,5,6,7,8] [4,13,12] 0 0) (.split 13 15 d3291 (.split 13 16 d3306 (.dead 13)))))))))))))))
noncomputable def d3322 : Cert := (.split 16 1 (.leaf [0,6,7,8] [4,5,14,15,16,1,2,3] 0 0) (.split 16 2 (.leaf [0,6,7,8] [4,5,14,15,16,2,3] 0 0) (.split 16 3 (.leaf [0,6,7,8] [4,5,14,15,16,3] 0 0) (.split 16 4 (.leaf [0,6,7,8] [4,5,14,15,16] 0 0) (.split 16 5 (.leaf [0,6,7,8] [4,5,14,15,16] 0 1) (.split 16 6 l277 (.split 16 7 l278 (.split 16 9 (.leaf [0,6,7,8] [4,5,14,15,16,9,1,2,3] 0 0) (.split 16 10 (.leaf [0,6,7,8] [4,5,14,15,16,10,2,3] 0 0) (.split 16 11 (.leaf [0,6,7,8] [4,5,14,15,16,11,3] 0 0) (.split 16 12 (.leaf [0,6,7,8] [4,5,14,15,16,12] 0 0) (.split 16 13 (.leaf [0,6,7,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,6,7,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,6,7,8] [4,5,14,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d3349 : Cert := (.split 15 0 (.leaf [0,6,15] [4,5,14,16,8,9,1,2,3] 0 0) (.split 15 1 (.leaf [0,6,7,8] [4,5,14,15,1,2,3] 0 0) (.split 15 2 (.leaf [0,6,7,8] [4,5,14,15,2,3] 0 0) (.split 15 3 (.leaf [0,6,7,8] [4,5,14,15,3] 0 0) (.split 15 4 (.leaf [0,6,7,8] [4,5,14,15] 0 0) (.split 15 5 (.leaf [0,6,7,8] [4,5,14,15] 0 1) (.split 15 6 (.leaf [0,6,15] [4,5,14,16,8,9,1,2,3] 1 0) (.split 15 8 (.leaf [0,6,7,16] [4,5,14,15,8,9,1,2,3] 0 0) (.split 15 9 (.leaf [0,6,7,8] [4,5,14,15,9,1,2,3] 0 0) (.split 15 10 (.leaf [0,6,7,8] [4,5,14,15,10,2,3] 0 0) (.split 15 11 (.leaf [0,6,7,8] [4,5,14,15,11,3] 0 0) (.split 15 12 (.leaf [0,6,7,8] [4,5,14,15,12] 0 0) (.split 15 13 (.leaf [0,6,7,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,6,7,8] [4,5,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d3350 : Cert := (.split 14 0 d3322 (.split 14 1 (.leaf [0,6,7,8] [4,5,14,1,2,3] 0 0) (.split 14 2 (.leaf [0,6,7,8] [4,5,14,2,3] 0 0) (.split 14 3 (.leaf [0,6,7,8] [4,5,14,3] 0 0) (.split 14 4 (.leaf [0,6,7,8] [4,5,14] 0 0) (.split 14 5 (.leaf [0,6,7,8] [4,5,14] 0 1) (.split 14 7 (.leaf [0,6,15,16] [4,5,14,7,8,9,1,2,3] 0 0) (.split 14 8 (.leaf [0,6,7,16] [4,5,14,8,9,1,2,3] 0 0) (.split 14 9 (.leaf [0,6,7,8] [4,5,14,9,1,2,3] 0 0) (.split 14 10 (.leaf [0,6,7,8] [4,5,14,10,2,3] 0 0) (.split 14 11 (.leaf [0,6,7,8] [4,5,14,11,3] 0 0) (.split 14 12 (.leaf [0,6,7,8] [4,5,14,12] 0 0) (.split 14 13 (.leaf [0,6,7,8] [4,13,14] 0 1) (.split 14 16 d3349 (.dead 14)))))))))))))))
noncomputable def d3365 : Cert := (.split 16 1 (.leaf [0,7,8] [4,5,6,15,16,1,2,3] 0 0) (.split 16 2 (.leaf [0,7,8] [4,5,6,15,16,2,3] 0 0) (.split 16 3 (.leaf [0,7,8] [4,5,6,15,16,3] 0 0) (.split 16 4 (.leaf [0,7,8] [4,5,6,15,16] 0 0) (.split 16 5 (.leaf [0,7,8] [4,5,6,15,16] 0 1) (.split 16 6 (.leaf [0,7,8] [4,5,6,15,16] 0 2) (.split 16 7 l448 (.split 16 9 (.leaf [0,7,8] [4,5,6,15,16,9,1,2,3] 0 0) (.split 16 10 (.leaf [0,7,8] [4,5,6,15,16,10,2,3] 0 0) (.split 16 11 (.leaf [0,7,8] [4,5,6,15,16,11,3] 0 0) (.split 16 12 (.leaf [0,7,8] [4,5,6,15,16,12] 0 0) (.split 16 13 (.leaf [0,7,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,7,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,7,8] [4,5,6,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d3379 : Cert := (.split 15 0 d3365 (.split 15 1 (.leaf [0,7,8] [4,5,6,15,1,2,3] 0 0) (.split 15 2 (.leaf [0,7,8] [4,5,6,15,2,3] 0 0) (.split 15 3 (.leaf [0,7,8] [4,5,6,15,3] 0 0) (.split 15 4 (.leaf [0,7,8] [4,5,6,15] 0 0) (.split 15 5 (.leaf [0,7,8] [4,5,6,15] 0 1) (.split 15 6 (.leaf [0,7,8] [4,5,6,15] 0 2) (.split 15 8 (.leaf [0,7,16] [4,5,6,15,8,9,1,2,3] 0 0) (.split 15 9 (.leaf [0,7,8] [4,5,6,15,9,1,2,3] 0 0) (.split 15 10 (.leaf [0,7,8] [4,5,6,15,10,2,3] 0 0) (.split 15 11 (.leaf [0,7,8] [4,5,6,15,11,3] 0 0) (.split 15 12 (.leaf [0,7,8] [4,5,6,15,12] 0 0) (.split 15 13 (.leaf [0,7,8] [4,13,14,15] 0 1) (.split 15 14 (.leaf [0,7,8] [4,5,14,15] 0 2) (.dead 15)))))))))))))))
noncomputable def d3394 : Cert := (.split 16 1 (.leaf [0,8] [4,5,6,7,16,1,2,3] 0 0) (.split 16 2 (.leaf [0,8] [4,5,6,7,16,2,3] 0 0) (.split 16 3 (.leaf [0,8] [4,5,6,7,16,3] 0 0) (.split 16 4 (.leaf [0,8] [4,5,6,7,16] 0 0) (.split 16 5 (.leaf [0,8] [4,5,6,7,16] 0 1) (.split 16 6 (.leaf [0,8] [4,5,6,7,16] 0 2) (.split 16 7 (.leaf [0,8] [4,5,6,7,16] 0 3) (.split 16 9 (.leaf [0,8] [4,5,6,7,16,9,1,2,3] 0 0) (.split 16 10 (.leaf [0,8] [4,5,6,7,16,10,2,3] 0 0) (.split 16 11 (.leaf [0,8] [4,5,6,7,16,11,3] 0 0) (.split 16 12 (.leaf [0,8] [4,5,6,7,16,12] 0 0) (.split 16 13 (.leaf [0,8] [4,13,14,15,16] 0 1) (.split 16 14 (.leaf [0,8] [4,5,14,15,16] 0 2) (.split 16 15 (.leaf [0,8] [4,5,6,15,16] 0 3) (.dead 16)))))))))))))))
noncomputable def d3402 : Cert := (.split 0 2 d14 (.split 0 3 d29 (.split 0 4 d3250 (.split 0 5 d3307 (.split 0 6 d3350 (.split 0 7 d3379 (.split 0 8 d3394 (.split 0 10 (.leaf [0,10,11,12,13,14,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 11 (.leaf [0,11,12,13,14,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 12 (.leaf [0,12,13,14,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 13 (.leaf [0,13,14,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 14 (.leaf [0,14,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 15 (.leaf [0,15,16] [4,5,6,7,8,9,1,2,3] 0 0) (.split 0 16 (.leaf [0,16] [4,5,6,7,8,9,1,2,3] 0 0) (.dead 0)))))))))))))))
noncomputable def cert : Cert := d3402

set_option maxRecDepth 100000 in
theorem ok : chkTop 17 NN 0 4 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30778_aux

theorem PEqualNP.Outside.L_lib_30778 : let N : List (List ℕ) := [[1, 9], [2, 10], [3, 11], [4, 12], [5, 13], [6, 14], [7, 15], [8, 16], [0, 9], [1, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 15], [7, 16], [0, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30778_aux.sound 17 PEqualNP.Outside.L_lib_30778_aux.NN 0 4 PEqualNP.Outside.L_lib_30778_aux.arcs PEqualNP.Outside.L_lib_30778_aux.cert (by decide) PEqualNP.Outside.L_lib_30778_aux.ok
