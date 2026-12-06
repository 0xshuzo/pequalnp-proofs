import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30086_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,42,67,75,100,108,133,134,166,173,192,206,225,232,258,265,289,290,322,323,355,356,388,389,416,422,448,449]

noncomputable def l0 : Cert := (.leaf [11,4,6,14,1,2] [13,0,3,12,5] 0 0)
noncomputable def l1 : Cert := (.leaf [11,4,6,14,1,2] [13,0,5] 0 0)
noncomputable def l2 : Cert := (.leaf [11,4,6,14,1,2] [13,0,10,3,12,5] 0 0)
noncomputable def l3 : Cert := (.leaf [11,4,6,14,1,2] [13,0,12,5] 0 0)
noncomputable def l4 : Cert := (.leaf [11,4,6,14,1,2] [13,0] 0 0)
noncomputable def l5 : Cert := (.leaf [11,4,6,14,1] [13,0,7,8,2,3,12,5] 1 0)
noncomputable def l6 : Cert := (.leaf [11,4,6,14,1] [13,0,7,8,2,3,12,5] 2 0)
noncomputable def l7 : Cert := (.leaf [11,4,6,14,1,9] [13,0,7,8,2,3,12,5] 4 0)
noncomputable def l8 : Cert := (.leaf [11,4,6,14,1] [13,0,7,8,2,3,12,5] 0 0)
noncomputable def l9 : Cert := (.leaf [11,4,6,14,1] [13,0,7,8,2,3,12,5] 3 0)
noncomputable def l10 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2] 1 1)
noncomputable def l11 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2,5] 1 0)
noncomputable def l12 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2] 1 2)
noncomputable def l13 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2] 1 3)
noncomputable def l14 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2,9] 1 4)
noncomputable def l15 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2,12,5] 1 0)
noncomputable def l16 : Cert := (.leaf [11,3,4,6,14,1,10] [13,0,7,8,2] 1 0)
noncomputable def l17 : Cert := (.leaf [11,4,0,7,8,2] [13,6,14,1,10,3,12,5] 0 1)
noncomputable def l18 : Cert := (.leaf [11,4,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l19 : Cert := (.leaf [11,4,7,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l20 : Cert := (.leaf [11,4,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l21 : Cert := (.leaf [11,4,9,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l22 : Cert := (.leaf [11,4] [13,0,1,2,3,12,5] 0 0)
noncomputable def l23 : Cert := (.leaf [11,4,6,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l24 : Cert := (.leaf [11,4,6] [13,0,1,2,3,12,5] 1 0)
noncomputable def l25 : Cert := (.leaf [11,4,6,7,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l26 : Cert := (.leaf [11,4,6,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l27 : Cert := (.leaf [11,4,6,9,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l28 : Cert := (.leaf [11,4,6] [13,0,1,2,3,12,5] 0 0)
noncomputable def l29 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7] 0 1)
noncomputable def l30 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7,3,12,5] 0 0)
noncomputable def l31 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7,5] 0 0)
noncomputable def l32 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7,10,3,12,5] 0 0)
noncomputable def l33 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7,12,5] 0 0)
noncomputable def l34 : Cert := (.leaf [11,4,6,14,1,2] [13,0,7] 0 0)
noncomputable def l50 : Cert := (.leaf [11,4,6,14,1,10] [13,0,7,8,2,3,12,5] 4 0)
noncomputable def l51 : Cert := (.leaf [11,4,6,14,1,10] [13,0,7,8,2,3,12,5] 1 0)
noncomputable def l52 : Cert := (.leaf [11,4,6,14,1,10] [13,0,7,8,2,3,12,5] 2 0)
noncomputable def l53 : Cert := (.leaf [11,4,6,14,1,10,9] [13,0,7,8,2,3,12,5] 4 0)
noncomputable def l54 : Cert := (.leaf [11,4,6,14,1,10] [13,0,7,8,2,3,12,5] 0 0)
noncomputable def l55 : Cert := (.leaf [11,4,6,14,1,10] [13,0,7,8,2,3,12,5] 3 0)
noncomputable def l56 : Cert := (.leaf [11,0,7,8,2] [13,6,14,1,10,3,4] 0 1)
noncomputable def l57 : Cert := (.leaf [11,2] [13,0,1,10,3,4,5] 0 0)
noncomputable def l58 : Cert := (.leaf [11,7,8,2] [13,0,1,10,3,4,5] 0 0)
noncomputable def l59 : Cert := (.leaf [11,8,2] [13,0,1,10,3,4,5] 0 0)
noncomputable def l60 : Cert := (.leaf [11,9,2] [13,0,1,10,3,4,5] 0 0)
noncomputable def l61 : Cert := (.leaf [11,4,6,0,7,8,2] [13,1,10,3,12,5] 0 0)
noncomputable def l62 : Cert := (.leaf [11,4,6,0,1,2] [13,3,12,5] 0 0)
noncomputable def l63 : Cert := (.leaf [11,4,6,0,1,2] [13,5] 0 0)
noncomputable def l64 : Cert := (.leaf [11,4,6,0,7,8,2] [13,9,1,10,3,12,5] 0 0)
noncomputable def l65 : Cert := (.leaf [11,4,6,0,1,2] [13,10,3,12,5] 0 0)
noncomputable def l66 : Cert := (.leaf [11,4,6,0,1,2] [13,12,5] 0 0)
noncomputable def l67 : Cert := (.leaf [11,4,6,0,7,8,2] [13,14,1,10,3,12,5] 0 0)
noncomputable def l68 : Cert := (.leaf [11,4,6,14,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l69 : Cert := (.leaf [11,4,6,14] [13,0,1,2,3,12,5] 1 0)
noncomputable def l70 : Cert := (.leaf [11,4,6,14] [13,0,1,2,3,12,5] 2 0)
noncomputable def l71 : Cert := (.leaf [11,4,6,14,7,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l72 : Cert := (.leaf [11,4,6,14,8,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l73 : Cert := (.leaf [11,4,6,14,9,2] [13,0,1,10,3,12,5] 0 0)
noncomputable def l74 : Cert := (.leaf [11,4,6,14] [13,0,1,2,3,12,5] 0 0)
noncomputable def l75 : Cert := (.leaf [11,3,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l76 : Cert := (.leaf [11,3,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l77 : Cert := (.leaf [11,3,6,14,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l78 : Cert := (.leaf [11,3,10] [13,0,7,8,9,4,5] 1 0)
noncomputable def l79 : Cert := (.leaf [11,3] [13,0,7,8,9,4,5] 0 0)
noncomputable def l80 : Cert := (.leaf [11,3,14,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l82 : Cert := (.leaf [11,3,12,5,1,2] [13,0,7,8,9,4,6] 1 1)
noncomputable def l83 : Cert := (.leaf [11,3,12,5,2] [13,0,7,8,9,4,6] 1 1)
noncomputable def l84 : Cert := (.leaf [11,3,12,5] [13,0,7,8,9,4,6] 1 1)
noncomputable def l85 : Cert := (.leaf [11,3,12,5,10] [13,0,7,8,9,4,6] 1 1)
noncomputable def l86 : Cert := (.leaf [11,3,12,5] [13,0,7,8,9,4,6] 0 1)
noncomputable def l87 : Cert := (.leaf [11,3,12,5] [13,0,7,8,9,4,6] 2 1)
noncomputable def l88 : Cert := (.leaf [11,3,12,5,14,1,2] [13,0,7,8,9,4,6] 1 1)
noncomputable def l93 : Cert := (.leaf [11,3,12,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l94 : Cert := (.leaf [11,3,12,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l95 : Cert := (.leaf [11,3,12] [13,0,7,8,9,4,5] 1 0)
noncomputable def l96 : Cert := (.leaf [11,3,12,6,14,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l97 : Cert := (.leaf [11,3,12,10] [13,0,7,8,9,4,5] 1 0)
noncomputable def l98 : Cert := (.leaf [11,3,12] [13,0,7,8,9,4,5] 0 0)
noncomputable def l99 : Cert := (.leaf [11,3,12,14,1,2] [13,0,7,8,9,4,5] 1 0)
noncomputable def l104 : Cert := (.leaf [11,5,0,7,8,2] [13,6,14,1,10,3,4] 0 1)
noncomputable def l105 : Cert := (.leaf [11,5,7,8,2] [13,0,1,10,3,4,6] 0 1)
noncomputable def l132 : Cert := (.leaf [11,4,5] [13,0,1,2,3,12] 1 1)
noncomputable def l133 : Cert := (.leaf [11,4,5] [13,0,1,2,3,12,7] 1 2)
noncomputable def l134 : Cert := (.leaf [11,4,5] [13,0,1,2,3,12,8] 1 3)
noncomputable def l136 : Cert := (.leaf [11,4,5] [13,0,1,2,3,12] 1 0)
noncomputable def l137 : Cert := (.leaf [11,4,5] [13,6,14] 1 0)
noncomputable def l140 : Cert := (.leaf [11,12,5,0,7,8,2] [13,6,14,1,10,3,4] 0 1)
noncomputable def l141 : Cert := (.leaf [11,12,5,7,8,2] [13,0,1,10,3,4,6] 0 1)
noncomputable def l152 : Cert := (.leaf [11,3,12,0,1,2] [13,4,5] 1 0)
noncomputable def l153 : Cert := (.leaf [11,3,12,7,1,2] [13,4,5] 1 0)
noncomputable def l154 : Cert := (.leaf [11,3,12,8,2] [13,4,5] 1 0)
noncomputable def l155 : Cert := (.leaf [11,3,12,9,2] [13,4,5] 1 0)
noncomputable def l156 : Cert := (.leaf [11,4,5,6,14,1] [13,0,7,8,2,3,12] 2 0)
noncomputable def l157 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10,3,12] 0 0)
noncomputable def l158 : Cert := (.leaf [11,4,5,7,8,2] [13,0,1,10,3,12] 0 0)
noncomputable def l159 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3,12] 0 0)
noncomputable def l162 : Cert := (.leaf [11,4,5,6,14,1,10] [13,0,7,8,2,3,12] 2 0)
noncomputable def l163 : Cert := (.leaf [11,4,5,6,14] [13,0,1,2,3,12] 2 0)
noncomputable def l164 : Cert := (.leaf [11,4,6,0,2] [13,7,1,10,3,12,5] 0 0)
noncomputable def l165 : Cert := (.leaf [11,4,6,0] [13,7,1,2,3,12,5] 1 0)
noncomputable def l166 : Cert := (.leaf [11,4,6,0] [13,7,1,2,3,12,5] 2 0)
noncomputable def l167 : Cert := (.leaf [11,4,6,0,8,2] [13,7,1,10,3,12,5] 0 0)
noncomputable def l169 : Cert := (.leaf [11,4,6,0] [13,7,1,2,3,12,5] 0 0)
noncomputable def l170 : Cert := (.leaf [11,4,6,0,14] [13,7,1,2,3,12,5] 3 0)
noncomputable def l185 : Cert := (.leaf [11,4,6,0,7,2] [13,8,9,1,10,3,12,5] 0 0)
noncomputable def l186 : Cert := (.leaf [11,4,6,0,7] [13,8,2,3,12,5] 1 0)
noncomputable def l187 : Cert := (.leaf [11,4,6,0,7] [13,8,2,3,12,5] 2 0)
noncomputable def l189 : Cert := (.leaf [11,4,6,0,7] [13,8,2,3,12,5] 0 0)
noncomputable def l190 : Cert := (.leaf [11,4,6,0,7,14] [13,8,2,3,12,5] 3 0)
noncomputable def l206 : Cert := (.leaf [11,3,4,6,14] [13,0,1,2] 1 2)
noncomputable def l207 : Cert := (.leaf [11,4,5,6,14] [13,0,1,2] 2 2)
noncomputable def l208 : Cert := (.leaf [11,3,4,6,14,10] [13,0,1,2] 1 2)
noncomputable def l209 : Cert := (.leaf [11,4,6,14,12] [13,0,1,2] 1 2)
noncomputable def l210 : Cert := (.leaf [11,3,9,1,10] [13,0,7,8,2,4,5] 1 0)
noncomputable def l211 : Cert := (.leaf [11,3,12,5,9,1,10] [13,0,7,8,2,4,6] 1 1)
noncomputable def l212 : Cert := (.leaf [11,3,12,9,1,10] [13,0,7,8,2,4,5] 1 0)
noncomputable def l221 : Cert := (.leaf [11,4,5,6,14,1] [13,0,7,8,2,3,12] 2 1)
noncomputable def l223 : Cert := (.leaf [11,3,12,0,7,8,2] [13,6,14,1,10,5] 1 1)
noncomputable def l224 : Cert := (.leaf [11,4,5,6,14] [13,0,1,2,3,12] 2 1)
noncomputable def l231 : Cert := (.leaf [11,3,4,6,14] [13,0,1,10] 1 1)
noncomputable def l232 : Cert := (.leaf [11,3,4,6,14] [13,0,1,10,7] 1 2)
noncomputable def l233 : Cert := (.leaf [11,3,4,6,14] [13,0,1,10,8,9] 1 2)
noncomputable def l234 : Cert := (.leaf [11,3,4,6,14] [13,0,1,10,12] 1 1)
noncomputable def l237 : Cert := (.leaf [11,3,4,6,14,10] [13,0,1,7] 1 2)
noncomputable def l238 : Cert := (.leaf [11,3,4,6,14,10] [13,0,1,8,9] 1 2)
noncomputable def l246 : Cert := (.leaf [11,3,0,1,2] [13,6,14,12,4] 1 1)
noncomputable def l248 : Cert := (.leaf [11,3,7,1,2] [13,6,14,12,4] 1 1)
noncomputable def l249 : Cert := (.leaf [11,3,8,2] [13,6,14,12,4] 1 1)
noncomputable def l254 : Cert := (.leaf [11,4,6,14,12] [13,0,1,10,7] 1 2)
noncomputable def l255 : Cert := (.leaf [11,4,6,14,12] [13,0,1,10,8,9] 1 2)
noncomputable def l258 : Cert := (.leaf [11,3,12,7,1,2] [13,0,6] 1 1)
noncomputable def l261 : Cert := (.leaf [11,3,12,7,1,2] [13,0,14] 1 1)
noncomputable def l267 : Cert := (.leaf [11,4,5,6,14] [13,0,1,2,3,12,7] 2 2)
noncomputable def l279 : Cert := (.leaf [11,3,12,8,2] [13,0,7,6] 1 1)
noncomputable def l281 : Cert := (.leaf [11,3,12,8,2] [13,0,7,14] 1 1)
noncomputable def l285 : Cert := (.leaf [11,3,12,8,2] [13,6,14,5] 1 1)
noncomputable def l297 : Cert := (.leaf [11,3,12,5,7] [13,0,1,2,4,6] 0 1)
noncomputable def l299 : Cert := (.leaf [11,4,5,7,8,2] [13,0,1,10] 1 1)
noncomputable def l300 : Cert := (.leaf [11,4,5,7,8,2] [13,0,1,10] 1 0)
noncomputable def l302 : Cert := (.leaf [11,4,5,7,1,2] [13,6,14] 1 0)
noncomputable def l304 : Cert := (.leaf [11,3,12,7,8,2] [13,0,1,10,5] 1 0)
noncomputable def l306 : Cert := (.leaf [11,4,12] [13,0,1,2,3,5] 1 0)
noncomputable def l308 : Cert := (.leaf [11,3,5,7,8,2] [13,0,1,10,12,4,6] 1 1)
noncomputable def l309 : Cert := (.leaf [11,4,6,14,12] [13,0,1,2,3,5] 1 0)
noncomputable def l325 : Cert := (.leaf [11,3,7,8,2] [13,0,1,10,12,5] 1 0)
noncomputable def l339 : Cert := (.leaf [11,3,8,2] [13,0,7,6] 1 1)
noncomputable def l341 : Cert := (.leaf [11,3,8,2] [13,0,7,14] 1 1)
noncomputable def l343 : Cert := (.leaf [11,3,8,2] [13,0,1,10,12,5] 1 0)
noncomputable def l348 : Cert := (.leaf [11,3,12,8,2] [13,0,1,10,5] 1 0)
noncomputable def l357 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3] 1 1)
noncomputable def l358 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3,7] 1 2)
noncomputable def l359 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3] 1 0)
noncomputable def l367 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10] 1 1)
noncomputable def l368 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,7] 1 2)
noncomputable def l369 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10] 1 0)
noncomputable def l372 : Cert := (.leaf [11,4,5,8,2] [13,6,14] 1 0)
noncomputable def l374 : Cert := (.leaf [11,3,5,8,2] [13,0,1,10,12,4,6] 1 1)
noncomputable def l379 : Cert := (.leaf [11,4,6,14,10,8,9] [13,0,1,2,3,12,5] 1 0)
noncomputable def l380 : Cert := (.leaf [11,3,9,1,10] [13,0,7,8,2,6] 1 1)
noncomputable def l381 : Cert := (.leaf [11,3,4,1,10] [13,0,7,8,2,6] 1 1)
noncomputable def l382 : Cert := (.leaf [11,3,4] [13,0,1,2,6] 1 1)
noncomputable def l383 : Cert := (.leaf [11,3,4,10] [13,0,1,2,6] 1 1)
noncomputable def l384 : Cert := (.leaf [11,4,12] [13,0,1,2,6] 1 1)
noncomputable def l385 : Cert := (.leaf [11,3,4,14,1,10] [13,0,7,8,2,6] 1 1)
noncomputable def l390 : Cert := (.leaf [11,3,12,9,1,10] [13,0,7,8,2,6] 1 1)
noncomputable def l391 : Cert := (.leaf [11,3,4,6,14,1] [13,0,7,8,2,10] 1 4)
noncomputable def l392 : Cert := (.leaf [11,4,5,6,14,1] [13,0,7,8,2,10] 2 4)
noncomputable def l393 : Cert := (.leaf [11,4,6,14,1,12] [13,0,7,8,2,10] 1 4)
noncomputable def l403 : Cert := (.leaf [11,3,4,6,14] [13,0,1,2,10] 1 3)
noncomputable def l404 : Cert := (.leaf [11,4,5,6,14] [13,0,1,2,10] 2 3)
noncomputable def l405 : Cert := (.leaf [11,4,6,14,12] [13,0,1,2,10] 1 3)
noncomputable def l415 : Cert := (.leaf [11,3,4,6,1,10] [13,0,7,8,2,14] 1 1)
noncomputable def l416 : Cert := (.leaf [11,3,4,6] [13,0,1,2,14] 1 1)
noncomputable def l417 : Cert := (.leaf [11,4,5,6] [13,0,1,2,14] 2 1)
noncomputable def l418 : Cert := (.leaf [11,3,4,6,10] [13,0,1,2,14] 1 1)
noncomputable def l419 : Cert := (.leaf [11,4,6,12] [13,0,1,2,14] 1 1)
noncomputable def l421 : Cert := (.leaf [11,3,1,2] [13,0,7,8,9,6] 1 1)
noncomputable def l422 : Cert := (.leaf [11,3,2] [13,0,7,8,9,6] 1 1)
noncomputable def l423 : Cert := (.leaf [11,3,10] [13,0,7,8,9,6] 1 1)
noncomputable def l424 : Cert := (.leaf [11,3] [13,0,7,8,9,6] 0 1)
noncomputable def l425 : Cert := (.leaf [11,3,14,1,2] [13,0,7,8,9,6] 1 1)
noncomputable def l431 : Cert := (.leaf [11,4,5,1,2] [13,0,7,8,9,6] 0 1)
noncomputable def l432 : Cert := (.leaf [11,4,5,2] [13,0,7,8,9,6] 0 1)
noncomputable def l433 : Cert := (.leaf [11,3,4,5] [13,0,7,8,9,6] 1 1)
noncomputable def l434 : Cert := (.leaf [11,4,5] [13,0,7,8,9,6] 1 1)
noncomputable def l435 : Cert := (.leaf [11,3,4,5,10] [13,0,7,8,9,6] 1 1)
noncomputable def l436 : Cert := (.leaf [11,4,5] [13,0,7,8,9,6] 0 1)
noncomputable def l437 : Cert := (.leaf [11,3,12,5] [13,0,7,8,9,6] 2 1)
noncomputable def l438 : Cert := (.leaf [11,4,5,14,1,2] [13,0,7,8,9,6] 0 1)
noncomputable def l439 : Cert := (.leaf [11,1,2] [13,0,7,8,9,6] 0 1)
noncomputable def l440 : Cert := (.leaf [11,10,2] [13,0,7,8,9,6] 0 1)
noncomputable def l441 : Cert := (.leaf [11,14,1,2] [13,0,7,8,9,6] 0 1)
noncomputable def l442 : Cert := (.leaf [11,3,12,1,2] [13,0,7,8,9,6] 1 1)
noncomputable def l443 : Cert := (.leaf [11,3,12,2] [13,0,7,8,9,6] 1 1)
noncomputable def l444 : Cert := (.leaf [11,3,12] [13,0,7,8,9,6] 1 1)
noncomputable def l445 : Cert := (.leaf [11,3,12,10] [13,0,7,8,9,6] 1 1)
noncomputable def l446 : Cert := (.leaf [11,3,12] [13,0,7,8,9,6] 0 1)
noncomputable def l447 : Cert := (.leaf [11,3,12,14,1,2] [13,0,7,8,9,6] 1 1)
noncomputable def l449 : Cert := (.leaf [11,3,12,5,6,14,1,2] [13,0,4] 1 0)
noncomputable def l451 : Cert := (.leaf [11,3,12,5,6,14,1,2] [13,0,7,4] 1 0)
noncomputable def l453 : Cert := (.leaf [11,3,12,5,6,0,1,2] [13,4] 1 0)
noncomputable def l463 : Cert := (.leaf [11,4,5,8,2] [13,6,14] 0 0)
noncomputable def l464 : Cert := (.leaf [11,4,5,9,2] [13,6,14] 0 0)
noncomputable def l467 : Cert := (.leaf [11,3,12,8,2] [13,6,14] 1 0)
noncomputable def l469 : Cert := (.leaf [11,3,4,5,9,1,10] [13,0,7,8,2,6] 1 1)
noncomputable def l470 : Cert := (.leaf [11,4,5,0] [13,6,14,1,2] 0 1)
noncomputable def l471 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1] 0 0)
noncomputable def l472 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10,3] 0 1)
noncomputable def l473 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10,3] 0 0)
noncomputable def l474 : Cert := (.leaf [11,4,5,0,1,2] [13,6] 0 0)
noncomputable def l475 : Cert := (.leaf [11,4,5,0,7] [13,6,14,1,2] 0 1)
noncomputable def l477 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10] 0 0)
noncomputable def l478 : Cert := (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10,3,12] 0 1)
noncomputable def l479 : Cert := (.leaf [11,4,5,0,1,2] [13,6,14] 0 0)
noncomputable def l484 : Cert := (.leaf [11,6,14,1,10,5] [13,0,7,8,2,3,4] 1 0)
noncomputable def l485 : Cert := (.leaf [11,6,14,1,10,12,5] [13,0,7,8,2,3,4] 1 0)
noncomputable def l486 : Cert := (.leaf [11,6,14,5] [13,0,1,2,3,4] 1 0)
noncomputable def l487 : Cert := (.leaf [11,6,14,12,5] [13,0,1,2,3,4] 1 0)
noncomputable def l492 : Cert := (.leaf [11,4,5,0,1] [13,6,14,10,2] 3 1)
noncomputable def l500 : Cert := (.leaf [11,3,12,0,1] [13,6,14,10,2] 1 1)
noncomputable def l501 : Cert := (.leaf [11,3,12,0,1] [13,6,14,10,2] 2 1)
noncomputable def l502 : Cert := (.leaf [11,4,5,0,2] [13,6,14,1,10,3,12,7] 0 3)
noncomputable def l503 : Cert := (.leaf [11,3,12,7,1,2] [13,0,8,9,6] 1 1)
noncomputable def l504 : Cert := (.leaf [11,3,12,7,1,2] [13,0,9,6] 1 1)
noncomputable def l515 : Cert := (.leaf [11,3,12,8,2] [13,0,7,9,6] 1 1)
noncomputable def l534 : Cert := (.leaf [11,4,5,7,1,2] [13,6] 0 0)
noncomputable def l535 : Cert := (.leaf [11,4,5,7] [13,0,1,2,6] 0 1)
noncomputable def l537 : Cert := (.leaf [11,4,5,7,8,2] [13,0,1,10] 0 1)
noncomputable def l538 : Cert := (.leaf [11,4,5,7,8,2] [13,0,1,10] 0 0)
noncomputable def l541 : Cert := (.leaf [11,4,5,7,1,2] [13,6,14] 0 0)
noncomputable def l546 : Cert := (.leaf [11,4,5,7,1,2] [13,6,14,10,8,9] 0 1)
noncomputable def l573 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3] 0 1)
noncomputable def l574 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3,6] 0 1)
noncomputable def l575 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3,7] 0 2)
noncomputable def l576 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,3] 0 0)
noncomputable def l577 : Cert := (.leaf [11,4,5,8,2] [13,6] 0 0)
noncomputable def l583 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10] 0 1)
noncomputable def l584 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10,7] 0 2)
noncomputable def l585 : Cert := (.leaf [11,4,5,8,2] [13,0,1,10] 0 0)
noncomputable def l592 : Cert := (.leaf [11,4,6,14,10,8,9] [13,0,1,2,3,12,5] 2 0)
noncomputable def l593 : Cert := (.leaf [11,3,4,6,14,10] [13,0,1] 1 1)
noncomputable def l594 : Cert := (.leaf [11,3,4,6,14,10] [13,0,1] 1 0)
noncomputable def l599 : Cert := (.leaf [11,3,4,5,9,1,10] [13,0,7,8,2,14] 1 1)
noncomputable def l613 : Cert := (.leaf [11,1,2] [13,4,5] 0 0)
noncomputable def l614 : Cert := (.leaf [11,6,0,1,2] [13,4,5] 0 0)
noncomputable def l615 : Cert := (.leaf [11,10,2] [13,4,5] 0 0)
noncomputable def l616 : Cert := (.leaf [11,14,1,2] [13,4,5] 0 0)
noncomputable def l624 : Cert := (.leaf [11,4,5,2] [13,0,1,10,3,12] 0 0)
noncomputable def l628 : Cert := (.leaf [11,4,6,14,1,10,12] [13,0,7,8,2,3,5] 1 0)
noncomputable def l629 : Cert := (.leaf [11,5,6,0,7,8,2] [13,4,1,10,3] 0 1)
noncomputable def l630 : Cert := (.leaf [11,5,6,0,1,2] [13,4,3] 0 1)
noncomputable def l631 : Cert := (.leaf [11,5,6,0,1,2] [13,4,10,3] 0 1)
noncomputable def l632 : Cert := (.leaf [11,5,6,0,7,8,2] [13,4,14,1,10,3] 0 1)
noncomputable def l634 : Cert := (.leaf [11,12,5,6,0,7,8,2] [13,4,1,10,3] 0 1)
noncomputable def l635 : Cert := (.leaf [11,12,5,6,0,1,2] [13,4,3] 0 1)
noncomputable def l636 : Cert := (.leaf [11,12,5,6,0,1,2] [13,4,10,3] 0 1)
noncomputable def l637 : Cert := (.leaf [11,12,5,6,0,7,8,2] [13,4,14,1,10,3] 0 1)
noncomputable def l644 : Cert := (.leaf [11,3,4,6,14] [13,0,1,10] 1 0)
noncomputable def l650 : Cert := (.leaf [11,4,1,2] [13,6,14] 0 0)
noncomputable def l651 : Cert := (.leaf [11,3,4] [13,6,14] 1 0)
noncomputable def l652 : Cert := (.leaf [11,3,4,10] [13,6,14] 1 0)
noncomputable def l659 : Cert := (.leaf [11,4,12] [13,0,1,2,3] 1 0)
noncomputable def l671 : Cert := (.leaf [11,4,5,1,2] [13,6,14] 0 0)
noncomputable def l700 : Cert := (.leaf [11,4,5,2] [13,6,14] 0 0)
noncomputable def l730 : Cert := (.leaf [11,3,12,0,7,8,9] [13,6,14,1,2,4] 0 1)
noncomputable def l731 : Cert := (.leaf [11,3,12,1,10] [13,0,7,8,2,4,5] 1 0)
noncomputable def l732 : Cert := (.leaf [11,3,12] [13,0,1,2,4,5] 1 0)
noncomputable def l733 : Cert := (.leaf [11,3,12,6,14,1,10] [13,0,7,8,2,4,5] 1 0)
noncomputable def l734 : Cert := (.leaf [11,3,12,7,8,9] [13,0,1,2,4,5] 0 0)
noncomputable def l735 : Cert := (.leaf [11,3,12,8,9] [13,0,1,2,4,5] 0 0)
noncomputable def l736 : Cert := (.leaf [11,3,12,10] [13,0,1,2,4,5] 1 0)
noncomputable def l737 : Cert := (.leaf [11,3,12] [13,0,1,2,4,5] 0 0)
noncomputable def l738 : Cert := (.leaf [11,3,12,14,1,10] [13,0,7,8,2,4,5] 1 0)
noncomputable def l762 : Cert := (.leaf [11,3,12,2] [13,0,1,10,5] 1 0)
noncomputable def l764 : Cert := (.leaf [11,3,2] [13,0,1,10,12,5] 1 0)
noncomputable def l846 : Cert := (.leaf [11,4,5,14,1,2] [13,6] 0 0)
noncomputable def d21 : Cert := (.split 12 0 l132 (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 l133 (.split 12 8 l134 (.split 12 9 (.leaf [11,4,5] [13,0,1,2,3,12,9] 1 2) (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l136 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d29 : Cert := (.split 5 0 l104 (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 d21 (.split 5 7 l105 (.split 5 8 (.leaf [11,5,8,2] [13,0,1,10,3,4,6] 0 1) (.split 5 9 (.leaf [11,5,9,2] [13,0,1,10,3,4,6] 0 1) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d51 : Cert := (.split 12 0 (.leaf [11,12,0,7,8,2] [13,6,14,1,10,3,4] 0 1) (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 (.leaf [11,12,7,8,2] [13,0,1,10,3,4,5] 0 0) (.split 12 8 (.leaf [11,12,8,2] [13,0,1,10,3,4,5] 0 0) (.split 12 9 (.leaf [11,12,9,2] [13,0,1,10,3,4,5] 0 0) (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l136 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d59 : Cert := (.split 5 0 l140 (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 d51 (.split 5 7 l141 (.split 5 8 (.leaf [11,12,5,8,2] [13,0,1,10,3,4,6] 0 1) (.split 5 9 (.leaf [11,12,5,9,2] [13,0,1,10,3,4,6] 0 1) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d85 : Cert := (.split 5 0 l157 (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 l136 (.split 5 7 l158 (.split 5 8 l159 (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2,3,12] 1 0) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d87 : Cert := (.split 12 0 l152 (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 l153 (.split 12 8 l154 (.split 12 9 l155 (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 d85 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d101 : Cert := (.split 0 2 l164 (.split 0 3 l0 (.split 0 4 l165 (.split 0 5 l1 (.split 0 6 l166 (.split 0 8 l167 (.split 0 9 (.leaf [11,4,6,0,9] [13,7,1,2,3,12,5] 1 0) (.split 0 10 l2 (.split 0 11 l169 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l170 (.dead 0)))))))))))))
noncomputable def d114 : Cert := (.split 7 0 l29 (.split 7 2 l185 (.split 7 3 l30 (.split 7 4 l186 (.split 7 5 l31 (.split 7 6 l187 (.split 7 9 (.leaf [11,4,6,0,7,9] [13,8,2,3,12,5] 1 0) (.split 7 10 l32 (.split 7 11 l189 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l190 (.dead 7)))))))))))))
noncomputable def d130 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2] 1 3) (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 (.leaf [11,4,5] [13,0,1,2] 1 2) (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2] 1 2) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2] 1 2) (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2] 1 2) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d144 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l223 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l234 (.split 10 13 (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10] 1 0) (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d163 : Cert := (.split 1 0 (.leaf [11,3,12,0,1] [13,6,14,10,2,4] 3 1) (.split 1 3 (.leaf [11,3,12,0,1] [13,6,14,10,2,4] 1 1) (.split 1 4 l5 (.split 1 5 l221 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 (.leaf [11,3,12,0,1] [13,6,14,10,2,4] 2 1) (.split 1 13 (.leaf [11,4,5,0,7,8,2] [13,6,14,1] 1 0) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d177 : Cert := (.split 3 0 l246 (.split 3 1 l75 (.split 3 2 l76 (.split 3 5 (.leaf [11,4,6,14,12] [13,0,1,2,3,5] 1 1) (.split 3 6 l77 (.split 3 7 l248 (.split 3 8 l249 (.split 3 9 l210 (.split 3 10 l78 (.split 3 11 l79 (.split 3 13 (.leaf [11,4,5,0,7,8,2] [13,6,14,1,10,3] 1 0) (.split 3 14 l80 (.dead 3)))))))))))))
noncomputable def d179 : Cert := (.split 14 2 l68 (.split 14 3 d144 (.split 14 4 l69 (.split 14 5 l224 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d163 (.split 14 11 l74 (.split 14 12 d177 (.split 14 13 (.leaf [11,4,5,0,1,2] [13,6,14] 1 0) (.dead 14)))))))))))))
noncomputable def d196 : Cert := (.split 0 2 (.leaf [11,4,5,0,2] [13,6,14,1,10,3,12,7] 1 3) (.split 0 3 l0 (.split 0 4 (.leaf [11,4,5,0] [13,6,14,1,2,3,12,7] 1 3) (.split 0 5 l1 (.split 0 6 l258 (.split 0 8 (.leaf [11,3,12,7,1,2] [13,0,8,9,4,5] 1 1) (.split 0 9 (.leaf [11,4,5,0,9] [13,6,14,1,2,3,12,7] 1 3) (.split 0 10 l2 (.split 0 11 (.leaf [11,3,12,5,0] [13,6,14,1,2,4] 0 1) (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l261 (.dead 0)))))))))))))
noncomputable def d209 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,0,7,2] [13,6,14,1,10,3,12,8,9] 1 3) (.split 7 3 l30 (.split 7 4 (.leaf [11,3,12,8,2] [13,0,7,4,5] 1 1) (.split 7 5 l31 (.split 7 6 l279 (.split 7 9 (.leaf [11,3,12,8,2] [13,0,7,9,4,5] 1 1) (.split 7 10 l32 (.split 7 11 (.leaf [11,3,12,5,0,7] [13,6,14,1,2,4] 0 1) (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l281 (.dead 7)))))))))))))
noncomputable def d215 : Cert := (.split 12 0 d179 (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 d196 (.split 12 8 d209 (.split 12 9 l212 (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l157 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d231 : Cert := (.split 12 0 l132 (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 l133 (.split 12 8 l134 (.split 12 9 l212 (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l136 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d265 : Cert := (.split 14 2 l68 (.split 14 3 l232 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,7,8,9] [13,0,1,2,3,5] 1 0) (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l302 (.dead 14)))))))))))))
noncomputable def d278 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,3,5,7,1,2] [13,6,14,10,8,9,4] 1 1) (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l302 (.dead 14)))))))))))))
noncomputable def d284 : Cert := (.split 10 0 l299 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l304 (.split 10 6 l52 (.split 10 7 d265 (.split 10 8 d278 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l308 (.split 10 13 l300 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d303 : Cert := (.split 14 2 l68 (.split 14 3 l232 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,7,8,9] [13,0,1,2,3,12,5] 1 0) (.split 14 11 l74 (.split 14 12 l254 (.split 14 13 l302 (.dead 14)))))))))))))
noncomputable def d316 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,3,7,1,2] [13,6,14,10,8,9,4] 1 1) (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l302 (.dead 14)))))))))))))
noncomputable def d322 : Cert := (.split 10 0 l299 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l304 (.split 10 6 l52 (.split 10 7 d303 (.split 10 8 d316 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l325 (.split 10 13 l300 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d335 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,7,2] [13,0,1,10,3,8,9] 1 2) (.split 7 3 l30 (.split 7 4 (.leaf [11,3,8,2] [13,0,7,4,5] 1 2) (.split 7 5 l31 (.split 7 6 l339 (.split 7 9 (.leaf [11,3,8,2] [13,0,7,9,4,5] 1 2) (.split 7 10 l32 (.split 7 11 l297 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l341 (.dead 7)))))))))))))
noncomputable def d341 : Cert := (.split 3 0 (.leaf [11,4,5,7,8,2] [13,0,1,10,3] 1 1) (.split 3 1 l75 (.split 3 2 l76 (.split 3 5 d284 (.split 3 6 l77 (.split 3 7 d322 (.split 3 8 d335 (.split 3 9 l210 (.split 3 10 l78 (.split 3 11 l79 (.split 3 13 (.leaf [11,4,5,7,8,2] [13,0,1,10,3] 1 0) (.split 3 14 l80 (.dead 3)))))))))))))
noncomputable def d354 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,7,2] [13,0,1,10,3,12,8,9] 1 2) (.split 7 3 l30 (.split 7 4 (.leaf [11,4,5,7] [13,0,1,2,3,12,8] 1 3) (.split 7 5 l31 (.split 7 6 l279 (.split 7 9 (.leaf [11,3,12,8,2] [13,0,7,9,4,5] 1 2) (.split 7 10 l32 (.split 7 11 l297 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l281 (.dead 7)))))))))))))
noncomputable def d360 : Cert := (.split 12 0 (.leaf [11,4,5,7,8,2] [13,0,1,10,3,12] 1 1) (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 d341 (.split 12 8 d354 (.split 12 9 l212 (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l158 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d364 : Cert := (.split 0 2 (.leaf [11,3,12,5,7,1,10] [13,0,2,4,6] 1 1) (.split 0 3 l0 (.split 0 4 (.leaf [11,3,12,5,7,1,2] [13,0,4,6] 1 1) (.split 0 5 l1 (.split 0 6 (.leaf [11,4,5,7,1,2] [13,0,6] 1 1) (.split 0 8 (.leaf [11,3,12,5,7,1,2] [13,0,8,9,4,6] 1 1) (.split 0 9 (.leaf [11,3,12,5,7,1,2] [13,0,9,4,6] 1 1) (.split 0 10 l2 (.split 0 11 d360 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 (.leaf [11,4,5,7,1,2] [13,0,14] 1 1) (.dead 0)))))))))))))
noncomputable def d405 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,8,9] [13,0,1,2,3,5] 1 0) (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l372 (.dead 14)))))))))))))
noncomputable def d411 : Cert := (.split 10 0 l367 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l368 (.split 10 8 d405 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l374 (.split 10 13 l369 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d432 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l379 (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l372 (.dead 14)))))))))))))
noncomputable def d438 : Cert := (.split 10 0 l367 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l368 (.split 10 8 d432 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l343 (.split 10 13 l369 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d444 : Cert := (.split 3 0 l357 (.split 3 1 l75 (.split 3 2 l76 (.split 3 5 d411 (.split 3 6 l77 (.split 3 7 l358 (.split 3 8 d438 (.split 3 9 l210 (.split 3 10 l78 (.split 3 11 l79 (.split 3 13 l359 (.split 3 14 l80 (.dead 3)))))))))))))
noncomputable def d468 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l379 (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l372 (.dead 14)))))))))))))
noncomputable def d474 : Cert := (.split 10 0 l367 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l368 (.split 10 8 d468 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l374 (.split 10 13 l369 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d495 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l379 (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l372 (.dead 14)))))))))))))
noncomputable def d501 : Cert := (.split 10 0 l367 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l368 (.split 10 8 d495 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l343 (.split 10 13 l369 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d507 : Cert := (.split 3 0 l357 (.split 3 1 l75 (.split 3 2 l76 (.split 3 5 d474 (.split 3 6 l77 (.split 3 7 l358 (.split 3 8 d501 (.split 3 9 l210 (.split 3 10 l78 (.split 3 11 l79 (.split 3 13 l359 (.split 3 14 l80 (.dead 3)))))))))))))
noncomputable def d511 : Cert := (.split 0 2 (.leaf [11,3,12,5,8,9,1,10] [13,0,2,4,6] 1 1) (.split 0 3 l0 (.split 0 4 (.leaf [11,3,12,5,8,2] [13,0,4,6] 1 1) (.split 0 5 l1 (.split 0 6 (.leaf [11,4,5,8,2] [13,0,6] 1 1) (.split 0 8 d444 (.split 0 9 (.leaf [11,3,12,5,8,2] [13,0,9,4,6] 1 1) (.split 0 10 l2 (.split 0 11 d507 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 (.leaf [11,4,5,8,2] [13,0,14] 1 1) (.dead 0)))))))))))))
noncomputable def d517 : Cert := (.split 12 0 (.leaf [11,4,5,8,2] [13,0,1,10,3,12] 1 1) (.split 12 1 l93 (.split 12 2 l94 (.split 12 3 l95 (.split 12 6 l96 (.split 12 7 (.leaf [11,4,5,8,2] [13,0,1,10,3,12,7] 1 2) (.split 12 8 d511 (.split 12 9 l212 (.split 12 10 l97 (.split 12 11 l98 (.split 12 13 l159 (.split 12 14 l99 (.dead 12)))))))))))))
noncomputable def d521 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,3,12,5,8,9,1,10] [13,0,7,2,4,6] 1 1) (.split 7 3 l30 (.split 7 4 (.leaf [11,3,12,5,8,2] [13,0,7,4,6] 1 1) (.split 7 5 l31 (.split 7 6 (.leaf [11,4,5,8,2] [13,0,7,6] 1 1) (.split 7 9 (.leaf [11,3,12,5,8,2] [13,0,7,9,4,6] 1 1) (.split 7 10 l32 (.split 7 11 d517 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 (.leaf [11,4,5,8,2] [13,0,7,14] 1 1) (.dead 7)))))))))))))
noncomputable def d527 : Cert := (.split 5 0 d215 (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 d231 (.split 5 7 d364 (.split 5 8 d521 (.split 5 9 l211 (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d541 : Cert := (.split 4 0 l17 (.split 4 1 l381 (.split 4 2 l18 (.split 4 3 l382 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l383 (.split 4 11 l22 (.split 4 12 l384 (.split 4 13 (.leaf [11,3,12,5,6,14,1,2] [13,0,7,8,9,4] 1 0) (.split 4 14 l385 (.dead 4)))))))))))))
noncomputable def d557 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2,10] 1 4) (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 (.leaf [11,4,5] [13,0,1,2,10] 1 3) (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2,10] 1 3) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2,10] 1 3) (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2,10] 1 3) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d572 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2] 1 2) (.split 5 1 l82 (.split 5 2 l83 (.split 5 3 l84 (.split 5 4 (.leaf [11,4,5] [13,0,1,2,14] 1 1) (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2,14] 1 1) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2,14] 1 1) (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2,14] 1 1) (.split 5 10 l85 (.split 5 11 l86 (.split 5 12 l87 (.split 5 14 l88 (.dead 5)))))))))))))
noncomputable def d573 : Cert := (.split 2 0 l10 (.split 2 1 d130 (.split 2 4 d527 (.split 2 5 l11 (.split 2 6 d541 (.split 2 7 l12 (.split 2 8 l13 (.split 2 9 l14 (.split 2 10 d557 (.split 2 12 l15 (.split 2 13 l16 (.split 2 14 d572 (.dead 2)))))))))))))
noncomputable def d576 : Cert := (.split 13 1 l61 (.split 13 2 (.leaf [11,4,6,0,7,8,9] [13,2,3,12,5] 1 0) (.split 13 3 l62 (.split 13 4 d87 (.split 13 5 l63 (.split 13 7 d101 (.split 13 8 d114 (.split 13 9 l64 (.split 13 10 l65 (.split 13 11 d573 (.split 13 12 l66 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d578 : Cert := (.split 11 0 l56 (.split 11 1 (.leaf [11,1,2] [13,0,7,8,9,4,5] 0 0) (.split 11 2 l57 (.split 11 5 d29 (.split 11 6 (.leaf [11,6,14,1,2] [13,0,7,8,9,4,5] 0 0) (.split 11 7 l58 (.split 11 8 l59 (.split 11 9 l60 (.split 11 10 (.leaf [11,10,2] [13,0,7,8,9,4,5] 0 0) (.split 11 12 d59 (.split 11 13 d576 (.split 11 14 (.leaf [11,14,1,2] [13,0,7,8,9,4,5] 0 0) (.dead 11)))))))))))))
noncomputable def d607 : Cert := (.split 0 2 l164 (.split 0 3 l0 (.split 0 4 l449 (.split 0 5 l1 (.split 0 6 l166 (.split 0 8 l167 (.split 0 9 (.leaf [11,4,6,0,9] [13,7,1,2,3,12,5] 2 0) (.split 0 10 l2 (.split 0 11 l169 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l170 (.dead 0)))))))))))))
noncomputable def d620 : Cert := (.split 7 0 l29 (.split 7 2 l185 (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 l187 (.split 7 9 (.leaf [11,4,6,0,7,9] [13,8,2,3,12,5] 2 0) (.split 7 10 l32 (.split 7 11 l189 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l190 (.dead 7)))))))))))))
noncomputable def d647 : Cert := (.split 5 0 (.leaf [11,4,5,0,1,2] [13,6,14] 4 0) (.split 5 1 l431 (.split 5 2 l432 (.split 5 3 l433 (.split 5 4 l434 (.split 5 7 (.leaf [11,4,5,7,1,2] [13,6,14] 4 0) (.split 5 8 l463 (.split 5 9 l464 (.split 5 10 l435 (.split 5 11 l436 (.split 5 12 l437 (.split 5 14 l438 (.dead 5)))))))))))))
noncomputable def d648 : Cert := (.split 14 2 l68 (.split 14 3 l206 (.split 14 4 l69 (.split 14 5 l207 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l208 (.split 14 11 l74 (.split 14 12 l209 (.split 14 13 d647 (.dead 14)))))))))))))
noncomputable def d668 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l484 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l485 (.split 10 13 l477 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d687 : Cert := (.split 1 0 l492 (.split 1 3 (.leaf [11,6,14,10,2] [13,0,1,3,4] 1 0) (.split 1 4 l5 (.split 1 5 (.leaf [11,6,14,1,5] [13,0,7,8,2,3,4] 1 0) (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 (.leaf [11,6,14,1,12,5] [13,0,7,8,2,3,4] 1 0) (.split 1 13 l471 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d691 : Cert := (.split 14 2 l68 (.split 14 3 d668 (.split 14 4 l69 (.split 14 5 l486 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d687 (.split 14 11 l74 (.split 14 12 l487 (.split 14 13 l479 (.dead 14)))))))))))))
noncomputable def d711 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l223 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l234 (.split 10 13 l477 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d730 : Cert := (.split 1 0 l492 (.split 1 3 l500 (.split 1 4 l5 (.split 1 5 l221 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 l501 (.split 1 13 l471 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d744 : Cert := (.split 3 0 l246 (.split 3 1 l421 (.split 3 2 l422 (.split 3 5 l309 (.split 3 6 l472 (.split 3 7 l248 (.split 3 8 l249 (.split 3 9 l380 (.split 3 10 l423 (.split 3 11 l424 (.split 3 13 l473 (.split 3 14 l425 (.dead 3)))))))))))))
noncomputable def d746 : Cert := (.split 14 2 l68 (.split 14 3 d711 (.split 14 4 l69 (.split 14 5 l224 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d730 (.split 14 11 l74 (.split 14 12 d744 (.split 14 13 l479 (.dead 14)))))))))))))
noncomputable def d763 : Cert := (.split 0 2 l502 (.split 0 3 l0 (.split 0 4 l449 (.split 0 5 l1 (.split 0 6 l258 (.split 0 8 l503 (.split 0 9 l504 (.split 0 10 l2 (.split 0 11 l470 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l261 (.dead 0)))))))))))))
noncomputable def d776 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,3,12,8,1,10] [13,0,7,2,6] 1 1) (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 l279 (.split 7 9 l515 (.split 7 10 l32 (.split 7 11 l475 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l281 (.dead 7)))))))))))))
noncomputable def d782 : Cert := (.split 12 0 d746 (.split 12 1 l442 (.split 12 2 l443 (.split 12 3 l444 (.split 12 6 l478 (.split 12 7 d763 (.split 12 8 d776 (.split 12 9 l390 (.split 12 10 l445 (.split 12 11 l446 (.split 12 13 l157 (.split 12 14 l447 (.dead 12)))))))))))))
noncomputable def d799 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l223 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l234 (.split 10 13 l477 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d818 : Cert := (.split 1 0 l492 (.split 1 3 l500 (.split 1 4 l5 (.split 1 5 l221 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 l501 (.split 1 13 l471 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d832 : Cert := (.split 3 0 l246 (.split 3 1 l421 (.split 3 2 l422 (.split 3 5 l309 (.split 3 6 l472 (.split 3 7 l248 (.split 3 8 l249 (.split 3 9 l380 (.split 3 10 l423 (.split 3 11 l424 (.split 3 13 l473 (.split 3 14 l425 (.dead 3)))))))))))))
noncomputable def d834 : Cert := (.split 14 2 l68 (.split 14 3 d799 (.split 14 4 l69 (.split 14 5 l224 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d818 (.split 14 11 l74 (.split 14 12 d832 (.split 14 13 l479 (.dead 14)))))))))))))
noncomputable def d851 : Cert := (.split 0 2 l502 (.split 0 3 l0 (.split 0 4 l449 (.split 0 5 l1 (.split 0 6 l258 (.split 0 8 l503 (.split 0 9 l504 (.split 0 10 l2 (.split 0 11 l470 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l261 (.dead 0)))))))))))))
noncomputable def d864 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,0,7,2] [13,6,14,1,10,3,12,8] 0 1) (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 l279 (.split 7 9 l515 (.split 7 10 l32 (.split 7 11 l475 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l281 (.dead 7)))))))))))))
noncomputable def d870 : Cert := (.split 12 0 d834 (.split 12 1 l442 (.split 12 2 l443 (.split 12 3 l444 (.split 12 6 l478 (.split 12 7 d851 (.split 12 8 d864 (.split 12 9 l390 (.split 12 10 l445 (.split 12 11 l446 (.split 12 13 l157 (.split 12 14 l447 (.dead 12)))))))))))))
noncomputable def d888 : Cert := (.split 6 1 (.leaf [11,4,6,1,2] [13,0,7,8,14] 2 1) (.split 6 2 l23 (.split 6 3 (.leaf [11,3,4,6] [13,0,7,8,14] 1 1) (.split 6 4 l24 (.split 6 5 (.leaf [11,4,5,6] [13,0,7,8,14] 2 1) (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 (.leaf [11,3,4,6,10] [13,0,7,8,14] 1 1) (.split 6 11 l28 (.split 6 12 (.leaf [11,4,6,12] [13,0,7,8,14] 1 1) (.split 6 13 l474 (.dead 6)))))))))))))
noncomputable def d889 : Cert := (.split 8 0 (.leaf [11,4,6,14,1,2] [13,0,7,8] 0 1) (.split 8 1 d782 (.split 8 3 (.leaf [11,4,6,14,1,2] [13,0,7,8,3,12,5] 0 0) (.split 8 4 (.leaf [11,3,12,5,6,14,1,2] [13,0,7,8,4] 1 0) (.split 8 5 (.leaf [11,4,6,14,1,2] [13,0,7,8,5] 0 0) (.split 8 6 d870 (.split 8 7 (.leaf [11,4,6,14,1,2] [13,0,7,8] 0 2) (.split 8 10 (.leaf [11,4,6,14,1,2] [13,0,7,8,10,3,12,5] 0 0) (.split 8 11 (.leaf [11,4,5,0,7,8] [13,6,14,1,2] 0 1) (.split 8 12 (.leaf [11,4,6,14,1,2] [13,0,7,8,12,5] 0 0) (.split 8 13 (.leaf [11,4,6,14,1,2] [13,0,7,8] 0 0) (.split 8 14 d888 (.dead 8)))))))))))))
noncomputable def d891 : Cert := (.split 11 0 l56 (.split 11 1 l439 (.split 11 2 l57 (.split 11 5 l104 (.split 11 6 d691 (.split 11 7 l58 (.split 11 8 l59 (.split 11 9 l60 (.split 11 10 l440 (.split 11 12 l140 (.split 11 13 d889 (.split 11 14 l441 (.dead 11)))))))))))))
noncomputable def d925 : Cert := (.split 14 2 l68 (.split 14 3 l232 (.split 14 4 l69 (.split 14 5 l486 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,6,14,10,7,8,9] [13,0,1,2,3,4] 1 0) (.split 14 11 l74 (.split 14 12 l487 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d938 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l486 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l546 (.split 14 11 l74 (.split 14 12 l487 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d944 : Cert := (.split 10 0 l537 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l484 (.split 10 6 l52 (.split 10 7 d925 (.split 10 8 d938 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l485 (.split 10 13 l538 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d975 : Cert := (.split 14 2 l68 (.split 14 3 l232 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,7,8,9] [13,0,1,2,3,5] 2 0) (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d988 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l546 (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d994 : Cert := (.split 10 0 l537 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l304 (.split 10 6 l52 (.split 10 7 d975 (.split 10 8 d988 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l308 (.split 10 13 l538 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1013 : Cert := (.split 14 2 l68 (.split 14 3 l232 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,7,8,9] [13,0,1,2,3,12,5] 2 0) (.split 14 11 l74 (.split 14 12 l254 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d1026 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l267 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l546 (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l541 (.dead 14)))))))))))))
noncomputable def d1032 : Cert := (.split 10 0 l537 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l304 (.split 10 6 l52 (.split 10 7 d1013 (.split 10 8 d1026 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l325 (.split 10 13 l538 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1045 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,7,2] [13,0,1,10,3,8,9] 0 2) (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 l339 (.split 7 9 (.leaf [11,3,8,2] [13,0,7,9,6] 1 1) (.split 7 10 l32 (.split 7 11 l535 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l341 (.dead 7)))))))))))))
noncomputable def d1051 : Cert := (.split 3 0 (.leaf [11,4,5,7,8,2] [13,0,1,10,3] 0 1) (.split 3 1 l421 (.split 3 2 l422 (.split 3 5 d994 (.split 3 6 (.leaf [11,4,5,7,8,2] [13,0,1,10,3,6] 0 1) (.split 3 7 d1032 (.split 3 8 d1045 (.split 3 9 l380 (.split 3 10 l423 (.split 3 11 l424 (.split 3 13 (.leaf [11,4,5,7,8,2] [13,0,1,10,3] 0 0) (.split 3 14 l425 (.dead 3)))))))))))))
noncomputable def d1064 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,4,5,7,2] [13,0,1,10,3,12,8,9] 0 2) (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 l279 (.split 7 9 l515 (.split 7 10 l32 (.split 7 11 l535 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l281 (.dead 7)))))))))))))
noncomputable def d1070 : Cert := (.split 12 0 (.leaf [11,4,5,7,8,2] [13,0,1,10,3,12] 0 1) (.split 12 1 l442 (.split 12 2 l443 (.split 12 3 l444 (.split 12 6 (.leaf [11,4,5,7,8,2] [13,0,1,10,3,12,6] 0 1) (.split 12 7 d1051 (.split 12 8 d1064 (.split 12 9 l390 (.split 12 10 l445 (.split 12 11 l446 (.split 12 13 l158 (.split 12 14 l447 (.dead 12)))))))))))))
noncomputable def d1072 : Cert := (.split 11 0 l56 (.split 11 1 l439 (.split 11 2 l57 (.split 11 5 l105 (.split 11 6 d944 (.split 11 7 l58 (.split 11 8 l59 (.split 11 9 l60 (.split 11 10 l440 (.split 11 12 l141 (.split 11 13 d1070 (.split 11 14 l441 (.dead 11)))))))))))))
noncomputable def d1076 : Cert := (.split 0 2 (.leaf [11,3,4,5,7,1,10] [13,0,2,6] 1 1) (.split 0 3 l0 (.split 0 4 l449 (.split 0 5 l1 (.split 0 6 (.leaf [11,4,5,7,1,2] [13,0,6] 0 1) (.split 0 8 (.leaf [11,4,5,7,1,2] [13,0,8,9,6] 0 1) (.split 0 9 (.leaf [11,4,5,7,1,2] [13,0,9,6] 0 1) (.split 0 10 l2 (.split 0 11 d1072 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 (.leaf [11,4,5,7,1,2] [13,0,14] 0 1) (.dead 0)))))))))))))
noncomputable def d1117 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [11,4,6,14,10,8,9] [13,0,1,2,3,5] 2 0) (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l467 (.dead 14)))))))))))))
noncomputable def d1123 : Cert := (.split 10 0 l583 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l584 (.split 10 8 d1117 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l374 (.split 10 13 l585 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1144 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l592 (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l467 (.dead 14)))))))))))))
noncomputable def d1150 : Cert := (.split 10 0 l583 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l584 (.split 10 8 d1144 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l343 (.split 10 13 l585 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1156 : Cert := (.split 3 0 l573 (.split 3 1 l421 (.split 3 2 l422 (.split 3 5 d1123 (.split 3 6 l574 (.split 3 7 l575 (.split 3 8 d1150 (.split 3 9 l380 (.split 3 10 l423 (.split 3 11 l424 (.split 3 13 l576 (.split 3 14 l425 (.dead 3)))))))))))))
noncomputable def d1180 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l592 (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 l467 (.dead 14)))))))))))))
noncomputable def d1186 : Cert := (.split 10 0 l583 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l584 (.split 10 8 d1180 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l374 (.split 10 13 l585 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1207 : Cert := (.split 14 2 l68 (.split 14 3 l233 (.split 14 4 l69 (.split 14 5 l285 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l592 (.split 14 11 l74 (.split 14 12 l255 (.split 14 13 l467 (.dead 14)))))))))))))
noncomputable def d1213 : Cert := (.split 10 0 l583 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l348 (.split 10 6 l52 (.split 10 7 l584 (.split 10 8 d1207 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l343 (.split 10 13 l585 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1219 : Cert := (.split 3 0 l573 (.split 3 1 l421 (.split 3 2 l422 (.split 3 5 d1186 (.split 3 6 l574 (.split 3 7 l575 (.split 3 8 d1213 (.split 3 9 l380 (.split 3 10 l423 (.split 3 11 l424 (.split 3 13 l576 (.split 3 14 l425 (.dead 3)))))))))))))
noncomputable def d1223 : Cert := (.split 0 2 (.leaf [11,3,4,5,8,9,1,10] [13,0,2,6] 1 1) (.split 0 3 l0 (.split 0 4 l449 (.split 0 5 l1 (.split 0 6 (.leaf [11,4,5,8,2] [13,0,6] 0 1) (.split 0 8 d1156 (.split 0 9 (.leaf [11,4,5,8,2] [13,0,9,6] 0 1) (.split 0 10 l2 (.split 0 11 d1219 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 (.leaf [11,4,5,8,2] [13,0,14] 0 1) (.dead 0)))))))))))))
noncomputable def d1229 : Cert := (.split 12 0 (.leaf [11,4,5,8,2] [13,0,1,10,3,12] 0 1) (.split 12 1 l442 (.split 12 2 l443 (.split 12 3 l444 (.split 12 6 (.leaf [11,4,5,8,2] [13,0,1,10,3,12,6] 0 1) (.split 12 7 (.leaf [11,4,5,8,2] [13,0,1,10,3,12,7] 0 2) (.split 12 8 d1223 (.split 12 9 l390 (.split 12 10 l445 (.split 12 11 l446 (.split 12 13 l159 (.split 12 14 l447 (.dead 12)))))))))))))
noncomputable def d1233 : Cert := (.split 7 0 l29 (.split 7 2 (.leaf [11,3,4,5,8,9,1,10] [13,0,7,2,6] 1 1) (.split 7 3 l30 (.split 7 4 l451 (.split 7 5 l31 (.split 7 6 (.leaf [11,4,5,8,2] [13,0,7,6] 0 1) (.split 7 9 (.leaf [11,4,5,8,2] [13,0,7,9,6] 0 1) (.split 7 10 l32 (.split 7 11 d1229 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 (.leaf [11,4,5,8,2] [13,0,7,14] 0 1) (.dead 7)))))))))))))
noncomputable def d1239 : Cert := (.split 5 0 d891 (.split 5 1 l431 (.split 5 2 l432 (.split 5 3 l433 (.split 5 4 l434 (.split 5 7 d1076 (.split 5 8 d1233 (.split 5 9 l469 (.split 5 10 l435 (.split 5 11 l436 (.split 5 12 l437 (.split 5 14 l438 (.dead 5)))))))))))))
noncomputable def d1263 : Cert := (.split 1 0 l593 (.split 1 3 l391 (.split 1 4 l5 (.split 1 5 l392 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 l393 (.split 1 13 l594 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1278 : Cert := (.split 5 0 l479 (.split 5 1 l431 (.split 5 2 l432 (.split 5 3 l433 (.split 5 4 l434 (.split 5 7 l541 (.split 5 8 l463 (.split 5 9 l464 (.split 5 10 l435 (.split 5 11 l436 (.split 5 12 l437 (.split 5 14 l438 (.dead 5)))))))))))))
noncomputable def d1279 : Cert := (.split 14 2 l68 (.split 14 3 l403 (.split 14 4 l69 (.split 14 5 l404 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d1263 (.split 14 11 l74 (.split 14 12 l405 (.split 14 13 d1278 (.dead 14)))))))))))))
noncomputable def d1305 : Cert := (.split 5 0 l474 (.split 5 1 l431 (.split 5 2 l432 (.split 5 3 l433 (.split 5 4 l434 (.split 5 7 l534 (.split 5 8 l577 (.split 5 9 l599 (.split 5 10 l435 (.split 5 11 l436 (.split 5 12 l437 (.split 5 14 l438 (.dead 5)))))))))))))
noncomputable def d1306 : Cert := (.split 6 1 l415 (.split 6 2 l23 (.split 6 3 l416 (.split 6 4 l24 (.split 6 5 l417 (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 l418 (.split 6 11 l28 (.split 6 12 l419 (.split 6 13 d1305 (.dead 6)))))))))))))
noncomputable def d1307 : Cert := (.split 2 0 l10 (.split 2 1 d648 (.split 2 4 (.leaf [11,3,12,5,6,14,1,10] [13,0,7,8,2,4] 1 0) (.split 2 5 l11 (.split 2 6 d1239 (.split 2 7 l12 (.split 2 8 l13 (.split 2 9 l14 (.split 2 10 d1279 (.split 2 12 l15 (.split 2 13 l16 (.split 2 14 d1306 (.dead 2)))))))))))))
noncomputable def d1310 : Cert := (.split 13 1 l61 (.split 13 2 (.leaf [11,4,6,0,7,8,9] [13,2,3,12,5] 2 0) (.split 13 3 l62 (.split 13 4 l453 (.split 13 5 l63 (.split 13 7 d607 (.split 13 8 d620 (.split 13 9 l64 (.split 13 10 l65 (.split 13 11 d1307 (.split 13 12 l66 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1312 : Cert := (.split 4 0 l17 (.split 4 1 (.leaf [11,4,1,2] [13,0,7,8,9,6] 0 1) (.split 4 2 l18 (.split 4 3 (.leaf [11,3,4] [13,0,7,8,9,6] 1 1) (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 (.leaf [11,3,4,10] [13,0,7,8,9,6] 1 1) (.split 4 11 l22 (.split 4 12 (.leaf [11,4,12] [13,0,7,8,9,6] 1 1) (.split 4 13 d1310 (.split 4 14 (.leaf [11,4,14,1,2] [13,0,7,8,9,6] 0 1) (.dead 4)))))))))))))
noncomputable def d1347 : Cert := (.split 4 0 l17 (.split 4 1 l629 (.split 4 2 l18 (.split 4 3 l630 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l631 (.split 4 11 l22 (.split 4 12 l306 (.split 4 13 l453 (.split 4 14 l632 (.dead 4)))))))))))))
noncomputable def d1365 : Cert := (.split 4 0 l17 (.split 4 1 l634 (.split 4 2 l18 (.split 4 3 l635 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l636 (.split 4 11 l22 (.split 4 12 l306 (.split 4 13 l453 (.split 4 14 l637 (.dead 4)))))))))))))
noncomputable def d1379 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l162 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 l628 (.split 10 13 l644 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1398 : Cert := (.split 1 0 l593 (.split 1 3 (.leaf [11,4,6,14,10,2] [13,0,1,3,5] 0 0) (.split 1 4 l5 (.split 1 5 l156 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 (.leaf [11,4,6,14,1,12] [13,0,7,8,2,3,5] 1 0) (.split 1 13 l594 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1413 : Cert := (.split 4 0 l17 (.split 4 1 l650 (.split 4 2 l18 (.split 4 3 l651 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l652 (.split 4 11 l22 (.split 4 12 l306 (.split 4 13 l453 (.split 4 14 (.leaf [11,3,5,6,0,1,2] [13,4,14] 1 0) (.dead 4)))))))))))))
noncomputable def d1414 : Cert := (.split 14 2 l68 (.split 14 3 d1379 (.split 14 4 l69 (.split 14 5 l163 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d1398 (.split 14 11 l74 (.split 14 12 l309 (.split 14 13 d1413 (.dead 14)))))))))))))
noncomputable def d1416 : Cert := (.split 11 0 l56 (.split 11 1 l613 (.split 11 2 l57 (.split 11 5 d1347 (.split 11 6 l614 (.split 11 7 l58 (.split 11 8 l59 (.split 11 9 l60 (.split 11 10 l615 (.split 11 12 d1365 (.split 11 13 d1414 (.split 11 14 l616 (.dead 11)))))))))))))
noncomputable def d1438 : Cert := (.split 4 0 l17 (.split 4 1 l629 (.split 4 2 l18 (.split 4 3 l630 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l631 (.split 4 11 l22 (.split 4 12 l659 (.split 4 13 l453 (.split 4 14 l632 (.dead 4)))))))))))))
noncomputable def d1456 : Cert := (.split 4 0 l17 (.split 4 1 l634 (.split 4 2 l18 (.split 4 3 l635 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l636 (.split 4 11 l22 (.split 4 12 l659 (.split 4 13 l453 (.split 4 14 l637 (.dead 4)))))))))))))
noncomputable def d1470 : Cert := (.split 10 0 l231 (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l162 (.split 10 6 l52 (.split 10 7 l232 (.split 10 8 l233 (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 (.leaf [11,4,6,14,1,10,12] [13,0,7,8,2,3] 1 0) (.split 10 13 l644 (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1489 : Cert := (.split 1 0 l593 (.split 1 3 (.leaf [11,4,6,14,10,2] [13,0,1,3] 0 0) (.split 1 4 l5 (.split 1 5 l156 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 (.leaf [11,4,6,14,1,12] [13,0,7,8,2,3] 1 0) (.split 1 13 l594 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1504 : Cert := (.split 4 0 l17 (.split 4 1 l650 (.split 4 2 l18 (.split 4 3 l651 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l652 (.split 4 11 l22 (.split 4 12 l659 (.split 4 13 l453 (.split 4 14 (.leaf [11,3,12,5,6,0,1,2] [13,4,14] 1 0) (.dead 4)))))))))))))
noncomputable def d1505 : Cert := (.split 14 2 l68 (.split 14 3 d1470 (.split 14 4 l69 (.split 14 5 l163 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d1489 (.split 14 11 l74 (.split 14 12 (.leaf [11,4,6,14,12] [13,0,1,2,3] 1 0) (.split 14 13 d1504 (.dead 14)))))))))))))
noncomputable def d1507 : Cert := (.split 11 0 l56 (.split 11 1 l613 (.split 11 2 l57 (.split 11 5 d1438 (.split 11 6 l614 (.split 11 7 l58 (.split 11 8 l59 (.split 11 9 l60 (.split 11 10 l615 (.split 11 12 d1456 (.split 11 13 d1505 (.split 11 14 l616 (.dead 11)))))))))))))
noncomputable def d1509 : Cert := (.split 3 0 (.leaf [11,3,0,1,2] [13,4,5] 1 0) (.split 3 1 (.leaf [11,3,1,2] [13,4,5] 1 0) (.split 3 2 (.leaf [11,3,2] [13,4,5] 1 0) (.split 3 5 d1416 (.split 3 6 (.leaf [11,3,6,0,1,2] [13,4,5] 1 0) (.split 3 7 (.leaf [11,3,7,1,2] [13,4,5] 1 0) (.split 3 8 (.leaf [11,3,8,2] [13,4,5] 1 0) (.split 3 9 (.leaf [11,3,9,2] [13,4,5] 1 0) (.split 3 10 (.leaf [11,3,10] [13,4,5] 1 0) (.split 3 11 (.leaf [11,3] [13,4,5] 0 0) (.split 3 13 d1507 (.split 3 14 (.leaf [11,3,14,1,2] [13,4,5] 1 0) (.dead 3)))))))))))))
noncomputable def d1511 : Cert := (.split 12 0 l152 (.split 12 1 (.leaf [11,3,12,1,2] [13,4,5] 1 0) (.split 12 2 (.leaf [11,3,12,2] [13,4,5] 1 0) (.split 12 3 (.leaf [11,3,12] [13,4,5] 1 0) (.split 12 6 (.leaf [11,3,12,6,0,1,2] [13,4,5] 1 0) (.split 12 7 l153 (.split 12 8 l154 (.split 12 9 l155 (.split 12 10 (.leaf [11,3,12,10] [13,4,5] 1 0) (.split 12 11 (.leaf [11,3,12] [13,4,5] 0 0) (.split 12 13 d1509 (.split 12 14 (.leaf [11,3,12,14,1,2] [13,4,5] 1 0) (.dead 12)))))))))))))
noncomputable def d1525 : Cert := (.split 0 2 l164 (.split 0 3 l0 (.split 0 4 l165 (.split 0 5 l1 (.split 0 6 l166 (.split 0 8 l167 (.split 0 9 (.leaf [11,4,6,0,9] [13,7,1,2,3,12,5] 0 0) (.split 0 10 l2 (.split 0 11 l169 (.split 0 12 l3 (.split 0 13 l4 (.split 0 14 l170 (.dead 0)))))))))))))
noncomputable def d1538 : Cert := (.split 7 0 l29 (.split 7 2 l185 (.split 7 3 l30 (.split 7 4 l186 (.split 7 5 l31 (.split 7 6 l187 (.split 7 9 (.leaf [11,4,6,0,7,9] [13,8,2,3,12,5] 0 0) (.split 7 10 l32 (.split 7 11 l189 (.split 7 12 l33 (.split 7 13 l34 (.split 7 14 l190 (.dead 7)))))))))))))
noncomputable def d1576 : Cert := (.split 6 1 (.leaf [11,4,5,14,0,7,8,9] [13,6,1,2] 0 2) (.split 6 2 l23 (.split 6 3 (.leaf [11,3,4,6] [13,0,1,2] 1 2) (.split 6 4 l24 (.split 6 5 (.leaf [11,4,5,6] [13,0,1,2] 2 2) (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 (.leaf [11,3,4,6,10] [13,0,1,2] 1 2) (.split 6 11 l28 (.split 6 12 (.leaf [11,4,6,12] [13,0,1,2] 1 2) (.split 6 13 (.leaf [11,4,5,14,1,2] [13,6] 4 0) (.dead 6)))))))))))))
noncomputable def d1577 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2] 0 3) (.split 5 1 l671 (.split 5 2 l700 (.split 5 3 (.leaf [11,3,4,5] [13,0,1,2] 1 2) (.split 5 4 l137 (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2] 0 2) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2] 0 2) (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2] 0 2) (.split 5 10 (.leaf [11,3,4,5,10] [13,0,1,2] 1 2) (.split 5 11 (.leaf [11,4,5] [13,0,1,2] 0 2) (.split 5 12 (.leaf [11,3,12,5] [13,0,1,2] 2 2) (.split 5 14 d1576 (.dead 5)))))))))))))
noncomputable def d1578 : Cert := (.split 14 2 l68 (.split 14 3 l206 (.split 14 4 l69 (.split 14 5 l207 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 l208 (.split 14 11 l74 (.split 14 12 l209 (.split 14 13 d1577 (.dead 14)))))))))))))
noncomputable def d1604 : Cert := (.split 3 0 (.leaf [11,3,0,7,8,9] [13,6,14,1,2,4] 0 1) (.split 3 1 (.leaf [11,3,1,10] [13,0,7,8,2,4,5] 1 0) (.split 3 2 l764 (.split 3 5 l628 (.split 3 6 (.leaf [11,3,6,14,1,10] [13,0,7,8,2,4,5] 1 0) (.split 3 7 (.leaf [11,3,7,8,9] [13,0,1,2,4,5] 0 0) (.split 3 8 (.leaf [11,3,8,9] [13,0,1,2,4,5] 0 0) (.split 3 9 l210 (.split 3 10 (.leaf [11,3,10] [13,0,1,2,4,5] 1 0) (.split 3 11 (.leaf [11,3] [13,0,1,2,4,5] 0 0) (.split 3 13 (.leaf [11,4,5,2] [13,0,1,10,3] 1 0) (.split 3 14 (.leaf [11,3,14,1,10] [13,0,7,8,2,4,5] 1 0) (.dead 3)))))))))))))
noncomputable def d1607 : Cert := (.split 10 0 (.leaf [11,4,5,2] [13,0,1,10] 1 1) (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l762 (.split 10 6 l52 (.split 10 7 (.leaf [11,4,5,2] [13,0,1,10,7] 1 2) (.split 10 8 (.leaf [11,4,5,2] [13,0,1,10,8,9] 1 2) (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 d1604 (.split 10 13 (.leaf [11,4,5,2] [13,0,1,10] 1 0) (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1617 : Cert := (.split 12 0 l730 (.split 12 1 l731 (.split 12 2 d1607 (.split 12 3 l732 (.split 12 6 l733 (.split 12 7 l734 (.split 12 8 l735 (.split 12 9 l212 (.split 12 10 l736 (.split 12 11 l737 (.split 12 13 l624 (.split 12 14 l738 (.dead 12)))))))))))))
noncomputable def d1631 : Cert := (.split 12 0 l730 (.split 12 1 l731 (.split 12 2 (.leaf [11,4,5] [13,0,1,2,3,12] 1 3) (.split 12 3 l732 (.split 12 6 l733 (.split 12 7 l734 (.split 12 8 l735 (.split 12 9 l212 (.split 12 10 l736 (.split 12 11 l737 (.split 12 13 l136 (.split 12 14 l738 (.dead 12)))))))))))))
noncomputable def d1639 : Cert := (.split 5 0 (.leaf [11,3,12,5,0,7,8,9] [13,6,14,1,2,4] 0 1) (.split 5 1 (.leaf [11,3,12,5,1,10] [13,0,7,8,2,4,6] 1 1) (.split 5 2 d1617 (.split 5 3 (.leaf [11,3,12,5] [13,0,1,2,4,6] 1 1) (.split 5 4 d1631 (.split 5 7 (.leaf [11,3,12,5,7,8,9] [13,0,1,2,4,6] 0 1) (.split 5 8 (.leaf [11,3,12,5,8,9] [13,0,1,2,4,6] 0 1) (.split 5 9 l211 (.split 5 10 (.leaf [11,3,12,5,10] [13,0,1,2,4,6] 1 1) (.split 5 11 (.leaf [11,3,12,5] [13,0,1,2,4,6] 0 1) (.split 5 12 (.leaf [11,3,12,5] [13,0,1,2,4,6] 2 1) (.split 5 14 (.leaf [11,3,12,5,14,1,10] [13,0,7,8,2,4,6] 1 1) (.dead 5)))))))))))))
noncomputable def d1676 : Cert := (.split 3 0 (.leaf [11,3,0,7,8,9] [13,6,14,1,2] 0 1) (.split 3 1 (.leaf [11,3,1,10] [13,0,7,8,2,6] 1 1) (.split 3 2 l764 (.split 3 5 l628 (.split 3 6 (.leaf [11,4,5,2] [13,0,1,10,3,6] 0 1) (.split 3 7 (.leaf [11,3,7,8,9] [13,0,1,2,6] 0 1) (.split 3 8 (.leaf [11,3,8,9] [13,0,1,2,6] 0 1) (.split 3 9 l380 (.split 3 10 (.leaf [11,3,10] [13,0,1,2,6] 1 1) (.split 3 11 (.leaf [11,3] [13,0,1,2,6] 0 1) (.split 3 13 (.leaf [11,4,5,2] [13,0,1,10,3] 0 0) (.split 3 14 (.leaf [11,3,14,1,10] [13,0,7,8,2,6] 1 1) (.dead 3)))))))))))))
noncomputable def d1679 : Cert := (.split 10 0 (.leaf [11,4,5,2] [13,0,1,10] 0 1) (.split 10 1 l50 (.split 10 4 l51 (.split 10 5 l762 (.split 10 6 l52 (.split 10 7 (.leaf [11,4,5,2] [13,0,1,10,7] 0 2) (.split 10 8 (.leaf [11,4,5,2] [13,0,1,10,8,9] 0 2) (.split 10 9 l53 (.split 10 11 l54 (.split 10 12 d1676 (.split 10 13 (.leaf [11,4,5,2] [13,0,1,10] 0 0) (.split 10 14 l55 (.dead 10)))))))))))))
noncomputable def d1689 : Cert := (.split 12 0 (.leaf [11,3,12,0,7,8,9] [13,6,14,1,2] 0 1) (.split 12 1 (.leaf [11,3,12,1,10] [13,0,7,8,2,6] 1 1) (.split 12 2 d1679 (.split 12 3 (.leaf [11,3,12] [13,0,1,2,6] 1 1) (.split 12 6 (.leaf [11,4,5,2] [13,0,1,10,3,12,6] 0 1) (.split 12 7 (.leaf [11,3,12,7,8,9] [13,0,1,2,6] 0 1) (.split 12 8 (.leaf [11,3,12,8,9] [13,0,1,2,6] 0 1) (.split 12 9 l390 (.split 12 10 (.leaf [11,3,12,10] [13,0,1,2,6] 1 1) (.split 12 11 (.leaf [11,3,12] [13,0,1,2,6] 0 1) (.split 12 13 l624 (.split 12 14 (.leaf [11,3,12,14,1,10] [13,0,7,8,2,6] 1 1) (.dead 12)))))))))))))
noncomputable def d1699 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2] 0 1) (.split 5 1 (.leaf [11,3,4,5,1,10] [13,0,7,8,2,6] 1 1) (.split 5 2 d1689 (.split 5 3 (.leaf [11,3,4,5] [13,0,1,2,6] 1 1) (.split 5 4 (.leaf [11,4,5] [13,0,1,2,6] 1 1) (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2,6] 0 1) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2,6] 0 1) (.split 5 9 l469 (.split 5 10 (.leaf [11,3,4,5,10] [13,0,1,2,6] 1 1) (.split 5 11 (.leaf [11,4,5] [13,0,1,2,6] 0 1) (.split 5 12 (.leaf [11,3,12,5] [13,0,1,2,6] 2 1) (.split 5 14 (.leaf [11,3,4,5,14,1,10] [13,0,7,8,2,6] 1 1) (.dead 5)))))))))))))
noncomputable def d1701 : Cert := (.split 4 0 l17 (.split 4 1 l381 (.split 4 2 l18 (.split 4 3 l382 (.split 4 7 l19 (.split 4 8 l20 (.split 4 9 l21 (.split 4 10 l383 (.split 4 11 l22 (.split 4 12 l384 (.split 4 13 d1699 (.split 4 14 l385 (.dead 4)))))))))))))
noncomputable def d1725 : Cert := (.split 1 0 l593 (.split 1 3 l391 (.split 1 4 l5 (.split 1 5 l392 (.split 1 6 l6 (.split 1 7 l237 (.split 1 8 l238 (.split 1 9 l7 (.split 1 11 l8 (.split 1 12 l393 (.split 1 13 l594 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1751 : Cert := (.split 6 1 (.leaf [11,4,5,14,0,7,8,9] [13,6,1,2,10] 0 3) (.split 6 2 l23 (.split 6 3 (.leaf [11,3,4,6] [13,0,1,2,10] 1 3) (.split 6 4 l24 (.split 6 5 (.leaf [11,4,5,6] [13,0,1,2,10] 2 3) (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 (.leaf [11,4,5,14,0,7,8,9] [13,6,10,2] 0 2) (.split 6 11 l28 (.split 6 12 (.leaf [11,4,6,12] [13,0,1,2,10] 1 3) (.split 6 13 l846 (.dead 6)))))))))))))
noncomputable def d1752 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2,10] 0 4) (.split 5 1 l671 (.split 5 2 l700 (.split 5 3 (.leaf [11,3,4,5] [13,0,1,2,10] 1 3) (.split 5 4 l137 (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2,10] 0 3) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2,10] 0 3) (.split 5 9 (.leaf [11,4,5,9] [13,0,1,2,10] 0 3) (.split 5 10 (.leaf [11,3,4,5,10] [13,6,14] 1 0) (.split 5 11 (.leaf [11,4,5] [13,0,1,2,10] 0 3) (.split 5 12 (.leaf [11,3,12,5] [13,0,1,2,10] 2 3) (.split 5 14 d1751 (.dead 5)))))))))))))
noncomputable def d1753 : Cert := (.split 14 2 l68 (.split 14 3 l403 (.split 14 4 l69 (.split 14 5 l404 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d1725 (.split 14 11 l74 (.split 14 12 l405 (.split 14 13 d1752 (.dead 14)))))))))))))
noncomputable def d1779 : Cert := (.split 5 0 (.leaf [11,4,5,0,7,8,9] [13,6,14,1,2] 0 2) (.split 5 1 (.leaf [11,3,4,5,1,10] [13,0,7,8,2,14] 1 1) (.split 5 2 (.leaf [11,4,5,2] [13,6] 0 0) (.split 5 3 (.leaf [11,3,4,5] [13,0,1,2,14] 1 1) (.split 5 4 (.leaf [11,4,5] [13,6] 1 0) (.split 5 7 (.leaf [11,4,5,7,8,9] [13,0,1,2,14] 0 1) (.split 5 8 (.leaf [11,4,5,8,9] [13,0,1,2,14] 0 1) (.split 5 9 l599 (.split 5 10 (.leaf [11,3,4,5,10] [13,0,1,2,14] 1 1) (.split 5 11 (.leaf [11,4,5] [13,0,1,2,14] 0 1) (.split 5 12 (.leaf [11,3,12,5] [13,0,1,2,14] 2 1) (.split 5 14 l846 (.dead 5)))))))))))))
noncomputable def d1780 : Cert := (.split 6 1 l415 (.split 6 2 l23 (.split 6 3 l416 (.split 6 4 l24 (.split 6 5 l417 (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 l418 (.split 6 11 l28 (.split 6 12 l419 (.split 6 13 d1779 (.dead 6)))))))))))))
noncomputable def d1781 : Cert := (.split 2 0 l10 (.split 2 1 d1578 (.split 2 4 d1639 (.split 2 5 l11 (.split 2 6 d1701 (.split 2 7 l12 (.split 2 8 l13 (.split 2 9 l14 (.split 2 10 d1753 (.split 2 12 l15 (.split 2 13 l16 (.split 2 14 d1780 (.dead 2)))))))))))))
noncomputable def d1784 : Cert := (.split 13 1 l61 (.split 13 2 (.leaf [11,4,6,0,7,8,9] [13,2,3,12,5] 0 0) (.split 13 3 l62 (.split 13 4 d1511 (.split 13 5 l63 (.split 13 7 d1525 (.split 13 8 d1538 (.split 13 9 l64 (.split 13 10 l65 (.split 13 11 d1781 (.split 13 12 l66 (.split 13 14 l67 (.dead 13)))))))))))))
noncomputable def d1810 : Cert := (.split 5 0 l474 (.split 5 1 (.leaf [11,4,5,1,2] [13,0,7,8,9,14] 0 1) (.split 5 2 (.leaf [11,4,5,2] [13,0,7,8,9,14] 0 1) (.split 5 3 (.leaf [11,3,4,5] [13,0,7,8,9,14] 1 1) (.split 5 4 (.leaf [11,4,5] [13,0,7,8,9,14] 1 1) (.split 5 7 l534 (.split 5 8 l577 (.split 5 9 (.leaf [11,4,5,9,2] [13,6] 0 0) (.split 5 10 (.leaf [11,3,4,5,10] [13,0,7,8,9,14] 1 1) (.split 5 11 (.leaf [11,4,5] [13,0,7,8,9,14] 0 1) (.split 5 12 (.leaf [11,3,12,5] [13,0,7,8,9,14] 2 1) (.split 5 14 l846 (.dead 5)))))))))))))
noncomputable def d1811 : Cert := (.split 6 1 (.leaf [11,4,6,1,2] [13,0,7,8,9,14] 0 1) (.split 6 2 l23 (.split 6 3 (.leaf [11,3,4,6] [13,0,7,8,9,14] 1 1) (.split 6 4 l24 (.split 6 5 (.leaf [11,4,5,6] [13,0,7,8,9,14] 2 1) (.split 6 7 l25 (.split 6 8 l26 (.split 6 9 l27 (.split 6 10 (.leaf [11,3,4,6,10] [13,0,7,8,9,14] 1 1) (.split 6 11 l28 (.split 6 12 (.leaf [11,4,6,12] [13,0,7,8,9,14] 1 1) (.split 6 13 d1810 (.dead 6)))))))))))))
noncomputable def d1812 : Cert := (.split 9 0 (.leaf [11,4,6,14,1,2] [13,0,7,8,9] 0 1) (.split 9 3 (.leaf [11,4,6,14,1,2] [13,0,7,8,9,3,12,5] 0 0) (.split 9 4 d578 (.split 9 5 (.leaf [11,4,6,14,1,2] [13,0,7,8,9,5] 0 0) (.split 9 6 d1312 (.split 9 7 (.leaf [11,4,6,14,1,2] [13,0,7,8,9] 0 2) (.split 9 8 (.leaf [11,4,6,14,1,2] [13,0,7,8,9] 0 3) (.split 9 10 (.leaf [11,4,6,14,1,2] [13,0,7,8,9,10,3,12,5] 0 0) (.split 9 11 d1784 (.split 9 12 (.leaf [11,4,6,14,1,2] [13,0,7,8,9,12,5] 0 0) (.split 9 13 (.leaf [11,4,6,14,1,2] [13,0,7,8,9] 0 0) (.split 9 14 d1811 (.dead 9)))))))))))))
noncomputable def cert : Cert := d1812

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 11 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30086_aux

theorem PEqualNP.Outside.L_lib_30086 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30086_aux.sound 15 PEqualNP.Outside.L_lib_30086_aux.NN 11 13 PEqualNP.Outside.L_lib_30086_aux.arcs PEqualNP.Outside.L_lib_30086_aux.cert (by decide) PEqualNP.Outside.L_lib_30086_aux.ok
