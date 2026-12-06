import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30793_aux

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

def NN : List (List ℕ) := [[1, 11], [2, 3], [3, 12], [4, 5], [13, 14], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2], [3, 4], [5, 6, 14, 15], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7], [0, 1]]

def arcs : List ℕ := [1,11,34,35,67,76,100,101,141,142,166,177,199,200,232,233,265,266,288,298,320,338,353,354,387,388,421,422,430,431,453,454,463,464,485,486,496,517,518,550,551,576,577]

noncomputable def l10 : Cert := (.leaf [11,2,0] [12,3,5,6,8,10,18,1] 0 1)
noncomputable def l11 : Cert := (.leaf [11,2,5,17,7,9,0] [12,3,4,13,6,8,10,18,1] 0 1)
noncomputable def l12 : Cert := (.leaf [11,2,7,9,0] [12,3,5,6,8,10,18,1] 0 1)
noncomputable def l13 : Cert := (.leaf [11,2,9,0] [12,3,5,6,8,10,18,1] 0 1)
noncomputable def l14 : Cert := (.leaf [11,2] [12,3,5,6,7,9,0,1] 0 1)
noncomputable def l15 : Cert := (.leaf [11,2,13,5,17,7,9,0] [12,3,4,14,6,8,10,18,1] 0 1)
noncomputable def l16 : Cert := (.leaf [11,2,14,5,17,7,9,0] [12,3,4,13,6,8,10,18,1] 0 1)
noncomputable def l17 : Cert := (.leaf [11,2,15,5,17,7,9,0] [12,3,4,13,6,8,10,18,1] 0 1)
noncomputable def l18 : Cert := (.leaf [11,2,16,5,17,7,9,0] [12,3,4,13,6,8,10,18,1] 0 1)
noncomputable def l19 : Cert := (.leaf [11,2,17,7,9,0] [12,3,5,6,8,10,18,1] 0 1)
noncomputable def l22 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,2] 1 0)
noncomputable def l23 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6] 1 1)
noncomputable def l24 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6] 1 0)
noncomputable def l25 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6] 1 2)
noncomputable def l26 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,14,6] 1 2)
noncomputable def l27 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,15] 1 3)
noncomputable def l28 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,16] 1 3)
noncomputable def l29 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,2] 1 0)
noncomputable def l30 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8] 1 1)
noncomputable def l31 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8] 1 3)
noncomputable def l32 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8] 1 0)
noncomputable def l33 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8] 1 2)
noncomputable def l34 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,14,6,8] 1 2)
noncomputable def l35 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,15] 1 3)
noncomputable def l36 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,16] 1 3)
noncomputable def l37 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,2] 1 0)
noncomputable def l38 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10] 1 1)
noncomputable def l39 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10] 1 3)
noncomputable def l40 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10] 1 4)
noncomputable def l41 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10] 1 0)
noncomputable def l42 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10] 1 2)
noncomputable def l43 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,14,6,8,10] 1 2)
noncomputable def l44 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,15] 1 3)
noncomputable def l45 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,16] 1 3)
noncomputable def l56 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,2] 1 0)
noncomputable def l57 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,14,16,2] 1 0)
noncomputable def l58 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,14,16] 1 1)
noncomputable def l59 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,14,16] 1 0)
noncomputable def l60 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,13,14,16] 1 2)
noncomputable def l61 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,14,16] 1 2)
noncomputable def l62 : Cert := (.leaf [11,1,3,5,6,7,9,0] [12,4,13,15,16] 1 3)
noncomputable def l63 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18,2] 1 0)
noncomputable def l64 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 1)
noncomputable def l65 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 3)
noncomputable def l66 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 4)
noncomputable def l67 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 5)
noncomputable def l68 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 0)
noncomputable def l69 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18] 1 2)
noncomputable def l70 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,14,6,8,10,18] 1 2)
noncomputable def l71 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18,15] 1 3)
noncomputable def l72 : Cert := (.leaf [11,1,3,5,17,7,9,0] [12,4,13,6,8,10,18,16] 1 3)
noncomputable def l192 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 1)
noncomputable def l193 : Cert := (.leaf [11,1,2] [12,4,13,6,7,9,0] 1 1)
noncomputable def l194 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 2)
noncomputable def l195 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 3)
noncomputable def l196 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 4)
noncomputable def l197 : Cert := (.leaf [11,1,2] [12,3,5,6,8,9,0] 1 4)
noncomputable def l198 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 5)
noncomputable def l199 : Cert := (.leaf [11,1,2] [12,3,5,6,8,10,0] 1 5)
noncomputable def l200 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0] 1 0)
noncomputable def l201 : Cert := (.leaf [11,1,2] [12,4,13,6,7,9,0] 1 2)
noncomputable def l202 : Cert := (.leaf [11,1,2] [12,4,14,6,7,9,0] 1 2)
noncomputable def l203 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0,15] 1 2)
noncomputable def l204 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0,16] 1 2)
noncomputable def l205 : Cert := (.leaf [11,1,2] [12,3,5,17,7,9,0] 1 3)
noncomputable def l206 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,0,18] 1 6)
noncomputable def l212 : Cert := (.leaf [11,2,3,0] [12,4,13,5,6,8,10,18,1] 0 3)
noncomputable def l213 : Cert := (.leaf [11,2,3] [12,4,13,5,6,7,9,0,1] 1 3)
noncomputable def l214 : Cert := (.leaf [11,2,3,7,9,0] [12,4,13,5,6,8,10,18,1] 0 3)
noncomputable def l215 : Cert := (.leaf [11,2,3,9,0] [12,4,13,5,6,8,10,18,1] 0 3)
noncomputable def l216 : Cert := (.leaf [11,2,3] [12,4,13,5,6,7,9,0,1] 0 3)
noncomputable def l217 : Cert := (.leaf [11,1,5,6,7,9,0] [12,3] 1 0)
noncomputable def l218 : Cert := (.leaf [11,2,3,17,7,9,0] [12,4,13,5,6,8,10,18,1] 0 3)
noncomputable def l220 : Cert := (.leaf [11,1,5,17,7,9,0] [12,3,4,13,6] 1 1)
noncomputable def l221 : Cert := (.leaf [11,1,5,17,7,9,0] [12,3,4,13,6,8] 1 1)
noncomputable def l226 : Cert := (.leaf [11,1,3] [12,4,13,5,6,8,10,18] 1 3)
noncomputable def l237 : Cert := (.leaf [11,2,4,13,5,17,7,9,0] [12,3,6,8,10,18,1] 0 1)
noncomputable def l238 : Cert := (.leaf [11,2,4,13,6,7,9,0] [12,3,8,10,18,1] 0 1)
noncomputable def l239 : Cert := (.leaf [11,2,4,13,6,7,9,0] [12,3,10,18,1] 0 1)
noncomputable def l240 : Cert := (.leaf [11,2,4,14,5,17,7,9,0] [12,3,13,6,8,10,18,1] 0 1)
noncomputable def l241 : Cert := (.leaf [11,2,4,13,5,17,7,9,0] [12,3,14,6,8,10,18,1] 0 1)
noncomputable def l242 : Cert := (.leaf [11,2,4,13,5,17,7,9,0] [12,3,15,6,8,10,18,1] 0 1)
noncomputable def l243 : Cert := (.leaf [11,2,4,13,5,17,7,9,0] [12,3,16,6,8,10,18,1] 0 1)
noncomputable def l244 : Cert := (.leaf [11,2,4,13,6,7,9,0] [12,3,18,1] 0 1)
noncomputable def l308 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 1)
noncomputable def l309 : Cert := (.leaf [11,1,2,6,8,10,18] [12,4,13,5,17,7,9,0] 1 1)
noncomputable def l310 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 2)
noncomputable def l311 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 4)
noncomputable def l312 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 5)
noncomputable def l313 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 0)
noncomputable def l314 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0,13] 1 2)
noncomputable def l315 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0,14] 1 2)
noncomputable def l316 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0,15] 1 2)
noncomputable def l317 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0,16] 1 2)
noncomputable def l318 : Cert := (.leaf [11,1,2,6,8,10,18] [12,3,5,17,7,9,0] 1 3)
noncomputable def l345 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,1] 0 1)
noncomputable def l346 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7] 0 1)
noncomputable def l347 : Cert := (.leaf [11,2,6,8,9,0] [12,4,13,5,17,7] 0 1)
noncomputable def l348 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7] 0 2)
noncomputable def l349 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,10,18] 0 2)
noncomputable def l350 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7] 0 0)
noncomputable def l351 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,13] 0 2)
noncomputable def l352 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,14] 0 2)
noncomputable def l353 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,15] 0 2)
noncomputable def l354 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,16] 0 2)
noncomputable def l355 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7] 0 3)
noncomputable def l356 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,18] 0 2)
noncomputable def l360 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,1] 0 1)
noncomputable def l361 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9] 0 1)
noncomputable def l362 : Cert := (.leaf [11,2,6,8,10,0] [12,4,13,5,17,7,9] 0 1)
noncomputable def l363 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9] 0 2)
noncomputable def l364 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9] 0 4)
noncomputable def l365 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9] 0 0)
noncomputable def l366 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,13] 0 2)
noncomputable def l367 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,14] 0 2)
noncomputable def l368 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,15] 0 2)
noncomputable def l369 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,16] 0 2)
noncomputable def l370 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9] 0 3)
noncomputable def l371 : Cert := (.leaf [11,2,6,8,10,0] [12,3,5,17,7,9,18] 0 2)
noncomputable def l381 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,1] 0 1)
noncomputable def l382 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17] 0 1)
noncomputable def l383 : Cert := (.leaf [11,2,6,7,9,0] [12,4,13,5,17] 0 1)
noncomputable def l384 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17] 0 2)
noncomputable def l385 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,8,10,18] 0 2)
noncomputable def l386 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,10,18] 0 2)
noncomputable def l387 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17] 0 0)
noncomputable def l388 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,13] 0 2)
noncomputable def l389 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,14] 0 2)
noncomputable def l390 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,15] 0 2)
noncomputable def l391 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,16] 0 2)
noncomputable def l392 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,18] 0 2)
noncomputable def l411 : Cert := (.leaf [11,1,3,6,8,10,18] [12,4,13,5,17,7,9,0,2] 1 0)
noncomputable def l413 : Cert := (.leaf [11,1,3,6,8,9,0] [12,4,13,5,17,7,2] 1 0)
noncomputable def l414 : Cert := (.leaf [11,1,3,6,8,10,0] [12,4,13,5,17,7,9,2] 1 0)
noncomputable def l415 : Cert := (.leaf [11,1,3,6,7,9,0] [12,4,13,5,17,2] 1 0)
noncomputable def l417 : Cert := (.leaf [11,2,6,8,9] [12,3,5,17,7,0,1] 2 1)
noncomputable def l418 : Cert := (.leaf [11,2,6,8,9] [12,3,5,17,7,0,1] 3 1)
noncomputable def l419 : Cert := (.leaf [11,2,6,8,9] [12,3,5,17,7,0,1] 0 1)
noncomputable def l428 : Cert := (.leaf [11,2,6,7] [12,3,5,17,0,1] 2 1)
noncomputable def l429 : Cert := (.leaf [11,2,6,7] [12,3,5,17,9,0,1] 2 1)
noncomputable def l430 : Cert := (.leaf [11,1,5,17] [12,3,6,7] 0 2)
noncomputable def l431 : Cert := (.leaf [11,1,5,17,7] [12,3,6,8,9,0] 0 2)
noncomputable def l432 : Cert := (.leaf [11,1,5,17,7] [12,3,6,8,9,0] 0 3)
noncomputable def l433 : Cert := (.leaf [11,1,5,17,7] [12,3,6,8,10,0] 0 4)
noncomputable def l434 : Cert := (.leaf [11,1,5,17,7] [12,3,6,8,9,0,18] 0 5)
noncomputable def l445 : Cert := (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 1)
noncomputable def l447 : Cert := (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 2)
noncomputable def l456 : Cert := (.leaf [11,1,2,8,10,18] [12,3,5,17,7,9,0] 1 3)
noncomputable def l457 : Cert := (.leaf [11,2,8,9,0] [12,3,10,18,1] 0 1)
noncomputable def l458 : Cert := (.leaf [11,2,8,9,0] [12,3,18,1] 0 1)
noncomputable def l480 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,1] 0 1)
noncomputable def l481 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6] 0 2)
noncomputable def l484 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,17] 0 3)
noncomputable def l487 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,7] 0 1)
noncomputable def l489 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,7] 0 2)
noncomputable def l497 : Cert := (.leaf [11,2,8,9,0] [12,3,5,17,7] 0 3)
noncomputable def l503 : Cert := (.leaf [11,2,8,10,0] [12,3,5,6,7,9] 0 1)
noncomputable def l505 : Cert := (.leaf [11,2,8,10,0] [12,3,5,6,7,9] 0 2)
noncomputable def l513 : Cert := (.leaf [11,2,8,10,0] [12,3,5,17,7,9] 0 3)
noncomputable def l571 : Cert := (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 1)
noncomputable def l573 : Cert := (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 2)
noncomputable def l575 : Cert := (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 4)
noncomputable def l583 : Cert := (.leaf [11,1,2,10,18] [12,3,5,17,7,9,0] 1 3)
noncomputable def l584 : Cert := (.leaf [11,2,10,0] [12,3,18,1] 0 1)
noncomputable def l610 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7,1] 0 1)
noncomputable def l612 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7] 0 1)
noncomputable def l613 : Cert := (.leaf [11,2,10,0] [12,4,13,6,7] 0 1)
noncomputable def l614 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7] 0 2)
noncomputable def l615 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7] 0 3)
noncomputable def l618 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7] 0 0)
noncomputable def l619 : Cert := (.leaf [11,2,10,0] [12,4,13,6,7] 0 2)
noncomputable def l620 : Cert := (.leaf [11,2,10,0] [12,4,14,6,7] 0 2)
noncomputable def l621 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7,15] 0 2)
noncomputable def l622 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7,16] 0 2)
noncomputable def l623 : Cert := (.leaf [11,2,10,0] [12,3,5,17,7] 0 3)
noncomputable def l626 : Cert := (.leaf [11,2,10,0] [12,3,5,6,8,1] 0 1)
noncomputable def l627 : Cert := (.leaf [11,2,10,0] [12,3,5,6,8] 0 2)
noncomputable def l628 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7,8] 0 4)
noncomputable def l629 : Cert := (.leaf [11,2,10,0] [12,3,5,6,8,17] 0 3)
noncomputable def l754 : Cert := (.leaf [11,2,18,0] [12,3,5,6,7,9,1] 0 1)
noncomputable def l756 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9] 1 1)
noncomputable def l757 : Cert := (.leaf [11,1,2,18] [12,4,13,6,7,9] 1 1)
noncomputable def l758 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9] 1 2)
noncomputable def l759 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9] 1 3)
noncomputable def l760 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9] 1 4)
noncomputable def l761 : Cert := (.leaf [11,1,2,18] [12,3,5,6,8,9] 1 4)
noncomputable def l763 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9] 1 0)
noncomputable def l764 : Cert := (.leaf [11,1,2,18] [12,4,13,6,7,9] 1 2)
noncomputable def l765 : Cert := (.leaf [11,1,2,18] [12,4,14,6,7,9] 1 2)
noncomputable def l766 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9,15] 1 2)
noncomputable def l767 : Cert := (.leaf [11,1,2,18] [12,3,5,6,7,9,16] 1 2)
noncomputable def l768 : Cert := (.leaf [11,1,2,18] [12,3,5,17,7,9] 1 3)
noncomputable def l794 : Cert := (.leaf [11,1,2] [12,3,5,6,7,8,10,18] 1 4)
noncomputable def l795 : Cert := (.leaf [11,1,3] [12,4,13,6,7,8,10,18] 1 4)
noncomputable def l860 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,8,10,18,1] 0 1)
noncomputable def l861 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,10,18,1] 0 1)
noncomputable def l862 : Cert := (.leaf [11,2,6,7,9,0] [12,3,5,17,18,1] 0 1)
noncomputable def l867 : Cert := (.leaf [11,2,8,10,18,7] [12,3,5,6,0,1] 2 1)
noncomputable def l868 : Cert := (.leaf [11,2,8,10,18,7] [12,3,5,6,9,0,1] 2 1)
noncomputable def l869 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,10,18,1] 0 1)
noncomputable def l870 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,18,1] 0 1)
noncomputable def l880 : Cert := (.leaf [11,1,3,6] [12,4,13,5,17,7,8,10,18] 0 5)
noncomputable def l882 : Cert := (.leaf [11,1,3,13,6] [12,4,14,5,17,7,8,10,18] 0 5)
noncomputable def l883 : Cert := (.leaf [11,1,3,14,6] [12,4,13,5,17,7,8,10,18] 0 5)
noncomputable def l884 : Cert := (.leaf [11,1,3,15,6] [12,4,13,5,17,7,8,10,18] 0 5)
noncomputable def l885 : Cert := (.leaf [11,1,3,16,6] [12,4,13,5,17,7,8,10,18] 0 5)
noncomputable def l912 : Cert := (.leaf [11,2,10,18,7] [12,3,5,6,8,9,0,1] 2 1)
noncomputable def l913 : Cert := (.leaf [11,2,10,18,7] [12,3,5,6,8,9,0,1] 0 1)
noncomputable def l915 : Cert := (.leaf [11,2,10,18,7,9] [12,3,5,6,8,0,1] 2 1)
noncomputable def l956 : Cert := (.leaf [11,2,18,7,9] [12,3,5,6,8,10,0,1] 0 1)
noncomputable def l957 : Cert := (.leaf [11,2,18,7,9] [12,3,5,6,8,10,0,1] 2 1)
noncomputable def l960 : Cert := (.leaf [11,1,2] [12,3,5,6,7,9,10,18] 1 5)
noncomputable def l961 : Cert := (.leaf [11,1,3] [12,4,13,6,7,9,10,18] 1 5)
noncomputable def l971 : Cert := (.leaf [11,1,5,17,7,0] [12,4,13,6,8,9,10,18] 1 5)
noncomputable def l972 : Cert := (.leaf [11,1,5,17,7] [12,4,13,6,8,9,10,18] 1 5)
noncomputable def l973 : Cert := (.leaf [11,2,3,5,17,7] [12,4,13,6,8,9,10,18] 1 5)
noncomputable def l974 : Cert := (.leaf [11,1,3,5,17,7] [12,4,13,6,8,9,10,18] 2 5)
noncomputable def l975 : Cert := (.leaf [11,1,5,17,7] [12,4,13,6,8,9,10,18] 2 5)
noncomputable def l976 : Cert := (.leaf [11,1,5,17,7] [12,4,13,6,8,9,10,18] 0 5)
noncomputable def l977 : Cert := (.leaf [11,1,5,17,7,13] [12,4,14,6,8,9,10,18] 2 5)
noncomputable def l978 : Cert := (.leaf [11,1,5,17,7,14] [12,4,13,6,8,9,10,18] 2 5)
noncomputable def l979 : Cert := (.leaf [11,1,5,17,7,15] [12,4,13,6,8,9,10,18] 2 5)
noncomputable def l980 : Cert := (.leaf [11,1,5,17,7,16] [12,4,13,6,8,9,10,18] 2 5)
noncomputable def l981 : Cert := (.leaf [11,1,5,17,7] [12,4,13,6,8,9,10,18] 3 5)
noncomputable def l1014 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,10,18,1] 0 1)
noncomputable def l1015 : Cert := (.leaf [11,2,6,8,9,0] [12,3,5,17,7,18,1] 0 1)
noncomputable def l1031 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,7,10,18,1] 0 1)
noncomputable def l1032 : Cert := (.leaf [11,2,8,9,0] [12,3,5,6,7,18,1] 0 1)
noncomputable def l1039 : Cert := (.leaf [11,2,10,0] [12,3,5,6,7,18,1] 0 1)
noncomputable def l1040 : Cert := (.leaf [11,2,10,18,9] [12,3,5,6,8,0,1] 2 1)
noncomputable def l1041 : Cert := (.leaf [11,2,10,0] [12,3,5,6,8,18,1] 0 1)
noncomputable def l1074 : Cert := (.leaf [11,2,18,9] [12,3,5,6,8,10,0,1] 0 1)
noncomputable def l1075 : Cert := (.leaf [11,2,18,9] [12,3,5,6,8,10,0,1] 2 1)
noncomputable def l1077 : Cert := (.leaf [11,2,4,13,6,8,10,18] [12,3,5,17,7,9,0,1] 0 1)
noncomputable def l1078 : Cert := (.leaf [11,2,6,8,10,18] [12,3,5,17,7,9,0,1] 0 1)
noncomputable def l1079 : Cert := (.leaf [11,2,8,10,18] [12,3,5,6,7,9,0,1] 0 1)
noncomputable def l1080 : Cert := (.leaf [11,2,10,18] [12,3,5,6,7,9,0,1] 0 1)
noncomputable def l1081 : Cert := (.leaf [11,2,18] [12,3,5,6,7,9,0,1] 0 1)
noncomputable def l1174 : Cert := (.leaf [11,1,2] [12,3,5,6,8,10,18,17] 1 3)
noncomputable def l1175 : Cert := (.leaf [11,1,3] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1176 : Cert := (.leaf [11,1,5,0] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1177 : Cert := (.leaf [11,1,5] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1178 : Cert := (.leaf [11,2,3,5] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1179 : Cert := (.leaf [11,1,3,5] [12,4,13,6,8,10,18,17] 2 3)
noncomputable def l1180 : Cert := (.leaf [11,1,5,7,9,0] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1181 : Cert := (.leaf [11,1,5,9,0] [12,4,13,6,8,10,18,17] 1 3)
noncomputable def l1182 : Cert := (.leaf [11,1,5] [12,4,13,6,8,10,18,17] 0 3)
noncomputable def l1183 : Cert := (.leaf [11,1,5,13] [12,4,14,6,8,10,18,17] 2 3)
noncomputable def l1184 : Cert := (.leaf [11,1,5,14] [12,4,13,6,8,10,18,17] 2 3)
noncomputable def l1185 : Cert := (.leaf [11,1,5,15] [12,4,13,6,8,10,18,17] 2 3)
noncomputable def l1186 : Cert := (.leaf [11,1,5,16] [12,4,13,6,8,10,18,17] 2 3)
noncomputable def l1250 : Cert := (.leaf [11,2,10,18,17,7,9] [12,3,5,6,8,0,1] 2 1)
noncomputable def l1303 : Cert := (.leaf [11,2,3,0] [12,4,13,6,7,8,10,18,1] 0 4)
noncomputable def l1304 : Cert := (.leaf [11,2,3] [12,4,13,6,7,9,0,1] 1 4)
noncomputable def l1305 : Cert := (.leaf [11,2,3,9,0] [12,4,13,6,7,8,10,18,1] 0 4)
noncomputable def l1306 : Cert := (.leaf [11,2,3] [12,4,13,6,7,9,0,1] 0 4)
noncomputable def l1307 : Cert := (.leaf [11,1,7,9,0] [12,3] 1 0)
noncomputable def l1323 : Cert := (.leaf [11,1,7,9,0] [12,3,5,6,8] 1 1)
noncomputable def l1324 : Cert := (.leaf [11,1,7,9,0] [12,3,5,6,8] 1 2)
noncomputable def l1325 : Cert := (.leaf [11,1,7,9,0] [12,3,5,6,8,17] 1 3)
noncomputable def l1330 : Cert := (.leaf [11,2,3,5,17,0] [12,4,13,6,7,8,10,18,1] 0 4)
noncomputable def l1331 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17,2] 1 1)
noncomputable def l1332 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17] 1 1)
noncomputable def l1333 : Cert := (.leaf [11,1,7,9,0] [12,4,13,5,17] 1 1)
noncomputable def l1334 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17] 1 2)
noncomputable def l1335 : Cert := (.leaf [11,2,3,5,17,9,0] [12,4,13,6,7,8,10,18,1] 0 4)
noncomputable def l1336 : Cert := (.leaf [11,2,3,5,17] [12,4,13,6,7,9,0,1] 0 4)
noncomputable def l1337 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17] 1 0)
noncomputable def l1338 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17,13] 1 2)
noncomputable def l1339 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17,14] 1 2)
noncomputable def l1340 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17,15] 1 2)
noncomputable def l1341 : Cert := (.leaf [11,1,7,9,0] [12,3,5,17,16] 1 2)
noncomputable def l1347 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0,2] 1 0)
noncomputable def l1348 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 1)
noncomputable def l1349 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 3)
noncomputable def l1350 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 4)
noncomputable def l1351 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 5)
noncomputable def l1352 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 0)
noncomputable def l1353 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0] 1 2)
noncomputable def l1354 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,14,6,7,9,0] 1 2)
noncomputable def l1355 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0,15] 1 3)
noncomputable def l1356 : Cert := (.leaf [11,1,3,5,17,8,10,18] [12,4,13,6,7,9,0,16] 1 3)
noncomputable def l1357 : Cert := (.leaf [11,2,3,5,17,8,9,0] [12,4,13,6,7,1] 0 4)
noncomputable def l1358 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7,2] 1 0)
noncomputable def l1359 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7] 1 1)
noncomputable def l1360 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7] 1 3)
noncomputable def l1361 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7,10,18] 1 4)
noncomputable def l1362 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7] 1 0)
noncomputable def l1363 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7] 1 2)
noncomputable def l1364 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,14,6,7] 1 2)
noncomputable def l1365 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7,15] 1 3)
noncomputable def l1366 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7,16] 1 3)
noncomputable def l1367 : Cert := (.leaf [11,1,3,5,17,8,9,0] [12,4,13,6,7,18] 1 4)
noncomputable def l1371 : Cert := (.leaf [11,2,3,5,17,8,10,0] [12,4,13,6,7,9,1] 0 4)
noncomputable def l1372 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9,2] 1 0)
noncomputable def l1373 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9] 1 1)
noncomputable def l1374 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9] 1 3)
noncomputable def l1375 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9] 1 4)
noncomputable def l1376 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9] 1 0)
noncomputable def l1377 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9] 1 2)
noncomputable def l1378 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,14,6,7,9] 1 2)
noncomputable def l1379 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9,15] 1 3)
noncomputable def l1380 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9,16] 1 3)
noncomputable def l1381 : Cert := (.leaf [11,1,3,5,17,8,10,0] [12,4,13,6,7,9,18] 1 4)
noncomputable def l1385 : Cert := (.leaf [11,1,3,10,0] [12,4,13,6,7,8] 1 4)
noncomputable def l1386 : Cert := (.leaf [11,1,3,18] [12,4,13,6,7,8] 1 4)
noncomputable def l1387 : Cert := (.leaf [11,1,3,5,10,0] [12,4,13,6,7,8] 1 4)
noncomputable def l1407 : Cert := (.leaf [11,1,7,0] [12,3,5,6,8,9] 1 4)
noncomputable def l1408 : Cert := (.leaf [11,2,8,9] [12,3,7,0,1] 0 1)
noncomputable def l1410 : Cert := (.leaf [11,1,7] [12,3,5,6,8,9,0] 0 4)
noncomputable def l1411 : Cert := (.leaf [11,1,7] [12,3,5,6,8,10,0] 0 5)
noncomputable def l1412 : Cert := (.leaf [11,1,7] [12,3,5,6,8,9,0,18] 0 6)
noncomputable def l1446 : Cert := (.leaf [11,2,3,5,17,10,0] [12,4,13,6,7,8,1] 0 4)
noncomputable def l1447 : Cert := (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,8] 1 4)
noncomputable def l1448 : Cert := (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,8,18] 1 4)
noncomputable def l1506 : Cert := (.leaf [11,2,3,5,17,18,0] [12,4,13,6,7,9,1] 0 4)
noncomputable def l1507 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9,2] 1 0)
noncomputable def l1508 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9] 1 1)
noncomputable def l1509 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9] 1 3)
noncomputable def l1510 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9] 1 4)
noncomputable def l1511 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,8,9] 1 4)
noncomputable def l1512 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9] 1 0)
noncomputable def l1513 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9] 1 2)
noncomputable def l1514 : Cert := (.leaf [11,1,3,5,17,18] [12,4,14,6,7,9] 1 2)
noncomputable def l1515 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9,15] 1 3)
noncomputable def l1516 : Cert := (.leaf [11,1,3,5,17,18] [12,4,13,6,7,9,16] 1 3)
noncomputable def l1613 : Cert := (.leaf [11,2,3,5,17,7,0] [12,4,13,6,8,9,10,18,1] 0 5)
noncomputable def l1614 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7,2] 1 1)
noncomputable def l1615 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7] 1 1)
noncomputable def l1616 : Cert := (.leaf [11,1,9,0] [12,4,13,6,7] 1 1)
noncomputable def l1617 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7] 1 2)
noncomputable def l1618 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7] 1 3)
noncomputable def l1619 : Cert := (.leaf [11,2,3,5,17,7] [12,4,13,6,8,9,0,1] 0 5)
noncomputable def l1620 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7] 1 0)
noncomputable def l1621 : Cert := (.leaf [11,1,9,0] [12,4,13,6,7] 1 2)
noncomputable def l1622 : Cert := (.leaf [11,1,9,0] [12,4,14,6,7] 1 2)
noncomputable def l1623 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7,15] 1 2)
noncomputable def l1624 : Cert := (.leaf [11,1,9,0] [12,3,5,6,7,16] 1 2)
noncomputable def l1625 : Cert := (.leaf [11,1,9,0] [12,3,5,17,7] 1 3)
noncomputable def l1661 : Cert := (.leaf [11,2,3,5,17,7,10,0] [12,4,13,6,8,9,1] 0 5)
noncomputable def l1662 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9,2] 1 0)
noncomputable def l1663 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9] 1 1)
noncomputable def l1664 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9] 1 3)
noncomputable def l1665 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9] 1 4)
noncomputable def l1666 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9] 1 0)
noncomputable def l1667 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9] 1 2)
noncomputable def l1668 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,14,6,8,9] 1 2)
noncomputable def l1669 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9,15] 1 3)
noncomputable def l1670 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9,16] 1 3)
noncomputable def l1671 : Cert := (.leaf [11,1,3,5,17,7,10,0] [12,4,13,6,8,9,18] 1 5)
noncomputable def l1928 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0,2] 1 0)
noncomputable def l1929 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 1)
noncomputable def l1930 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 3)
noncomputable def l1931 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 4)
noncomputable def l1932 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 5)
noncomputable def l1933 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 0)
noncomputable def l1934 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0] 1 2)
noncomputable def l1935 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,14,6,7,9,0] 1 2)
noncomputable def l1936 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0,15] 1 3)
noncomputable def l1937 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0,16] 1 3)
noncomputable def l1938 : Cert := (.leaf [11,1,3,5,8,10,18] [12,4,13,6,7,9,0,17] 1 3)
noncomputable def l1957 : Cert := (.leaf [11,2,3,5,8,10,0] [12,4,13,6,7,9,1,17] 0 3)
noncomputable def l1958 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9,2] 1 0)
noncomputable def l1959 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9] 1 1)
noncomputable def l1960 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9] 1 3)
noncomputable def l1961 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9] 1 4)
noncomputable def l1962 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9] 1 0)
noncomputable def l1963 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9] 1 2)
noncomputable def l1964 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,14,6,7,9] 1 2)
noncomputable def l1965 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9,15] 1 3)
noncomputable def l1966 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9,16] 1 3)
noncomputable def l1967 : Cert := (.leaf [11,1,3,5,8,10,0] [12,4,13,6,7,9,17] 1 3)
noncomputable def l1968 : Cert := (.leaf [11,2,3,5,8,10,0] [12,4,13,6,7,9,18,1,17] 0 3)
noncomputable def d26 : Cert := (.split 9 1 (.leaf [11,1,3,5,17,7,9] [12,4,13,6,8,10,0,2] 1 0) (.split 9 2 (.leaf [11,1,0] [12,3,5,6,7,9,2] 1 1) (.split 9 3 (.leaf [11,1,0] [12,3,5,6,7,9] 1 1) (.split 9 4 (.leaf [11,1,0] [12,4,13,6,7,9] 1 1) (.split 9 5 (.leaf [11,1,0] [12,3,5,6,7,9] 1 2) (.split 9 6 (.leaf [11,1,0] [12,3,5,6,7,9] 1 3) (.split 9 7 (.leaf [11,1,0] [12,3,5,6,7,9] 1 4) (.split 9 8 (.leaf [11,1,0] [12,3,5,6,8,9] 1 4) (.split 9 11 (.leaf [11,2,3,5,17,7,9] [12,4,13,6,8,10,0,1] 0 6) (.split 9 12 (.leaf [11,1,0] [12,3,5,6,7,9] 1 0) (.split 9 13 (.leaf [11,1,0] [12,4,13,6,7,9] 1 2) (.split 9 14 (.leaf [11,1,0] [12,4,14,6,7,9] 1 2) (.split 9 15 (.leaf [11,1,0] [12,3,5,6,7,9,15] 1 2) (.split 9 16 (.leaf [11,1,0] [12,3,5,6,7,9,16] 1 2) (.split 9 17 (.leaf [11,1,0] [12,3,5,17,7,9] 1 3) (.split 9 18 (.leaf [11,2,3,5,17,7,9,18] [12,4,13,6,8,10,0,1] 0 6) (.dead 9)))))))))))))))))
noncomputable def d42 : Cert := (.split 0 2 d26 (.split 0 3 l192 (.split 0 4 l193 (.split 0 5 l194 (.split 0 6 l195 (.split 0 7 l196 (.split 0 8 l197 (.split 0 9 l198 (.split 0 10 l199 (.split 0 12 l200 (.split 0 13 l201 (.split 0 14 l202 (.split 0 15 l203 (.split 0 16 l204 (.split 0 17 l205 (.split 0 18 l206 (.dead 0)))))))))))))))))
noncomputable def d57 : Cert := (.split 2 0 l10 (.split 2 1 d42 (.split 2 4 (.leaf [11,2,4,13,6,8,10,18] [12,3,5,17,7,9,0,1] 0 6) (.split 2 5 l11 (.split 2 6 (.leaf [11,2,6,8,10,18] [12,3,5,17,7,9,0,1] 0 6) (.split 2 7 l12 (.split 2 8 (.leaf [11,2,8,10,18] [12,3,5,6,7,9,0,1] 0 6) (.split 2 9 l13 (.split 2 10 (.leaf [11,2,10,18] [12,3,5,6,7,9,0,1] 0 6) (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 (.leaf [11,2,18] [12,3,5,6,7,9,0,1] 0 6) (.dead 2)))))))))))))))))
noncomputable def d64 : Cert := (.split 18 2 l63 (.split 18 3 (.leaf [11,1,0] [12,3,5,6,8,10,18] 1 1) (.split 18 4 l64 (.split 18 5 (.leaf [11,1,0] [12,3,5,6,8,10,18] 1 2) (.split 18 6 l65 (.split 18 7 (.leaf [11,1,0] [12,3,5,6,7,8,10,18] 1 4) (.split 18 8 l66 (.split 18 9 (.leaf [11,1,0] [12,3,5,6,7,9,10,18] 1 5) (.split 18 10 l67 (.split 18 11 d57 (.split 18 12 l68 (.split 18 13 l69 (.split 18 14 l70 (.split 18 15 l71 (.split 18 16 l72 (.split 18 17 (.leaf [11,1,0] [12,3,5,6,8,10,18,17] 1 3) (.dead 18)))))))))))))))))
noncomputable def d87 : Cert := (.split 3 0 l212 (.split 3 1 l226 (.split 3 2 l213 (.split 3 6 l237 (.split 3 7 l214 (.split 3 8 l238 (.split 3 9 l215 (.split 3 10 l239 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 l240 (.split 3 14 l241 (.split 3 15 l242 (.split 3 16 l243 (.split 3 17 l218 (.split 3 18 l244 (.dead 3)))))))))))))))))
noncomputable def d126 : Cert := (.split 9 1 l360 (.split 9 2 l414 (.split 9 3 l361 (.split 9 4 l362 (.split 9 5 l363 (.split 9 6 l417 (.split 9 7 l364 (.split 9 8 l418 (.split 9 11 l419 (.split 9 12 l365 (.split 9 13 l366 (.split 9 14 l367 (.split 9 15 l368 (.split 9 16 l369 (.split 9 17 l370 (.split 9 18 l371 (.dead 9)))))))))))))))))
noncomputable def d148 : Cert := (.split 17 0 l428 (.split 17 1 l381 (.split 17 2 l415 (.split 17 3 l382 (.split 17 4 l383 (.split 17 5 l384 (.split 17 8 l385 (.split 17 9 l429 (.split 17 10 l386 (.split 17 11 l430 (.split 17 12 l387 (.split 17 13 l388 (.split 17 14 l389 (.split 17 15 l390 (.split 17 16 l391 (.split 17 18 l392 (.dead 17)))))))))))))))))
noncomputable def d166 : Cert := (.split 0 2 l411 (.split 0 3 l308 (.split 0 4 l309 (.split 0 5 l310 (.split 0 6 l431 (.split 0 7 l311 (.split 0 8 l432 (.split 0 9 l312 (.split 0 10 l433 (.split 0 12 l313 (.split 0 13 l314 (.split 0 14 l315 (.split 0 15 l316 (.split 0 16 l317 (.split 0 17 l318 (.split 0 18 l434 (.dead 0)))))))))))))))))
noncomputable def d174 : Cert := (.split 7 0 d126 (.split 7 1 l345 (.split 7 2 l413 (.split 7 3 l346 (.split 7 4 l347 (.split 7 5 l348 (.split 7 6 d148 (.split 7 10 l349 (.split 7 11 d166 (.split 7 12 l350 (.split 7 13 l351 (.split 7 14 l352 (.split 7 15 l353 (.split 7 16 l354 (.split 7 17 l355 (.split 7 18 l356 (.dead 7)))))))))))))))))
noncomputable def d194 : Cert := (.split 9 1 l360 (.split 9 2 l414 (.split 9 3 l361 (.split 9 4 l362 (.split 9 5 l363 (.split 9 6 l417 (.split 9 7 l364 (.split 9 8 l418 (.split 9 11 l419 (.split 9 12 l365 (.split 9 13 l366 (.split 9 14 l367 (.split 9 15 l368 (.split 9 16 l369 (.split 9 17 l370 (.split 9 18 l371 (.dead 9)))))))))))))))))
noncomputable def d216 : Cert := (.split 17 0 l428 (.split 17 1 l381 (.split 17 2 l415 (.split 17 3 l382 (.split 17 4 l383 (.split 17 5 l384 (.split 17 8 l385 (.split 17 9 l429 (.split 17 10 l386 (.split 17 11 l430 (.split 17 12 l387 (.split 17 13 l388 (.split 17 14 l389 (.split 17 15 l390 (.split 17 16 l391 (.split 17 18 l392 (.dead 17)))))))))))))))))
noncomputable def d234 : Cert := (.split 0 2 l411 (.split 0 3 l308 (.split 0 4 l309 (.split 0 5 l310 (.split 0 6 l431 (.split 0 7 l311 (.split 0 8 l432 (.split 0 9 l312 (.split 0 10 l433 (.split 0 12 l313 (.split 0 13 l314 (.split 0 14 l315 (.split 0 15 l316 (.split 0 16 l317 (.split 0 17 l318 (.split 0 18 l434 (.dead 0)))))))))))))))))
noncomputable def d242 : Cert := (.split 7 0 d194 (.split 7 1 l345 (.split 7 2 l413 (.split 7 3 l346 (.split 7 4 l347 (.split 7 5 l348 (.split 7 6 d216 (.split 7 10 l349 (.split 7 11 d234 (.split 7 12 l350 (.split 7 13 l351 (.split 7 14 l352 (.split 7 15 l353 (.split 7 16 l354 (.split 7 17 l355 (.split 7 18 l356 (.dead 7)))))))))))))))))
noncomputable def d245 : Cert := (.split 12 0 (.leaf [11,2,3,4,14,16] [12,0,1,5,6,7,9] 0 1) (.split 12 1 (.leaf [11,2,3,4,14,16] [12,1,5,6,7,9,0] 0 1) (.split 12 2 l56 (.split 12 5 (.leaf [11,1,3,4,14,16] [12,5,6,8,10,18] 0 1) (.split 12 6 (.leaf [11,1,3,4,14,16] [12,6,8,10,18,5] 0 1) (.split 12 7 (.leaf [11,1,3,4,14,16] [12,7,8,10,18,5,6] 0 1) (.split 12 8 (.leaf [11,1,3,4,14,16] [12,8,10,18,5,6] 0 1) (.split 12 9 (.leaf [11,1,3,4,14,16] [12,9,10,18,5,6,7] 0 1) (.split 12 10 (.leaf [11,1,3,4,14,16] [12,10,18,5,6,8] 0 1) (.split 12 11 d174 (.split 12 13 (.leaf [11,1,3,4,14,16] [12,13,5,6,8,10,18] 0 2) (.split 12 14 (.leaf [11,1,3,4,13,15,16] [12,14,5,6,8,10,18] 0 2) (.split 12 15 (.leaf [11,1,3,4,14,16] [12,15,5,6,8,10,18] 0 2) (.split 12 16 d242 (.split 12 17 (.leaf [11,1,3,4,14,16] [12,17,6,8,10,18,5] 0 2) (.split 12 18 (.leaf [11,1,3,4,14,16] [12,18,5,6,8,10] 0 1) (.dead 12)))))))))))))))))
noncomputable def d258 : Cert := (.split 3 0 l212 (.split 3 1 l226 (.split 3 2 l213 (.split 3 6 d245 (.split 3 7 l214 (.split 3 8 (.leaf [11,2,6,7,9,0] [12,3,8,10,18,1] 0 1) (.split 3 9 l215 (.split 3 10 (.leaf [11,2,6,7,9,0] [12,3,10,18,1] 0 1) (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,1,3,13,15,16] [12,4,14,5,6,8,10,18] 0 3) (.split 3 14 (.leaf [11,1,3,14,16] [12,4,13,5,6,8,10,18] 0 3) (.split 3 15 (.leaf [11,1,3,15,16] [12,4,13,5,6,8,10,18] 0 3) (.split 3 16 (.leaf [11,1,3,16] [12,4,13,5,6,8,10,18] 0 3) (.split 3 17 l218 (.split 3 18 (.leaf [11,2,6,7,9,0] [12,3,18,1] 0 1) (.dead 3)))))))))))))))))
noncomputable def d265 : Cert := (.split 16 0 (.leaf [11,2,6,8,10,18,5] [12,3,4,14,16,0,1] 2 1) (.split 16 1 (.leaf [11,2,6,7,9,0] [12,3,4,14,16,1] 0 1) (.split 16 2 l57 (.split 16 3 (.leaf [11,1,5,6,7,9,0] [12,3,4,14,16] 1 1) (.split 16 4 l58 (.split 16 7 (.leaf [11,2,6,8,10,18,5] [12,3,4,14,16,7,9,0,1] 2 1) (.split 16 8 (.leaf [11,2,6,7,9,0] [12,3,4,14,16,8,10,18,1] 0 1) (.split 16 9 (.leaf [11,2,6,8,10,18,5] [12,3,4,14,16,9,0,1] 2 1) (.split 16 10 (.leaf [11,2,6,7,9,0] [12,3,4,14,16,10,18,1] 0 1) (.split 16 11 d258 (.split 16 12 l59 (.split 16 13 l60 (.split 16 14 l61 (.split 16 15 l62 (.split 16 17 (.leaf [11,2,6,8,10,18,5] [12,3,4,14,16,17,7,9,0,1] 2 1) (.split 16 18 (.leaf [11,2,6,7,9,0] [12,3,4,14,16,18,1] 0 1) (.dead 16)))))))))))))))))
noncomputable def d296 : Cert := (.split 0 2 (.leaf [11,1,5,6] [12,3,8,9,0,2] 0 1) (.split 0 3 l445 (.split 0 4 (.leaf [11,1,2,8,10,18] [12,4,13,6,7,9,0] 1 1) (.split 0 5 l447 (.split 0 6 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 3) (.split 0 7 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 4) (.split 0 8 (.leaf [11,1,5,6] [12,3,8,9,0] 0 2) (.split 0 9 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,5,6] [12,3,8,10,0] 0 3) (.split 0 12 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,2,8,10,18] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,2,8,10,18] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0,15] 1 2) (.split 0 16 (.leaf [11,1,2,8,10,18] [12,3,5,6,7,9,0,16] 1 2) (.split 0 17 l456 (.split 0 18 (.leaf [11,1,5,6] [12,3,8,9,0,18] 0 4) (.dead 0)))))))))))))))))
noncomputable def d307 : Cert := (.split 3 0 l212 (.split 3 1 l226 (.split 3 2 l213 (.split 3 6 (.leaf [11,1,3,6] [12,4,13,5,17,7,8,10,18] 0 3) (.split 3 7 l214 (.split 3 8 d296 (.split 3 9 l215 (.split 3 10 l457 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,1,3,13,6] [12,4,14,5,17,7,8,10,18] 0 3) (.split 3 14 (.leaf [11,1,3,14,6] [12,4,13,5,17,7,8,10,18] 0 3) (.split 3 15 (.leaf [11,1,3,15,6] [12,4,13,5,17,7,8,10,18] 0 3) (.split 3 16 (.leaf [11,1,3,16,6] [12,4,13,5,17,7,8,10,18] 0 3) (.split 3 17 l218 (.split 3 18 l458 (.dead 3)))))))))))))))))
noncomputable def d315 : Cert := (.split 6 0 (.leaf [11,2,8,10,18,5,17,7] [12,3,4,13,6,0,1] 2 1) (.split 6 1 l480 (.split 6 2 l22 (.split 6 3 l220 (.split 6 4 l23 (.split 6 5 l481 (.split 6 9 (.leaf [11,2,8,10,18,5,17,7] [12,3,4,13,6,9,0,1] 2 1) (.split 6 10 (.leaf [11,2,8,9,0] [12,3,5,6,10,18] 0 2) (.split 6 11 d307 (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 l484 (.split 6 18 (.leaf [11,2,8,9,0] [12,3,5,6,18] 0 2) (.dead 6)))))))))))))))))
noncomputable def d348 : Cert := (.split 0 2 (.leaf [11,1,3,10,18] [12,4,13,6,7,0,2] 1 0) (.split 0 3 l571 (.split 0 4 (.leaf [11,1,2,10,18] [12,4,13,6,7,9,0] 1 1) (.split 0 5 l573 (.split 0 6 (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 3) (.split 0 7 l575 (.split 0 8 (.leaf [11,1,2,10,18] [12,3,5,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,5,6,8] [12,3,10,0] 0 2) (.split 0 12 (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,2,10,18] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,2,10,18] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0,15] 1 2) (.split 0 16 (.leaf [11,1,2,10,18] [12,3,5,6,7,9,0,16] 1 2) (.split 0 17 l583 (.split 0 18 (.leaf [11,1,5,6,8] [12,3,10,0,18] 0 3) (.dead 0)))))))))))))))))
noncomputable def d357 : Cert := (.split 3 0 l212 (.split 3 1 l226 (.split 3 2 l213 (.split 3 6 (.leaf [11,1,3,6,8] [12,4,13,5,17,7,9,10,18] 0 3) (.split 3 7 l214 (.split 3 8 (.leaf [11,1,3,8] [12,4,13,5,6,7,9,10,18] 0 3) (.split 3 9 l215 (.split 3 10 d348 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,1,3,13,6,8] [12,4,14,5,17,7,9,10,18] 0 3) (.split 3 14 (.leaf [11,1,3,14,6,8] [12,4,13,5,17,7,9,10,18] 0 3) (.split 3 15 (.leaf [11,1,3,15,6,8] [12,4,13,5,17,7,9,10,18] 0 3) (.split 3 16 (.leaf [11,1,3,16,6,8] [12,4,13,5,17,7,9,10,18] 0 3) (.split 3 17 l218 (.split 3 18 l584 (.dead 3)))))))))))))))))
noncomputable def d365 : Cert := (.split 8 0 (.leaf [11,2,10,18,5,17,7,9] [12,3,4,13,6,8,0,1] 2 1) (.split 8 1 l626 (.split 8 2 l29 (.split 8 3 l221 (.split 8 4 l30 (.split 8 5 l627 (.split 8 6 l31 (.split 8 7 l628 (.split 8 11 d357 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l629 (.split 8 18 (.leaf [11,2,10,0] [12,3,5,6,8,18] 0 2) (.dead 8)))))))))))))))))
noncomputable def d381 : Cert := (.split 7 0 d365 (.split 7 1 l610 (.split 7 2 (.leaf [11,2,10,18,5,17,7] [12,3,4,13,6,8,9,0,1] 1 1) (.split 7 3 l612 (.split 7 4 l613 (.split 7 5 l614 (.split 7 6 l615 (.split 7 10 (.leaf [11,2,10,18,5,17,7] [12,3,4,13,6,8,9,0,1] 2 1) (.split 7 11 (.leaf [11,2,10,18,5,17,7] [12,3,4,13,6,8,9,0,1] 0 1) (.split 7 12 l618 (.split 7 13 l619 (.split 7 14 l620 (.split 7 15 l621 (.split 7 16 l622 (.split 7 17 l623 (.split 7 18 (.leaf [11,2,10,0] [12,3,5,6,7,18] 0 2) (.dead 7)))))))))))))))))
noncomputable def d404 : Cert := (.split 9 1 l754 (.split 9 2 (.leaf [11,2,18,5,17,7,9] [12,3,4,13,6,8,10,0,1] 1 1) (.split 9 3 l756 (.split 9 4 l757 (.split 9 5 l758 (.split 9 6 l759 (.split 9 7 l760 (.split 9 8 l761 (.split 9 11 (.leaf [11,2,18,5,17,7,9] [12,3,4,13,6,8,10,0,1] 0 1) (.split 9 12 l763 (.split 9 13 l764 (.split 9 14 l765 (.split 9 15 l766 (.split 9 16 l767 (.split 9 17 l768 (.split 9 18 (.leaf [11,2,18,5,17,7,9] [12,3,4,13,6,8,10,0,1] 2 1) (.dead 9)))))))))))))))))
noncomputable def d405 : Cert := (.split 2 0 l10 (.split 2 1 (.leaf [11,1,2] [12,3,5,6,8,10,18] 1 2) (.split 2 4 d87 (.split 2 5 l11 (.split 2 6 d265 (.split 2 7 l12 (.split 2 8 d315 (.split 2 9 l13 (.split 2 10 d381 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d404 (.dead 2)))))))))))))))))
noncomputable def d425 : Cert := (.split 3 0 l212 (.split 3 1 l795 (.split 3 2 l213 (.split 3 6 l237 (.split 3 7 l214 (.split 3 8 l238 (.split 3 9 l215 (.split 3 10 l239 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 l240 (.split 3 14 l241 (.split 3 15 l242 (.split 3 16 l243 (.split 3 17 l218 (.split 3 18 l244 (.dead 3)))))))))))))))))
noncomputable def d443 : Cert := (.split 17 0 (.leaf [11,1,5,17,0] [12,4,13,6,7,8,10,18] 1 4) (.split 17 1 (.leaf [11,1,5,17] [12,4,13,6,7,8,10,18] 1 4) (.split 17 2 (.leaf [11,2,3,5,17] [12,4,13,6,7,8,10,18] 1 4) (.split 17 3 (.leaf [11,1,3,5,17] [12,4,13,6,7,8,10,18] 2 4) (.split 17 4 l383 (.split 17 5 (.leaf [11,1,5,17] [12,4,13,6,7,8,10,18] 2 4) (.split 17 8 l860 (.split 17 9 (.leaf [11,1,5,17,9,0] [12,4,13,6,7,8,10,18] 1 4) (.split 17 10 l861 (.split 17 11 (.leaf [11,1,5,17] [12,4,13,6,7,8,10,18] 0 4) (.split 17 12 l387 (.split 17 13 (.leaf [11,1,5,17,13] [12,4,14,6,7,8,10,18] 2 4) (.split 17 14 (.leaf [11,1,5,17,14] [12,4,13,6,7,8,10,18] 2 4) (.split 17 15 (.leaf [11,1,5,17,15] [12,4,13,6,7,8,10,18] 2 4) (.split 17 16 (.leaf [11,1,5,17,16] [12,4,13,6,7,8,10,18] 2 4) (.split 17 18 l862 (.dead 17)))))))))))))))))
noncomputable def d469 : Cert := (.split 3 0 l212 (.split 3 1 l795 (.split 3 2 l213 (.split 3 6 l880 (.split 3 7 l214 (.split 3 8 (.leaf [11,1,5,6] [12,3,8,10,18,7] 0 2) (.split 3 9 l215 (.split 3 10 l457 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 l882 (.split 3 14 l883 (.split 3 15 l884 (.split 3 16 l885 (.split 3 17 l218 (.split 3 18 l458 (.dead 3)))))))))))))))))
noncomputable def d477 : Cert := (.split 6 0 l867 (.split 6 1 l480 (.split 6 2 l22 (.split 6 3 l220 (.split 6 4 l23 (.split 6 5 l481 (.split 6 9 l868 (.split 6 10 l869 (.split 6 11 d469 (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 l484 (.split 6 18 l870 (.dead 6)))))))))))))))))
noncomputable def d503 : Cert := (.split 3 0 l212 (.split 3 1 l795 (.split 3 2 l213 (.split 3 6 (.leaf [11,1,3,6,8] [12,4,13,5,17,7,9,10,18] 0 5) (.split 3 7 l214 (.split 3 8 (.leaf [11,1,3,8] [12,4,13,6,7,9,10,18] 0 4) (.split 3 9 l215 (.split 3 10 (.leaf [11,1,5,6,8] [12,3,10,18,7,9] 0 2) (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,1,3,13,6,8] [12,4,14,5,17,7,9,10,18] 0 5) (.split 3 14 (.leaf [11,1,3,14,6,8] [12,4,13,5,17,7,9,10,18] 0 5) (.split 3 15 (.leaf [11,1,3,15,6,8] [12,4,13,5,17,7,9,10,18] 0 5) (.split 3 16 (.leaf [11,1,3,16,6,8] [12,4,13,5,17,7,9,10,18] 0 5) (.split 3 17 l218 (.split 3 18 l584 (.dead 3)))))))))))))))))
noncomputable def d511 : Cert := (.split 8 0 l915 (.split 8 1 l626 (.split 8 2 l29 (.split 8 3 l221 (.split 8 4 l30 (.split 8 5 l627 (.split 8 6 l31 (.split 8 7 l628 (.split 8 11 d503 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l629 (.split 8 18 (.leaf [11,2,10,0] [12,3,5,6,7,8,18] 0 4) (.dead 8)))))))))))))))))
noncomputable def d527 : Cert := (.split 7 0 d511 (.split 7 1 l610 (.split 7 2 (.leaf [11,2,10,18,7] [12,3,5,6,8,9,0,1] 1 1) (.split 7 3 l612 (.split 7 4 l613 (.split 7 5 l614 (.split 7 6 l615 (.split 7 10 l912 (.split 7 11 l913 (.split 7 12 l618 (.split 7 13 l619 (.split 7 14 l620 (.split 7 15 l621 (.split 7 16 l622 (.split 7 17 l623 (.split 7 18 (.leaf [11,2,10,0] [12,3,5,6,7,18] 0 4) (.dead 7)))))))))))))))))
noncomputable def d550 : Cert := (.split 9 1 l754 (.split 9 2 (.leaf [11,2,18,7,9] [12,3,5,6,8,10,0,1] 1 1) (.split 9 3 l756 (.split 9 4 l757 (.split 9 5 l758 (.split 9 6 l759 (.split 9 7 l760 (.split 9 8 l761 (.split 9 11 l956 (.split 9 12 l763 (.split 9 13 l764 (.split 9 14 l765 (.split 9 15 l766 (.split 9 16 l767 (.split 9 17 l768 (.split 9 18 l957 (.dead 9)))))))))))))))))
noncomputable def d551 : Cert := (.split 2 0 l10 (.split 2 1 l794 (.split 2 4 d425 (.split 2 5 l11 (.split 2 6 d443 (.split 2 7 l12 (.split 2 8 d477 (.split 2 9 l13 (.split 2 10 d527 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d550 (.dead 2)))))))))))))))))
noncomputable def d571 : Cert := (.split 3 0 l212 (.split 3 1 l961 (.split 3 2 l213 (.split 3 6 l237 (.split 3 7 l214 (.split 3 8 l238 (.split 3 9 l215 (.split 3 10 l239 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 l240 (.split 3 14 l241 (.split 3 15 l242 (.split 3 16 l243 (.split 3 17 l218 (.split 3 18 l244 (.dead 3)))))))))))))))))
noncomputable def d595 : Cert := (.split 17 0 (.leaf [11,1,5,17,0] [12,4,13,6,7,9,10,18] 1 5) (.split 17 1 (.leaf [11,1,5,17] [12,4,13,6,7,9,10,18] 1 5) (.split 17 2 (.leaf [11,2,3,5,17] [12,4,13,6,7,9,10,18] 1 5) (.split 17 3 (.leaf [11,1,3,5,17] [12,4,13,6,7,9,10,18] 2 5) (.split 17 4 l383 (.split 17 5 (.leaf [11,1,5,17] [12,4,13,6,7,9,10,18] 2 5) (.split 17 8 l860 (.split 17 9 l429 (.split 17 10 l861 (.split 17 11 (.leaf [11,1,5,17] [12,4,13,6,7,9,10,18] 0 5) (.split 17 12 l387 (.split 17 13 (.leaf [11,1,5,17,13] [12,4,14,6,7,9,10,18] 2 5) (.split 17 14 (.leaf [11,1,5,17,14] [12,4,13,6,7,9,10,18] 2 5) (.split 17 15 (.leaf [11,1,5,17,15] [12,4,13,6,7,9,10,18] 2 5) (.split 17 16 (.leaf [11,1,5,17,16] [12,4,13,6,7,9,10,18] 2 5) (.split 17 18 l862 (.dead 17)))))))))))))))))
noncomputable def d605 : Cert := (.split 7 0 l971 (.split 7 1 l972 (.split 7 2 l973 (.split 7 3 l974 (.split 7 4 l347 (.split 7 5 l975 (.split 7 6 d595 (.split 7 10 l1014 (.split 7 11 l976 (.split 7 12 l350 (.split 7 13 l977 (.split 7 14 l978 (.split 7 15 l979 (.split 7 16 l980 (.split 7 17 l981 (.split 7 18 l1015 (.dead 7)))))))))))))))))
noncomputable def d623 : Cert := (.split 7 0 l971 (.split 7 1 l972 (.split 7 2 l973 (.split 7 3 l974 (.split 7 4 (.leaf [11,2,8,9,0] [12,4,13,6,7] 0 1) (.split 7 5 l975 (.split 7 6 (.leaf [11,2,8,9,0] [12,3,5,6,7] 0 3) (.split 7 10 l1031 (.split 7 11 l976 (.split 7 12 (.leaf [11,2,8,9,0] [12,3,5,6,7] 0 0) (.split 7 13 l977 (.split 7 14 l978 (.split 7 15 l979 (.split 7 16 l980 (.split 7 17 l981 (.split 7 18 l1032 (.dead 7)))))))))))))))))
noncomputable def d655 : Cert := (.split 8 0 l1040 (.split 8 1 l626 (.split 8 2 l29 (.split 8 3 l221 (.split 8 4 l30 (.split 8 5 l627 (.split 8 6 l31 (.split 8 7 l628 (.split 8 11 (.leaf [11,1,5,6,8] [12,3,10,18,9] 0 2) (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l629 (.split 8 18 l1041 (.dead 8)))))))))))))))))
noncomputable def d664 : Cert := (.split 3 0 l212 (.split 3 1 l961 (.split 3 2 l213 (.split 3 6 (.leaf [11,2,3,6,8,9,0] [12,4,13,5,17,7,10,18,1] 0 3) (.split 3 7 l214 (.split 3 8 (.leaf [11,2,3,8,9,0] [12,4,13,5,6,7,10,18,1] 0 3) (.split 3 9 l215 (.split 3 10 d655 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,2,3,13,6,8,9,0] [12,4,14,5,17,7,10,18,1] 0 3) (.split 3 14 (.leaf [11,2,3,14,6,8,9,0] [12,4,13,5,17,7,10,18,1] 0 3) (.split 3 15 (.leaf [11,2,3,15,6,8,9,0] [12,4,13,5,17,7,10,18,1] 0 3) (.split 3 16 (.leaf [11,2,3,16,6,8,9,0] [12,4,13,5,17,7,10,18,1] 0 3) (.split 3 17 l218 (.split 3 18 l584 (.dead 3)))))))))))))))))
noncomputable def d673 : Cert := (.split 7 0 l971 (.split 7 1 l972 (.split 7 2 l973 (.split 7 3 l974 (.split 7 4 l613 (.split 7 5 l975 (.split 7 6 l615 (.split 7 10 d664 (.split 7 11 l976 (.split 7 12 l618 (.split 7 13 l977 (.split 7 14 l978 (.split 7 15 l979 (.split 7 16 l980 (.split 7 17 l981 (.split 7 18 l1039 (.dead 7)))))))))))))))))
noncomputable def d696 : Cert := (.split 9 1 l754 (.split 9 2 (.leaf [11,2,18,9] [12,3,5,6,8,10,0,1] 1 1) (.split 9 3 l756 (.split 9 4 l757 (.split 9 5 l758 (.split 9 6 l759 (.split 9 7 l760 (.split 9 8 l761 (.split 9 11 l1074 (.split 9 12 l763 (.split 9 13 l764 (.split 9 14 l765 (.split 9 15 l766 (.split 9 16 l767 (.split 9 17 l768 (.split 9 18 l1075 (.dead 9)))))))))))))))))
noncomputable def d697 : Cert := (.split 2 0 l10 (.split 2 1 l960 (.split 2 4 d571 (.split 2 5 l11 (.split 2 6 d605 (.split 2 7 l12 (.split 2 8 d623 (.split 2 9 l13 (.split 2 10 d673 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d696 (.dead 2)))))))))))))))))
noncomputable def d716 : Cert := (.split 3 0 l212 (.split 3 1 (.leaf [11,1,3] [12,4,13,6,7,9,0,2] 1 0) (.split 3 2 l213 (.split 3 6 (.leaf [11,2,3,6,8,10,18] [12,4,13,5,17,7,9,0,1] 0 3) (.split 3 7 l214 (.split 3 8 (.leaf [11,2,3,8,10,18] [12,4,13,5,6,7,9,0,1] 0 3) (.split 3 9 l215 (.split 3 10 (.leaf [11,2,3,10,18] [12,4,13,5,6,7,9,0,1] 0 3) (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,2,3,13,6,8,10,18] [12,4,14,5,17,7,9,0,1] 0 3) (.split 3 14 (.leaf [11,2,3,14,6,8,10,18] [12,4,13,5,17,7,9,0,1] 0 3) (.split 3 15 (.leaf [11,2,3,15,6,8,10,18] [12,4,13,5,17,7,9,0,1] 0 3) (.split 3 16 (.leaf [11,2,3,16,6,8,10,18] [12,4,13,5,17,7,9,0,1] 0 3) (.split 3 17 l218 (.split 3 18 (.leaf [11,2,3,18] [12,4,13,5,6,7,9,0,1] 0 3) (.dead 3)))))))))))))))))
noncomputable def d732 : Cert := (.split 0 2 d716 (.split 0 3 l192 (.split 0 4 l193 (.split 0 5 l194 (.split 0 6 l195 (.split 0 7 l196 (.split 0 8 l197 (.split 0 9 l198 (.split 0 10 l199 (.split 0 12 l200 (.split 0 13 l201 (.split 0 14 l202 (.split 0 15 l203 (.split 0 16 l204 (.split 0 17 l205 (.split 0 18 l206 (.dead 0)))))))))))))))))
noncomputable def d747 : Cert := (.split 2 0 l10 (.split 2 1 d732 (.split 2 4 l1077 (.split 2 5 l11 (.split 2 6 l1078 (.split 2 7 l12 (.split 2 8 l1079 (.split 2 9 l13 (.split 2 10 l1080 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 l1081 (.dead 2)))))))))))))))))
noncomputable def d771 : Cert := (.split 3 0 l212 (.split 3 1 l1175 (.split 3 2 l213 (.split 3 6 l237 (.split 3 7 l214 (.split 3 8 l238 (.split 3 9 l215 (.split 3 10 l239 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 l240 (.split 3 14 l241 (.split 3 15 l242 (.split 3 16 l243 (.split 3 17 l218 (.split 3 18 l244 (.dead 3)))))))))))))))))
noncomputable def d789 : Cert := (.split 5 0 l1176 (.split 5 1 l1177 (.split 5 2 l1178 (.split 5 3 l1179 (.split 5 4 (.leaf [11,2,6,7,9,0] [12,4,13,5] 0 1) (.split 5 7 l1180 (.split 5 8 (.leaf [11,2,6,7,9,0] [12,3,5,8,10,18,1] 0 1) (.split 5 9 l1181 (.split 5 10 (.leaf [11,2,6,7,9,0] [12,3,5,10,18,1] 0 1) (.split 5 11 l1182 (.split 5 12 (.leaf [11,2,6,7,9,0] [12,3,5] 0 0) (.split 5 13 l1183 (.split 5 14 l1184 (.split 5 15 l1185 (.split 5 16 l1186 (.split 5 18 (.leaf [11,2,6,7,9,0] [12,3,5,18,1] 0 1) (.dead 5)))))))))))))))))
noncomputable def d818 : Cert := (.split 6 0 (.leaf [11,2,8,10,18,17,7] [12,3,5,6,0,1] 2 1) (.split 6 1 l480 (.split 6 2 l22 (.split 6 3 l220 (.split 6 4 l23 (.split 6 5 l481 (.split 6 9 (.leaf [11,2,8,10,18,17,7] [12,3,5,6,9,0,1] 2 1) (.split 6 10 l869 (.split 6 11 (.leaf [11,1,5,6] [12,3,8,10,18,17,7] 0 2) (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 l484 (.split 6 18 l870 (.dead 6)))))))))))))))))
noncomputable def d829 : Cert := (.split 3 0 l212 (.split 3 1 l1175 (.split 3 2 l213 (.split 3 6 (.leaf [11,2,3,6,7,9,0] [12,4,13,5,8,10,18,1] 0 3) (.split 3 7 l214 (.split 3 8 d818 (.split 3 9 l215 (.split 3 10 l457 (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,2,3,13,6,7,9,0] [12,4,14,5,8,10,18,1] 0 3) (.split 3 14 (.leaf [11,2,3,14,6,7,9,0] [12,4,13,5,8,10,18,1] 0 3) (.split 3 15 (.leaf [11,2,3,15,6,7,9,0] [12,4,13,5,8,10,18,1] 0 3) (.split 3 16 (.leaf [11,2,3,16,6,7,9,0] [12,4,13,5,8,10,18,1] 0 3) (.split 3 17 l218 (.split 3 18 l458 (.dead 3)))))))))))))))))
noncomputable def d839 : Cert := (.split 5 0 l1176 (.split 5 1 l1177 (.split 5 2 l1178 (.split 5 3 l1179 (.split 5 4 (.leaf [11,2,8,9,0] [12,4,13,5] 0 1) (.split 5 7 l1180 (.split 5 8 d829 (.split 5 9 l1181 (.split 5 10 (.leaf [11,2,8,9,0] [12,3,5,10,18,1] 0 1) (.split 5 11 l1182 (.split 5 12 (.leaf [11,2,8,9,0] [12,3,5] 0 0) (.split 5 13 l1183 (.split 5 14 l1184 (.split 5 15 l1185 (.split 5 16 l1186 (.split 5 18 (.leaf [11,2,8,9,0] [12,3,5,18,1] 0 1) (.dead 5)))))))))))))))))
noncomputable def d865 : Cert := (.split 3 0 l212 (.split 3 1 l1175 (.split 3 2 l213 (.split 3 6 (.leaf [11,1,3,6,8] [12,4,13,5,17,7,9,10,18] 0 4) (.split 3 7 l214 (.split 3 8 (.leaf [11,1,3,8] [12,4,13,5,17,7,9,10,18] 0 4) (.split 3 9 l215 (.split 3 10 (.leaf [11,1,5,6,8] [12,3,10,18,17,7,9] 0 2) (.split 3 11 l216 (.split 3 12 l217 (.split 3 13 (.leaf [11,1,3,13,6,8] [12,4,14,5,17,7,9,10,18] 0 4) (.split 3 14 (.leaf [11,1,3,14,6,8] [12,4,13,5,17,7,9,10,18] 0 4) (.split 3 15 (.leaf [11,1,3,15,6,8] [12,4,13,5,17,7,9,10,18] 0 4) (.split 3 16 (.leaf [11,1,3,16,6,8] [12,4,13,5,17,7,9,10,18] 0 4) (.split 3 17 l218 (.split 3 18 l584 (.dead 3)))))))))))))))))
noncomputable def d873 : Cert := (.split 8 0 l1250 (.split 8 1 l626 (.split 8 2 l29 (.split 8 3 l221 (.split 8 4 l30 (.split 8 5 l627 (.split 8 6 l31 (.split 8 7 l628 (.split 8 11 d865 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l629 (.split 8 18 l1041 (.dead 8)))))))))))))))))
noncomputable def d889 : Cert := (.split 7 0 d873 (.split 7 1 l610 (.split 7 2 (.leaf [11,2,10,18,17,7] [12,3,5,6,8,9,0,1] 1 1) (.split 7 3 l612 (.split 7 4 l613 (.split 7 5 l614 (.split 7 6 l615 (.split 7 10 (.leaf [11,2,10,18,17,7] [12,3,5,6,8,9,0,1] 2 1) (.split 7 11 (.leaf [11,2,10,18,17,7] [12,3,5,6,8,9,0,1] 0 1) (.split 7 12 l618 (.split 7 13 l619 (.split 7 14 l620 (.split 7 15 l621 (.split 7 16 l622 (.split 7 17 l623 (.split 7 18 l1039 (.dead 7)))))))))))))))))
noncomputable def d912 : Cert := (.split 9 1 l754 (.split 9 2 (.leaf [11,2,18,17,7,9] [12,3,5,6,8,10,0,1] 1 1) (.split 9 3 l756 (.split 9 4 l757 (.split 9 5 l758 (.split 9 6 l759 (.split 9 7 l760 (.split 9 8 l761 (.split 9 11 (.leaf [11,2,18,17,7,9] [12,3,5,6,8,10,0,1] 0 1) (.split 9 12 l763 (.split 9 13 l764 (.split 9 14 l765 (.split 9 15 l766 (.split 9 16 l767 (.split 9 17 l768 (.split 9 18 (.leaf [11,2,18,17,7,9] [12,3,5,6,8,10,0,1] 2 1) (.dead 9)))))))))))))))))
noncomputable def d913 : Cert := (.split 2 0 l10 (.split 2 1 l1174 (.split 2 4 d771 (.split 2 5 l11 (.split 2 6 d789 (.split 2 7 l12 (.split 2 8 d839 (.split 2 9 l13 (.split 2 10 d889 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d912 (.dead 2)))))))))))))))))
noncomputable def d914 : Cert := (.split 18 2 l63 (.split 18 3 (.leaf [11,1,5,17,7,9,0] [12,3,4,13,6,8,10,18] 1 1) (.split 18 4 l64 (.split 18 5 d405 (.split 18 6 l65 (.split 18 7 d551 (.split 18 8 l66 (.split 18 9 d697 (.split 18 10 l67 (.split 18 11 d747 (.split 18 12 l68 (.split 18 13 l69 (.split 18 14 l70 (.split 18 15 l71 (.split 18 16 l72 (.split 18 17 d913 (.dead 18)))))))))))))))))
noncomputable def d991 : Cert := (.split 9 1 l1371 (.split 9 2 l1372 (.split 9 3 l503 (.split 9 4 l1373 (.split 9 5 l505 (.split 9 6 l1374 (.split 9 7 l1375 (.split 9 8 l1407 (.split 9 11 l1408 (.split 9 12 l1376 (.split 9 13 l1377 (.split 9 14 l1378 (.split 9 15 l1379 (.split 9 16 l1380 (.split 9 17 l513 (.split 9 18 l1381 (.dead 9)))))))))))))))))
noncomputable def d1015 : Cert := (.split 0 2 l1347 (.split 0 3 l445 (.split 0 4 l1348 (.split 0 5 l447 (.split 0 6 l1349 (.split 0 7 l1350 (.split 0 8 l1410 (.split 0 9 l1351 (.split 0 10 l1411 (.split 0 12 l1352 (.split 0 13 l1353 (.split 0 14 l1354 (.split 0 15 l1355 (.split 0 16 l1356 (.split 0 17 l456 (.split 0 18 l1412 (.dead 0)))))))))))))))))
noncomputable def d1023 : Cert := (.split 7 0 d991 (.split 7 1 l1357 (.split 7 2 l1358 (.split 7 3 l487 (.split 7 4 l1359 (.split 7 5 l489 (.split 7 6 l1360 (.split 7 10 l1361 (.split 7 11 d1015 (.split 7 12 l1362 (.split 7 13 l1363 (.split 7 14 l1364 (.split 7 15 l1365 (.split 7 16 l1366 (.split 7 17 l497 (.split 7 18 l1367 (.dead 7)))))))))))))))))
noncomputable def d1040 : Cert := (.split 9 1 l1371 (.split 9 2 l1372 (.split 9 3 l503 (.split 9 4 l1373 (.split 9 5 l505 (.split 9 6 l1374 (.split 9 7 l1375 (.split 9 8 l1407 (.split 9 11 (.leaf [11,2,8,9] [12,3,5,7,0,1] 0 1) (.split 9 12 l1376 (.split 9 13 l1377 (.split 9 14 l1378 (.split 9 15 l1379 (.split 9 16 l1380 (.split 9 17 l513 (.split 9 18 l1381 (.dead 9)))))))))))))))))
noncomputable def d1064 : Cert := (.split 0 2 l1347 (.split 0 3 l445 (.split 0 4 l1348 (.split 0 5 l447 (.split 0 6 l1349 (.split 0 7 l1350 (.split 0 8 l1410 (.split 0 9 l1351 (.split 0 10 l1411 (.split 0 12 l1352 (.split 0 13 l1353 (.split 0 14 l1354 (.split 0 15 l1355 (.split 0 16 l1356 (.split 0 17 l456 (.split 0 18 l1412 (.dead 0)))))))))))))))))
noncomputable def d1072 : Cert := (.split 7 0 d1040 (.split 7 1 l1357 (.split 7 2 l1358 (.split 7 3 l487 (.split 7 4 l1359 (.split 7 5 l489 (.split 7 6 l1360 (.split 7 10 l1361 (.split 7 11 d1064 (.split 7 12 l1362 (.split 7 13 l1363 (.split 7 14 l1364 (.split 7 15 l1365 (.split 7 16 l1366 (.split 7 17 l497 (.split 7 18 l1367 (.dead 7)))))))))))))))))
noncomputable def d1083 : Cert := (.split 3 0 l1303 (.split 3 1 l795 (.split 3 2 l1304 (.split 3 6 l880 (.split 3 7 d1023 (.split 3 8 d1072 (.split 3 9 l1305 (.split 3 10 l1385 (.split 3 11 l1306 (.split 3 12 l1307 (.split 3 13 l882 (.split 3 14 l883 (.split 3 15 l884 (.split 3 16 l885 (.split 3 17 (.leaf [11,1,3,17,6] [12,4,13,5,7,8] 0 4) (.split 3 18 l1386 (.dead 3)))))))))))))))))
noncomputable def d1104 : Cert := (.split 9 1 l1371 (.split 9 2 l1372 (.split 9 3 l503 (.split 9 4 l1373 (.split 9 5 l505 (.split 9 6 l1374 (.split 9 7 l1375 (.split 9 8 l1407 (.split 9 11 l1408 (.split 9 12 l1376 (.split 9 13 l1377 (.split 9 14 l1378 (.split 9 15 l1379 (.split 9 16 l1380 (.split 9 17 l513 (.split 9 18 l1381 (.dead 9)))))))))))))))))
noncomputable def d1128 : Cert := (.split 0 2 l1347 (.split 0 3 l445 (.split 0 4 l1348 (.split 0 5 l447 (.split 0 6 l1349 (.split 0 7 l1350 (.split 0 8 l1410 (.split 0 9 l1351 (.split 0 10 l1411 (.split 0 12 l1352 (.split 0 13 l1353 (.split 0 14 l1354 (.split 0 15 l1355 (.split 0 16 l1356 (.split 0 17 l456 (.split 0 18 l1412 (.dead 0)))))))))))))))))
noncomputable def d1136 : Cert := (.split 7 0 d1104 (.split 7 1 l1357 (.split 7 2 l1358 (.split 7 3 l487 (.split 7 4 l1359 (.split 7 5 l489 (.split 7 6 l1360 (.split 7 10 l1361 (.split 7 11 d1128 (.split 7 12 l1362 (.split 7 13 l1363 (.split 7 14 l1364 (.split 7 15 l1365 (.split 7 16 l1366 (.split 7 17 l497 (.split 7 18 l1367 (.dead 7)))))))))))))))))
noncomputable def d1153 : Cert := (.split 9 1 l1371 (.split 9 2 l1372 (.split 9 3 l503 (.split 9 4 l1373 (.split 9 5 l505 (.split 9 6 l1374 (.split 9 7 l1375 (.split 9 8 l1407 (.split 9 11 (.leaf [11,2,8,9] [12,3,5,6,7,0,1] 0 1) (.split 9 12 l1376 (.split 9 13 l1377 (.split 9 14 l1378 (.split 9 15 l1379 (.split 9 16 l1380 (.split 9 17 l513 (.split 9 18 l1381 (.dead 9)))))))))))))))))
noncomputable def d1177 : Cert := (.split 0 2 l1347 (.split 0 3 l445 (.split 0 4 l1348 (.split 0 5 l447 (.split 0 6 l1349 (.split 0 7 l1350 (.split 0 8 l1410 (.split 0 9 l1351 (.split 0 10 l1411 (.split 0 12 l1352 (.split 0 13 l1353 (.split 0 14 l1354 (.split 0 15 l1355 (.split 0 16 l1356 (.split 0 17 l456 (.split 0 18 l1412 (.dead 0)))))))))))))))))
noncomputable def d1185 : Cert := (.split 7 0 d1153 (.split 7 1 l1357 (.split 7 2 l1358 (.split 7 3 l487 (.split 7 4 l1359 (.split 7 5 l489 (.split 7 6 l1360 (.split 7 10 l1361 (.split 7 11 d1177 (.split 7 12 l1362 (.split 7 13 l1363 (.split 7 14 l1364 (.split 7 15 l1365 (.split 7 16 l1366 (.split 7 17 l497 (.split 7 18 l1367 (.dead 7)))))))))))))))))
noncomputable def d1196 : Cert := (.split 3 0 l1303 (.split 3 1 l795 (.split 3 2 l1304 (.split 3 6 l880 (.split 3 7 d1136 (.split 3 8 d1185 (.split 3 9 l1305 (.split 3 10 l1385 (.split 3 11 l1306 (.split 3 12 l1307 (.split 3 13 l882 (.split 3 14 l883 (.split 3 15 l884 (.split 3 16 l885 (.split 3 17 (.leaf [11,1,3,17,6] [12,4,13,5,8,7] 0 4) (.split 3 18 l1386 (.dead 3)))))))))))))))))
noncomputable def d1206 : Cert := (.split 5 0 (.leaf [11,2,3,5,0] [12,4,13,6,7,8,10,18,1] 0 4) (.split 5 1 (.leaf [11,1,3,5] [12,4,13,6,7,8,10,18] 1 4) (.split 5 2 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1] 1 4) (.split 5 3 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1] 2 4) (.split 5 4 (.leaf [11,1,7,9,0] [12,4,13,5] 1 1) (.split 5 7 d1083 (.split 5 8 d1196 (.split 5 9 (.leaf [11,2,3,5,9,0] [12,4,13,6,7,8,10,18,1] 0 4) (.split 5 10 l1387 (.split 5 11 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1] 0 4) (.split 5 12 (.leaf [11,1,7,9,0] [12,3,5] 1 0) (.split 5 13 (.leaf [11,1,7,9,0] [12,3,5,13] 1 2) (.split 5 14 (.leaf [11,1,7,9,0] [12,3,5,14] 1 2) (.split 5 15 (.leaf [11,1,7,9,0] [12,3,5,15] 1 2) (.split 5 16 (.leaf [11,1,7,9,0] [12,3,5,16] 1 2) (.split 5 18 (.leaf [11,1,3,5,18] [12,4,13,6,7,8] 1 4) (.dead 5)))))))))))))))))
noncomputable def d1213 : Cert := (.split 12 0 (.leaf [11,2,3,5,6] [12,0,1,7,8] 0 3) (.split 12 1 (.leaf [11,2,3,5,6] [12,1,7,8] 0 2) (.split 12 2 l56 (.split 12 5 (.leaf [11,1,3,4,13,6] [12,5,17,7,8,10,18] 0 3) (.split 12 6 (.leaf [11,1,3,4,14,16] [12,6,7,8] 0 2) (.split 12 7 (.leaf [11,1,3,5,6] [12,7,8] 0 1) (.split 12 8 (.leaf [11,1,3,5,6] [12,8,7] 0 1) (.split 12 9 (.leaf [11,1,3,5,6] [12,9,10,18,7] 0 1) (.split 12 10 (.leaf [11,1,3,5,6] [12,10,18,7,8] 0 3) (.split 12 11 d1206 (.split 12 13 (.leaf [11,1,3,4,14,6] [12,13,5,17,7,8,10,18] 0 4) (.split 12 14 (.leaf [11,1,3,4,13,6] [12,14,5,17,7,8,10,18] 0 4) (.split 12 15 (.leaf [11,1,3,4,13,6] [12,15,5,17,7,8,10,18] 0 4) (.split 12 16 (.leaf [11,1,3,4,13,6] [12,16,5,17,7,8,10,18] 0 4) (.split 12 17 (.leaf [11,1,3,5,6] [12,17,7,8] 0 2) (.split 12 18 (.leaf [11,1,3,5,6] [12,18,7,8] 0 2) (.dead 12)))))))))))))))))
noncomputable def d1220 : Cert := (.split 16 0 (.leaf [11,2,8,10,18,7] [12,3,4,14,16,0,1] 2 1) (.split 16 1 (.leaf [11,2,8,9,0] [12,3,4,14,16,1] 0 1) (.split 16 2 l57 (.split 16 3 (.leaf [11,1,7,9,0] [12,3,4,14,16] 1 1) (.split 16 4 l58 (.split 16 7 (.leaf [11,1,3,5,6] [12,4,14,16,7,8] 0 4) (.split 16 8 (.leaf [11,1,3,5,6] [12,4,14,16,8,7] 0 4) (.split 16 9 (.leaf [11,2,8,10,18,7] [12,3,4,14,16,9,0,1] 2 1) (.split 16 10 (.leaf [11,2,8,9,0] [12,3,4,14,16,10,18,1] 0 1) (.split 16 11 d1213 (.split 16 12 l59 (.split 16 13 l60 (.split 16 14 l61 (.split 16 15 l62 (.split 16 17 (.leaf [11,1,3,5,6] [12,4,14,16,17,7,8] 0 5) (.split 16 18 (.leaf [11,2,8,9,0] [12,3,4,14,16,18,1] 0 1) (.dead 16)))))))))))))))))
noncomputable def d1228 : Cert := (.split 6 0 l867 (.split 6 1 l480 (.split 6 2 l22 (.split 6 3 (.leaf [11,1,7,9,0] [12,3,5,6] 1 1) (.split 6 4 l23 (.split 6 5 (.leaf [11,1,7,9,0] [12,3,5,6] 1 2) (.split 6 9 l868 (.split 6 10 l869 (.split 6 11 d1220 (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 (.leaf [11,1,7,9,0] [12,3,5,6,17] 1 3) (.split 6 18 l870 (.dead 6)))))))))))))))))
noncomputable def d1238 : Cert := (.split 2 0 l10 (.split 2 1 (.leaf [11,1,2] [12,3,5,6,7,8] 1 4) (.split 2 4 (.leaf [11,2,4,13,6,7,9,0] [12,3,5,17,8,10,18,1] 0 1) (.split 2 5 l11 (.split 2 6 l860 (.split 2 7 l12 (.split 2 8 d1228 (.split 2 9 l13 (.split 2 10 l628 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 (.leaf [11,1,2,18] [12,3,5,6,7,8] 1 4) (.dead 2)))))))))))))))))
noncomputable def d1262 : Cert := (.split 10 1 (.leaf [11,2,3,5,17,8,18,0] [12,4,13,6,7,9,10,1] 0 4) (.split 10 2 l37 (.split 10 3 (.leaf [11,1,7,9,0] [12,3,5,6,8,10] 1 1) (.split 10 4 l38 (.split 10 5 (.leaf [11,1,7,9,0] [12,3,5,6,8,10] 1 2) (.split 10 6 l39 (.split 10 7 (.leaf [11,1,3,5,17,8,18] [12,4,13,6,7,9,10] 1 4) (.split 10 8 l40 (.split 10 9 (.leaf [11,1,3,5,17,8,18] [12,4,13,6,7,9,10] 1 5) (.split 10 11 (.leaf [11,2,3,5,17,8,10] [12,4,13,6,7,9,0,1] 0 4) (.split 10 12 l41 (.split 10 13 l42 (.split 10 14 l43 (.split 10 15 l44 (.split 10 16 l45 (.split 10 17 (.leaf [11,1,7,9,0] [12,3,5,6,8,10,17] 1 3) (.dead 10)))))))))))))))))
noncomputable def d1263 : Cert := (.split 8 0 (.leaf [11,1,3,5,17,8,0] [12,4,13,6,7,9,10,18] 1 4) (.split 8 1 (.leaf [11,1,3,5,17,8] [12,4,13,6,7,9,10,18] 1 4) (.split 8 2 l29 (.split 8 3 l1323 (.split 8 4 l30 (.split 8 5 l1324 (.split 8 6 l31 (.split 8 7 d1238 (.split 8 11 (.leaf [11,1,3,5,17,8] [12,4,13,6,7,9,10,18] 0 4) (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l1325 (.split 8 18 d1262 (.dead 8)))))))))))))))))
noncomputable def d1297 : Cert := (.split 0 2 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0,2] 1 0) (.split 0 3 l571 (.split 0 4 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 1) (.split 0 5 l573 (.split 0 6 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 3) (.split 0 7 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 4) (.split 0 8 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,7,8] [12,3,5,17,10,0] 0 4) (.split 0 12 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,3,5,17,10,18] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0,15] 1 3) (.split 0 16 (.leaf [11,1,3,5,17,10,18] [12,4,13,6,7,9,0,16] 1 3) (.split 0 17 l583 (.split 0 18 (.leaf [11,1,7,8] [12,3,5,17,10,0,18] 0 5) (.dead 0)))))))))))))))))
noncomputable def d1305 : Cert := (.split 8 0 l915 (.split 8 1 l1446 (.split 8 2 l29 (.split 8 3 l1323 (.split 8 4 l30 (.split 8 5 l1324 (.split 8 6 l31 (.split 8 7 l1447 (.split 8 11 d1297 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l1325 (.split 8 18 l1448 (.dead 8)))))))))))))))))
noncomputable def d1321 : Cert := (.split 7 0 d1305 (.split 7 1 (.leaf [11,2,3,5,17,10,0] [12,4,13,6,7,1] 0 4) (.split 7 2 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,2] 1 0) (.split 7 3 l612 (.split 7 4 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7] 1 1) (.split 7 5 l614 (.split 7 6 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7] 1 3) (.split 7 10 l912 (.split 7 11 l913 (.split 7 12 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7] 1 0) (.split 7 13 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7] 1 2) (.split 7 14 (.leaf [11,1,3,5,17,10,0] [12,4,14,6,7] 1 2) (.split 7 15 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,15] 1 3) (.split 7 16 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,16] 1 3) (.split 7 17 l623 (.split 7 18 (.leaf [11,1,3,5,17,10,0] [12,4,13,6,7,18] 1 4) (.dead 7)))))))))))))))))
noncomputable def d1344 : Cert := (.split 8 0 (.leaf [11,2,18,7,9,10] [12,3,5,6,8,0,1] 2 1) (.split 8 1 l1446 (.split 8 2 l29 (.split 8 3 l1323 (.split 8 4 l30 (.split 8 5 l1324 (.split 8 6 l31 (.split 8 7 l1447 (.split 8 11 (.leaf [11,2,18,7,8] [12,3,5,17,10,0,1] 0 1) (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l1325 (.split 8 18 l1448 (.dead 8)))))))))))))))))
noncomputable def d1345 : Cert := (.split 2 0 l10 (.split 2 1 l794 (.split 2 4 (.leaf [11,2,4,13,6,7,9,0] [12,3,5,17,10,18,1] 0 1) (.split 2 5 l11 (.split 2 6 l861 (.split 2 7 l12 (.split 2 8 (.leaf [11,2,8,9,0] [12,3,5,17,10,18,1] 0 1) (.split 2 9 l13 (.split 2 10 d1321 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d1344 (.dead 2)))))))))))))))))
noncomputable def d1383 : Cert := (.split 9 1 l1506 (.split 9 2 l1507 (.split 9 3 l756 (.split 9 4 l1508 (.split 9 5 l758 (.split 9 6 l1509 (.split 9 7 l1510 (.split 9 8 l1511 (.split 9 11 l956 (.split 9 12 l1512 (.split 9 13 l1513 (.split 9 14 l1514 (.split 9 15 l1515 (.split 9 16 l1516 (.split 9 17 l768 (.split 9 18 l957 (.dead 9)))))))))))))))))
noncomputable def d1384 : Cert := (.split 2 0 l10 (.split 2 1 l794 (.split 2 4 (.leaf [11,2,4,13,6,7,9,0] [12,3,5,17,18,1] 0 1) (.split 2 5 l11 (.split 2 6 l862 (.split 2 7 l12 (.split 2 8 (.leaf [11,2,8,9,0] [12,3,5,17,18,1] 0 1) (.split 2 9 l13 (.split 2 10 (.leaf [11,2,10,0] [12,3,5,17,18,1] 0 1) (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d1383 (.dead 2)))))))))))))))))
noncomputable def d1385 : Cert := (.split 17 0 l1330 (.split 17 1 (.leaf [11,1,3,5,17] [12,4,13,6,7,8,10,18] 1 4) (.split 17 2 l1331 (.split 17 3 l1332 (.split 17 4 l1333 (.split 17 5 l1334 (.split 17 8 d1263 (.split 17 9 l1335 (.split 17 10 d1345 (.split 17 11 l1336 (.split 17 12 l1337 (.split 17 13 l1338 (.split 17 14 l1339 (.split 17 15 l1340 (.split 17 16 l1341 (.split 17 18 d1384 (.dead 17)))))))))))))))))
noncomputable def d1409 : Cert := (.split 7 0 (.leaf [11,1,7,0] [12,3,5,6,8,9,10,18] 1 5) (.split 7 1 (.leaf [11,1,7] [12,3,5,6,8,9,10,18] 1 5) (.split 7 2 l1358 (.split 7 3 l974 (.split 7 4 l1359 (.split 7 5 (.leaf [11,1,7,5,17] [12,4,13,6,8,9,10,18] 2 5) (.split 7 6 l1360 (.split 7 10 (.leaf [11,2,3,5,17,8,9,0] [12,4,13,6,7,10,18,1] 0 4) (.split 7 11 (.leaf [11,1,7] [12,3,5,6,8,9,10,18] 0 5) (.split 7 12 l1362 (.split 7 13 (.leaf [11,1,7,13,5,17] [12,4,14,6,8,9,10,18] 2 5) (.split 7 14 (.leaf [11,1,7,14,5,17] [12,4,13,6,8,9,10,18] 2 5) (.split 7 15 (.leaf [11,1,7,15,5,17] [12,4,13,6,8,9,10,18] 2 5) (.split 7 16 (.leaf [11,1,7,16,5,17] [12,4,13,6,8,9,10,18] 2 5) (.split 7 17 (.leaf [11,1,7,17] [12,3,5,6,8,9,10,18] 2 5) (.split 7 18 (.leaf [11,2,3,5,17,8,9,0] [12,4,13,6,7,18,1] 0 4) (.dead 7)))))))))))))))))
noncomputable def d1427 : Cert := (.split 8 0 (.leaf [11,1,7,8,0] [12,3,5,17,10,18,9] 1 4) (.split 8 1 l1446 (.split 8 2 l29 (.split 8 3 l1323 (.split 8 4 l30 (.split 8 5 l1324 (.split 8 6 l31 (.split 8 7 l1447 (.split 8 11 (.leaf [11,1,7,8] [12,3,5,17,10,18,9] 0 4) (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 l1325 (.split 8 18 (.leaf [11,2,3,5,17,10,0] [12,4,13,6,7,8,18,1] 0 4) (.dead 8)))))))))))))))))
noncomputable def d1450 : Cert := (.split 9 1 l1506 (.split 9 2 l1507 (.split 9 3 (.leaf [11,1,7,8,10,0] [12,3,5,17,18,9] 1 1) (.split 9 4 l1508 (.split 9 5 (.leaf [11,1,7,8,10,0] [12,3,5,17,18,9] 1 2) (.split 9 6 l1509 (.split 9 7 l1510 (.split 9 8 l1511 (.split 9 11 (.leaf [11,2,3,5,17,18,9] [12,4,13,6,7,8,10,0,1] 0 4) (.split 9 12 l1512 (.split 9 13 l1513 (.split 9 14 l1514 (.split 9 15 l1515 (.split 9 16 l1516 (.split 9 17 (.leaf [11,1,7,8,10,0] [12,3,5,17,18,9] 1 3) (.split 9 18 (.leaf [11,1,7,8,10,0] [12,3,5,17,18,9] 1 4) (.dead 9)))))))))))))))))
noncomputable def d1451 : Cert := (.split 17 0 l1330 (.split 17 1 (.leaf [11,1,3,5,17] [12,4,13,6,7,9,10,18] 1 5) (.split 17 2 l1331 (.split 17 3 l1332 (.split 17 4 l1333 (.split 17 5 l1334 (.split 17 8 d1409 (.split 17 9 l1335 (.split 17 10 d1427 (.split 17 11 l1336 (.split 17 12 l1337 (.split 17 13 l1338 (.split 17 14 l1339 (.split 17 15 l1340 (.split 17 16 l1341 (.split 17 18 d1450 (.dead 17)))))))))))))))))
noncomputable def d1470 : Cert := (.split 17 0 l1330 (.split 17 1 (.leaf [11,1,3,5,17] [12,4,13,6,7,9,0,2] 1 0) (.split 17 2 l1331 (.split 17 3 l1332 (.split 17 4 l1333 (.split 17 5 l1334 (.split 17 8 (.leaf [11,2,3,5,17,8,10,18] [12,4,13,6,7,9,0,1] 0 4) (.split 17 9 l1335 (.split 17 10 (.leaf [11,2,3,5,17,10,18] [12,4,13,6,7,9,0,1] 0 4) (.split 17 11 l1336 (.split 17 12 l1337 (.split 17 13 l1338 (.split 17 14 l1339 (.split 17 15 l1340 (.split 17 16 l1341 (.split 17 18 (.leaf [11,2,3,5,17,18] [12,4,13,6,7,9,0,1] 0 4) (.dead 17)))))))))))))))))
noncomputable def d1486 : Cert := (.split 0 2 d1470 (.split 0 3 l192 (.split 0 4 l193 (.split 0 5 l194 (.split 0 6 l195 (.split 0 7 l196 (.split 0 8 l197 (.split 0 9 l198 (.split 0 10 l199 (.split 0 12 l200 (.split 0 13 l201 (.split 0 14 l202 (.split 0 15 l203 (.split 0 16 l204 (.split 0 17 l205 (.split 0 18 l206 (.dead 0)))))))))))))))))
noncomputable def d1501 : Cert := (.split 2 0 l10 (.split 2 1 d1486 (.split 2 4 l1077 (.split 2 5 l11 (.split 2 6 l1078 (.split 2 7 l12 (.split 2 8 l1079 (.split 2 9 l13 (.split 2 10 l1080 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 l1081 (.dead 2)))))))))))))))))
noncomputable def d1508 : Cert := (.split 18 2 l63 (.split 18 3 (.leaf [11,1,7,9,0] [12,3,5,6,8,10,18] 1 1) (.split 18 4 l64 (.split 18 5 (.leaf [11,1,7,9,0] [12,3,5,6,8,10,18] 1 2) (.split 18 6 l65 (.split 18 7 d1385 (.split 18 8 l66 (.split 18 9 d1451 (.split 18 10 l67 (.split 18 11 d1501 (.split 18 12 l68 (.split 18 13 l69 (.split 18 14 l70 (.split 18 15 l71 (.split 18 16 l72 (.split 18 17 (.leaf [11,1,7,9,0] [12,3,5,6,8,10,18,17] 1 3) (.dead 18)))))))))))))))))
noncomputable def d1572 : Cert := (.split 0 2 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0,2] 1 0) (.split 0 3 l571 (.split 0 4 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 1) (.split 0 5 l573 (.split 0 6 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 3) (.split 0 7 l575 (.split 0 8 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 5) (.split 0 10 (.leaf [11,1,9] [12,3,5,6,7,10,0] 0 5) (.split 0 12 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 0) (.split 0 13 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0] 1 2) (.split 0 14 (.leaf [11,1,3,5,17,7,10,18] [12,4,14,6,8,9,0] 1 2) (.split 0 15 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0,15] 1 3) (.split 0 16 (.leaf [11,1,3,5,17,7,10,18] [12,4,13,6,8,9,0,16] 1 3) (.split 0 17 l583 (.split 0 18 (.leaf [11,1,9] [12,3,5,6,7,10,0,18] 0 6) (.dead 0)))))))))))))))))
noncomputable def d1580 : Cert := (.split 9 1 l1661 (.split 9 2 l1662 (.split 9 3 (.leaf [11,2,10,0] [12,3,5,6,7,9] 0 1) (.split 9 4 l1663 (.split 9 5 (.leaf [11,2,10,0] [12,3,5,6,7,9] 0 2) (.split 9 6 l1664 (.split 9 7 (.leaf [11,2,10,0] [12,3,5,6,7,9] 0 4) (.split 9 8 l1665 (.split 9 11 d1572 (.split 9 12 l1666 (.split 9 13 l1667 (.split 9 14 l1668 (.split 9 15 l1669 (.split 9 16 l1670 (.split 9 17 (.leaf [11,2,10,0] [12,3,5,17,7,9] 0 3) (.split 9 18 l1671 (.dead 9)))))))))))))))))
noncomputable def d1588 : Cert := (.split 6 0 (.leaf [11,2,10,18,9] [12,3,5,6,0,1] 2 1) (.split 6 1 (.leaf [11,2,10,0] [12,3,5,6,1] 0 1) (.split 6 2 l22 (.split 6 3 (.leaf [11,1,9,0] [12,3,5,6] 1 1) (.split 6 4 l23 (.split 6 5 (.leaf [11,1,9,0] [12,3,5,6] 1 2) (.split 6 9 (.leaf [11,1,3,5,17,7,8] [12,4,13,6,9,10,18] 0 4) (.split 6 10 (.leaf [11,1,3,5,17,7,8] [12,4,13,6,10,18,9] 0 4) (.split 6 11 d1580 (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 (.leaf [11,1,9,0] [12,3,5,6,17] 1 3) (.split 6 18 (.leaf [11,2,10,0] [12,3,5,6,18,1] 0 1) (.dead 6)))))))))))))))))
noncomputable def d1596 : Cert := (.split 8 0 l1040 (.split 8 1 l626 (.split 8 2 l29 (.split 8 3 (.leaf [11,1,9,0] [12,3,5,6,8] 1 1) (.split 8 4 l30 (.split 8 5 (.leaf [11,1,9,0] [12,3,5,6,8] 1 2) (.split 8 6 l31 (.split 8 7 (.leaf [11,1,9,0] [12,3,5,6,7,8] 1 4) (.split 8 11 d1588 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 (.leaf [11,1,9,0] [12,3,5,6,8,17] 1 3) (.split 8 18 l1041 (.dead 8)))))))))))))))))
noncomputable def d1619 : Cert := (.split 9 1 l1661 (.split 9 2 l1662 (.split 9 3 l756 (.split 9 4 l1663 (.split 9 5 l758 (.split 9 6 l1664 (.split 9 7 l760 (.split 9 8 l1665 (.split 9 11 l1074 (.split 9 12 l1666 (.split 9 13 l1667 (.split 9 14 l1668 (.split 9 15 l1669 (.split 9 16 l1670 (.split 9 17 l768 (.split 9 18 l1671 (.dead 9)))))))))))))))))
noncomputable def d1620 : Cert := (.split 2 0 l10 (.split 2 1 l960 (.split 2 4 (.leaf [11,2,4,13,6,8,9,0] [12,3,5,17,7,10,18,1] 0 1) (.split 2 5 l11 (.split 2 6 l1014 (.split 2 7 l12 (.split 2 8 l1031 (.split 2 9 l13 (.split 2 10 d1596 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d1619 (.dead 2)))))))))))))))))
noncomputable def d1659 : Cert := (.split 9 1 (.leaf [11,2,3,5,17,7,18,0] [12,4,13,6,8,9,1] 0 5) (.split 9 2 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9,2] 1 0) (.split 9 3 l756 (.split 9 4 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9] 1 1) (.split 9 5 l758 (.split 9 6 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9] 1 3) (.split 9 7 l760 (.split 9 8 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9] 1 4) (.split 9 11 l1074 (.split 9 12 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9] 1 0) (.split 9 13 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9] 1 2) (.split 9 14 (.leaf [11,1,3,5,17,7,18] [12,4,14,6,8,9] 1 2) (.split 9 15 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9,15] 1 3) (.split 9 16 (.leaf [11,1,3,5,17,7,18] [12,4,13,6,8,9,16] 1 3) (.split 9 17 l768 (.split 9 18 l1075 (.dead 9)))))))))))))))))
noncomputable def d1660 : Cert := (.split 2 0 l10 (.split 2 1 l960 (.split 2 4 (.leaf [11,2,4,13,6,8,9,0] [12,3,5,17,7,18,1] 0 1) (.split 2 5 l11 (.split 2 6 l1015 (.split 2 7 l12 (.split 2 8 l1032 (.split 2 9 l13 (.split 2 10 l1039 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 d1659 (.dead 2)))))))))))))))))
noncomputable def d1661 : Cert := (.split 7 0 l1613 (.split 7 1 (.leaf [11,1,3,5,17,7] [12,4,13,6,8,9,10,18] 1 5) (.split 7 2 l1614 (.split 7 3 l1615 (.split 7 4 l1616 (.split 7 5 l1617 (.split 7 6 l1618 (.split 7 10 d1620 (.split 7 11 l1619 (.split 7 12 l1620 (.split 7 13 l1621 (.split 7 14 l1622 (.split 7 15 l1623 (.split 7 16 l1624 (.split 7 17 l1625 (.split 7 18 d1660 (.dead 7)))))))))))))))))
noncomputable def d1680 : Cert := (.split 7 0 l1613 (.split 7 1 (.leaf [11,1,3,5,17,7] [12,4,13,6,8,9,0,2] 1 0) (.split 7 2 l1614 (.split 7 3 l1615 (.split 7 4 l1616 (.split 7 5 l1617 (.split 7 6 l1618 (.split 7 10 (.leaf [11,2,3,5,17,7,10,18] [12,4,13,6,8,9,0,1] 0 5) (.split 7 11 l1619 (.split 7 12 l1620 (.split 7 13 l1621 (.split 7 14 l1622 (.split 7 15 l1623 (.split 7 16 l1624 (.split 7 17 l1625 (.split 7 18 (.leaf [11,2,3,5,17,7,18] [12,4,13,6,8,9,0,1] 0 5) (.dead 7)))))))))))))))))
noncomputable def d1696 : Cert := (.split 0 2 d1680 (.split 0 3 l192 (.split 0 4 l193 (.split 0 5 l194 (.split 0 6 l195 (.split 0 7 l196 (.split 0 8 l197 (.split 0 9 l198 (.split 0 10 l199 (.split 0 12 l200 (.split 0 13 l201 (.split 0 14 l202 (.split 0 15 l203 (.split 0 16 l204 (.split 0 17 l205 (.split 0 18 l206 (.dead 0)))))))))))))))))
noncomputable def d1711 : Cert := (.split 2 0 l10 (.split 2 1 d1696 (.split 2 4 l1077 (.split 2 5 l11 (.split 2 6 l1078 (.split 2 7 l12 (.split 2 8 l1079 (.split 2 9 l13 (.split 2 10 l1080 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 l1081 (.dead 2)))))))))))))))))
noncomputable def d1718 : Cert := (.split 18 2 l63 (.split 18 3 (.leaf [11,1,9,0] [12,3,5,6,8,10,18] 1 1) (.split 18 4 l64 (.split 18 5 (.leaf [11,1,9,0] [12,3,5,6,8,10,18] 1 2) (.split 18 6 l65 (.split 18 7 (.leaf [11,1,9,0] [12,3,5,6,7,8,10,18] 1 4) (.split 18 8 l66 (.split 18 9 d1661 (.split 18 10 l67 (.split 18 11 d1711 (.split 18 12 l68 (.split 18 13 l69 (.split 18 14 l70 (.split 18 15 l71 (.split 18 16 l72 (.split 18 17 (.leaf [11,1,9,0] [12,3,5,6,8,10,18,17] 1 3) (.dead 18)))))))))))))))))
noncomputable def d1736 : Cert := (.split 0 2 (.leaf [11,1] [12,3,5,6,7,9,0,2] 0 1) (.split 0 3 (.leaf [11,1] [12,3,5,6,7,9,0] 0 1) (.split 0 4 (.leaf [11,1] [12,4,13,6,7,9,0] 0 1) (.split 0 5 (.leaf [11,1] [12,3,5,6,7,9,0] 0 2) (.split 0 6 (.leaf [11,1] [12,3,5,6,7,9,0] 0 3) (.split 0 7 (.leaf [11,1] [12,3,5,6,7,9,0] 0 4) (.split 0 8 (.leaf [11,1] [12,3,5,6,8,9,0] 0 4) (.split 0 9 (.leaf [11,1] [12,3,5,6,7,9,0] 0 5) (.split 0 10 (.leaf [11,1] [12,3,5,6,8,10,0] 0 5) (.split 0 12 (.leaf [11,1] [12,3,5,6,7,9,0] 0 0) (.split 0 13 (.leaf [11,1] [12,4,13,6,7,9,0] 0 2) (.split 0 14 (.leaf [11,1] [12,4,14,6,7,9,0] 0 2) (.split 0 15 (.leaf [11,1] [12,3,5,6,7,9,0,15] 0 2) (.split 0 16 (.leaf [11,1] [12,3,5,6,7,9,0,16] 0 2) (.split 0 17 (.leaf [11,1] [12,3,5,17,7,9,0] 0 3) (.split 0 18 (.leaf [11,1] [12,3,5,6,7,9,0,18] 0 6) (.dead 0)))))))))))))))))
noncomputable def d1760 : Cert := (.split 0 2 (.leaf [11,1,3,5] [12,4,13,6,7,9,0,2] 1 0) (.split 0 3 l192 (.split 0 4 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 1) (.split 0 5 l194 (.split 0 6 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 3) (.split 0 7 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 4) (.split 0 8 (.leaf [11,1,3,5] [12,4,13,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,3,5] [12,4,13,6,8,10,0] 1 5) (.split 0 12 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,3,5] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,3,5] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,3,5] [12,4,13,6,7,9,0,15] 1 3) (.split 0 16 (.leaf [11,1,3,5] [12,4,13,6,7,9,0,16] 1 3) (.split 0 17 (.leaf [11,1,3,5] [12,4,13,6,7,9,0,17] 1 3) (.split 0 18 (.leaf [11,1,3,5] [12,4,13,6,7,9,0,18] 1 6) (.dead 0)))))))))))))))))
noncomputable def d1775 : Cert := (.split 2 0 l10 (.split 2 1 d1760 (.split 2 4 (.leaf [11,2,4,13,6,7,9,0] [12,3,5,1] 0 1) (.split 2 5 l11 (.split 2 6 (.leaf [11,2,6,7,9,0] [12,3,5,1] 0 1) (.split 2 7 l12 (.split 2 8 (.leaf [11,2,8,9,0] [12,3,5,1] 0 1) (.split 2 9 l13 (.split 2 10 (.leaf [11,2,10,0] [12,3,5,1] 0 1) (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 (.leaf [11,2,18,0] [12,3,5,1] 0 1) (.dead 2)))))))))))))))))
noncomputable def d1796 : Cert := (.split 9 1 l1957 (.split 9 2 l1958 (.split 9 3 (.leaf [11,1,17,6,0] [12,3,5,8,9] 1 1) (.split 9 4 l1959 (.split 9 5 (.leaf [11,1,17,6,0] [12,3,5,8,9] 1 2) (.split 9 6 l1960 (.split 9 7 l1961 (.split 9 8 (.leaf [11,1,17,6,0] [12,3,5,8,9] 1 3) (.split 9 11 (.leaf [11,2,3,5,8,9] [12,4,13,6,0,1,17] 0 3) (.split 9 12 l1962 (.split 9 13 l1963 (.split 9 14 l1964 (.split 9 15 l1965 (.split 9 16 l1966 (.split 9 17 l1967 (.split 9 18 l1968 (.dead 9)))))))))))))))))
noncomputable def d1825 : Cert := (.split 7 0 (.leaf [11,1,17,7,0] [12,3,5,8,9] 1 3) (.split 7 1 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,7,1,17] 0 3) (.split 7 2 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7,2] 1 0) (.split 7 3 (.leaf [11,1,3,5,17,7] [12,4,13,6,8,9] 2 4) (.split 7 4 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7] 1 1) (.split 7 5 (.leaf [11,1,17,7,5] [12,4,13,6,8,9] 2 4) (.split 7 6 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7] 1 3) (.split 7 10 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,7,10,18,1,17] 0 3) (.split 7 11 (.leaf [11,1,17,7] [12,3,5,8,9] 0 3) (.split 7 12 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7] 1 0) (.split 7 13 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7] 1 2) (.split 7 14 (.leaf [11,1,3,5,8,9,0] [12,4,14,6,7] 1 2) (.split 7 15 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7,15] 1 3) (.split 7 16 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7,16] 1 3) (.split 7 17 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,7,17] 1 3) (.split 7 18 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,7,18,1,17] 0 3) (.dead 7)))))))))))))))))
noncomputable def d1842 : Cert := (.split 0 2 l1928 (.split 0 3 (.leaf [11,1,17,7,8,10,18] [12,3,5,6,9,0] 1 1) (.split 0 4 l1929 (.split 0 5 (.leaf [11,1,17,7,8,10,18] [12,3,5,6,9,0] 1 2) (.split 0 6 l1930 (.split 0 7 l1931 (.split 0 8 (.leaf [11,1,17,6,9] [12,3,5,8,10,0] 0 3) (.split 0 9 l1932 (.split 0 10 (.leaf [11,1,17,6,9] [12,3,5,8,10,0] 0 4) (.split 0 12 l1933 (.split 0 13 l1934 (.split 0 14 l1935 (.split 0 15 l1936 (.split 0 16 l1937 (.split 0 17 l1938 (.split 0 18 (.leaf [11,1,17,6,9] [12,3,5,8,10,0,18] 0 5) (.dead 0)))))))))))))))))
noncomputable def d1850 : Cert := (.split 9 1 l1957 (.split 9 2 l1958 (.split 9 3 (.leaf [11,1,17,7,8,10,0] [12,3,5,6,9] 1 1) (.split 9 4 l1959 (.split 9 5 (.leaf [11,1,17,7,8,10,0] [12,3,5,6,9] 1 2) (.split 9 6 l1960 (.split 9 7 l1961 (.split 9 8 d1825 (.split 9 11 d1842 (.split 9 12 l1962 (.split 9 13 l1963 (.split 9 14 l1964 (.split 9 15 l1965 (.split 9 16 l1966 (.split 9 17 l1967 (.split 9 18 l1968 (.dead 9)))))))))))))))))
noncomputable def d1868 : Cert := (.split 0 2 l1928 (.split 0 3 (.leaf [11,1,17,6] [12,3,5,8,9,0] 0 1) (.split 0 4 l1929 (.split 0 5 (.leaf [11,1,17,6] [12,3,5,8,9,0] 0 2) (.split 0 6 l1930 (.split 0 7 l1931 (.split 0 8 (.leaf [11,1,17,6] [12,3,5,8,9,0] 0 3) (.split 0 9 l1932 (.split 0 10 (.leaf [11,1,17,6] [12,3,5,8,10,0] 0 4) (.split 0 12 l1933 (.split 0 13 l1934 (.split 0 14 l1935 (.split 0 15 l1936 (.split 0 16 l1937 (.split 0 17 l1938 (.split 0 18 (.leaf [11,1,17,6] [12,3,5,8,9,0,18] 0 5) (.dead 0)))))))))))))))))
noncomputable def d1876 : Cert := (.split 6 0 d1796 (.split 6 1 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,1,17] 0 3) (.split 6 2 l22 (.split 6 3 (.leaf [11,1,17,7,9,0] [12,3,5,6] 1 1) (.split 6 4 l23 (.split 6 5 (.leaf [11,1,17,7,9,0] [12,3,5,6] 1 2) (.split 6 9 d1850 (.split 6 10 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,10,18,1,17] 0 3) (.split 6 11 d1868 (.split 6 12 l24 (.split 6 13 l25 (.split 6 14 l26 (.split 6 15 l27 (.split 6 16 l28 (.split 6 17 (.leaf [11,1,3,5,8,9,0] [12,4,13,6,17] 1 3) (.split 6 18 (.leaf [11,2,3,5,8,9,0] [12,4,13,6,18,1,17] 0 3) (.dead 6)))))))))))))))))
noncomputable def d1909 : Cert := (.split 2 0 l10 (.split 2 1 l1174 (.split 2 4 (.leaf [11,2,4,13,6,8,0] [12,3,5,17,7,9,10,18] 0 3) (.split 2 5 l11 (.split 2 6 (.leaf [11,2,6,8,0] [12,3,5,17,7,9,10,18] 0 3) (.split 2 7 l12 (.split 2 8 (.leaf [11,2,8,0] [12,3,5,17,7,9,10,18] 0 3) (.split 2 9 l13 (.split 2 10 l1250 (.split 2 11 l14 (.split 2 13 l15 (.split 2 14 l16 (.split 2 15 l17 (.split 2 16 l18 (.split 2 17 l19 (.split 2 18 (.leaf [11,2,18,17,7,9,10] [12,3,5,6,8,0,1] 2 1) (.dead 2)))))))))))))))))
noncomputable def d1910 : Cert := (.split 18 2 l63 (.split 18 3 (.leaf [11,1,17,7,9,0] [12,3,5,6,8,10,18] 1 1) (.split 18 4 l64 (.split 18 5 (.leaf [11,1,17,7,9,0] [12,3,5,6,8,10,18] 1 2) (.split 18 6 l65 (.split 18 7 (.leaf [11,1,17,6,8,0] [12,3,5,10,18,7,9] 1 3) (.split 18 8 l66 (.split 18 9 (.leaf [11,1,17,6,8,0] [12,3,5,10,18,9] 1 3) (.split 18 10 l67 (.split 18 11 (.leaf [11,2,3,5,10,18] [12,4,13,6,7,9,0,1,17] 0 3) (.split 18 12 l68 (.split 18 13 l69 (.split 18 14 l70 (.split 18 15 l71 (.split 18 16 l72 (.split 18 17 d1909 (.dead 18)))))))))))))))))
noncomputable def d1934 : Cert := (.split 0 2 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0,2] 1 0) (.split 0 3 (.leaf [11,1,17,6,8] [12,3,5,10,0] 0 1) (.split 0 4 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 1) (.split 0 5 (.leaf [11,1,17,6,8] [12,3,5,10,0] 0 2) (.split 0 6 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 3) (.split 0 7 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 4) (.split 0 8 (.leaf [11,1,3,5,10,18] [12,4,13,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,17,6,8] [12,3,5,10,0] 0 3) (.split 0 12 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,3,5,10,18] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0,15] 1 3) (.split 0 16 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0,16] 1 3) (.split 0 17 (.leaf [11,1,3,5,10,18] [12,4,13,6,7,9,0,17] 1 3) (.split 0 18 (.leaf [11,1,17,6,8] [12,3,5,10,0,18] 0 4) (.dead 0)))))))))))))))))
noncomputable def d1942 : Cert := (.split 8 0 d1910 (.split 8 1 (.leaf [11,2,3,5,10,0] [12,4,13,6,8,1,17] 0 3) (.split 8 2 l29 (.split 8 3 (.leaf [11,1,17,7,9,0] [12,3,5,6,8] 1 1) (.split 8 4 l30 (.split 8 5 (.leaf [11,1,17,7,9,0] [12,3,5,6,8] 1 2) (.split 8 6 l31 (.split 8 7 l1387 (.split 8 11 d1934 (.split 8 12 l32 (.split 8 13 l33 (.split 8 14 l34 (.split 8 15 l35 (.split 8 16 l36 (.split 8 17 (.leaf [11,1,3,5,10,0] [12,4,13,6,8,17] 1 3) (.split 8 18 (.leaf [11,2,3,5,10,0] [12,4,13,6,8,18,1,17] 0 3) (.dead 8)))))))))))))))))
noncomputable def d1974 : Cert := (.split 0 2 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0,2] 1 0) (.split 0 3 (.leaf [11,1,17,6,8,10] [12,3,5,18,0] 0 1) (.split 0 4 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 1) (.split 0 5 (.leaf [11,1,17,6,8,10] [12,3,5,18,0] 0 2) (.split 0 6 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 3) (.split 0 7 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 4) (.split 0 8 (.leaf [11,1,3,5,18] [12,4,13,6,8,9,0] 1 4) (.split 0 9 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 5) (.split 0 10 (.leaf [11,1,3,5,18] [12,4,13,6,8,10,0] 1 5) (.split 0 12 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 0) (.split 0 13 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0] 1 2) (.split 0 14 (.leaf [11,1,3,5,18] [12,4,14,6,7,9,0] 1 2) (.split 0 15 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0,15] 1 3) (.split 0 16 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0,16] 1 3) (.split 0 17 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,0,17] 1 3) (.split 0 18 (.leaf [11,1,17,6,8,10] [12,3,5,18,0] 0 3) (.dead 0)))))))))))))))))
noncomputable def d1981 : Cert := (.split 10 1 (.leaf [11,2,3,5,18,0] [12,4,13,6,8,10,1,17] 0 3) (.split 10 2 l37 (.split 10 3 (.leaf [11,1,17,7,9,0] [12,3,5,6,8,10] 1 1) (.split 10 4 l38 (.split 10 5 (.leaf [11,1,17,7,9,0] [12,3,5,6,8,10] 1 2) (.split 10 6 l39 (.split 10 7 (.leaf [11,1,3,5,18] [12,4,13,6,7,8,10] 1 4) (.split 10 8 l40 (.split 10 9 (.leaf [11,1,3,5,18] [12,4,13,6,7,9,10] 1 5) (.split 10 11 d1974 (.split 10 12 l41 (.split 10 13 l42 (.split 10 14 l43 (.split 10 15 l44 (.split 10 16 l45 (.split 10 17 (.leaf [11,1,3,5,18] [12,4,13,6,8,10,17] 1 3) (.dead 10)))))))))))))))))
noncomputable def d1982 : Cert := (.split 5 0 (.leaf [11,2,3,5,0] [12,4,13,6,8,10,18,1,17] 0 3) (.split 5 1 d1775 (.split 5 2 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1,17] 1 3) (.split 5 3 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1,17] 2 3) (.split 5 4 (.leaf [11,1,17,7,9,0] [12,4,13,5] 1 1) (.split 5 7 (.leaf [11,2,3,5,7,9,0] [12,4,13,6,8,10,18,1,17] 0 3) (.split 5 8 d1876 (.split 5 9 (.leaf [11,2,3,5,9,0] [12,4,13,6,8,10,18,1,17] 0 3) (.split 5 10 d1942 (.split 5 11 (.leaf [11,2,3,5] [12,4,13,6,7,9,0,1,17] 0 3) (.split 5 12 (.leaf [11,1,17,7,9,0] [12,3,5] 1 0) (.split 5 13 (.leaf [11,2,3,5,13] [12,4,14,6,7,9,0,1,17] 3 3) (.split 5 14 (.leaf [11,2,3,5,14] [12,4,13,6,7,9,0,1,17] 3 3) (.split 5 15 (.leaf [11,2,3,5,15] [12,4,13,6,7,9,0,1,17] 3 3) (.split 5 16 (.leaf [11,2,3,5,16] [12,4,13,6,7,9,0,1,17] 3 3) (.split 5 18 d1981 (.dead 5)))))))))))))))))
noncomputable def d1984 : Cert := (.split 1 0 d64 (.split 1 4 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 1) (.split 1 5 d914 (.split 1 6 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 3) (.split 1 7 d1508 (.split 1 8 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 4) (.split 1 9 d1718 (.split 1 10 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 5) (.split 1 11 d1736 (.split 1 12 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 0) (.split 1 13 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 2) (.split 1 14 (.leaf [11,2,3,5,17,7,9,0] [12,4,14,6,8,10,18,1] 0 2) (.split 1 15 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1,15] 0 3) (.split 1 16 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1,16] 0 3) (.split 1 17 d1982 (.split 1 18 (.leaf [11,2,3,5,17,7,9,0] [12,4,13,6,8,10,18,1] 0 6) (.dead 1)))))))))))))))))
noncomputable def cert : Cert := d1984

set_option maxRecDepth 100000 in
theorem ok : chkTop 19 NN 11 12 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30793_aux

theorem PEqualNP.Outside.L_lib_30793 : let N : List (List ℕ) := [[1, 11], [2, 3], [3, 12], [4, 5], [13, 14], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2], [3, 4], [5, 6, 14, 15], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30793_aux.sound 19 PEqualNP.Outside.L_lib_30793_aux.NN 11 12 PEqualNP.Outside.L_lib_30793_aux.arcs PEqualNP.Outside.L_lib_30793_aux.cert (by decide) PEqualNP.Outside.L_lib_30793_aux.ok
