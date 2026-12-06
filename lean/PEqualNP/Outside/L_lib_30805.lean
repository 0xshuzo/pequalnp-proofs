import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30805_aux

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

def NN : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [18, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [6, 7, 19], [6, 7], [0, 10], [0, 1]]

def arcs : List ℕ := [11,12,45,46,67,79,100,101,144,145,178,179,199,200,232,233,265,266,298,308,320,341,353,354,364,385,386,418,419,430,450,451,483,484,517,518,529,549,550,582,583,595,614,615,640,650,672,673]

noncomputable def l12 : Cert := (.leaf [2,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l13 : Cert := (.leaf [2,5,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l14 : Cert := (.leaf [2,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l15 : Cert := (.leaf [2,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l16 : Cert := (.leaf [2,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l17 : Cert := (.leaf [2,12] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l18 : Cert := (.leaf [2,13] [21,1,14,3,4,16,6,8,10] 0 0)
noncomputable def l19 : Cert := (.leaf [2,14] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l20 : Cert := (.leaf [2,16,5,18,7,9,20,0,11] [21,1,13,3,4,17,6,8,10] 0 0)
noncomputable def l21 : Cert := (.leaf [2,17,5,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l22 : Cert := (.leaf [2,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l23 : Cert := (.leaf [2,19,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l24 : Cert := (.leaf [2,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l25 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3] 0 1)
noncomputable def l26 : Cert := (.leaf [2,15,4,16,5,18,7,9,20,0,11] [21,1,13,3,6,8,10] 0 0)
noncomputable def l27 : Cert := (.leaf [2,15,4,16,6,7,9,20,0,11] [21,1,13,3,8,10] 0 0)
noncomputable def l28 : Cert := (.leaf [2,15,4,16,6,7,9,20,0,11] [21,1,13,3,10] 0 0)
noncomputable def l29 : Cert := (.leaf [2,15,4,16,6,8,10,0,12] [21,1,13,3,11] 0 1)
noncomputable def l30 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,12] 0 1)
noncomputable def l31 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3] 0 2)
noncomputable def l32 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,14,3] 0 2)
noncomputable def l33 : Cert := (.leaf [2,15,4,17,5,18,7,9,20,0,11] [21,1,13,3,16,6,8,10] 0 0)
noncomputable def l34 : Cert := (.leaf [2,15,4,16,5,18,7,9,20,0,11] [21,1,13,3,17,6,8,10] 0 0)
noncomputable def l35 : Cert := (.leaf [2,15,4,16,5,19,7,9,20,0,11] [21,1,13,3,18,6,8,10] 0 0)
noncomputable def l36 : Cert := (.leaf [2,15,4,16,5,18,7,9,20,0,11] [21,1,13,3,19,6,8,10] 0 0)
noncomputable def l37 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3] 0 0)
noncomputable def l38 : Cert := (.leaf [2,15,4,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l39 : Cert := (.leaf [2,15,4] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l40 : Cert := (.leaf [2,15,4,7,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l41 : Cert := (.leaf [2,15,4,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l42 : Cert := (.leaf [2,15,4,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l43 : Cert := (.leaf [2,15,4,12] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l44 : Cert := (.leaf [2,15,4,13] [21,1,14,3,5,18,6,8,10] 0 0)
noncomputable def l45 : Cert := (.leaf [2,15,4,14] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l46 : Cert := (.leaf [2,15,4] [21,1,13,3,5,18,6,8,10] 1 0)
noncomputable def l47 : Cert := (.leaf [2,15,4,18,7,9,20,0,11] [21,1,13,3,5,19,6,8,10] 0 0)
noncomputable def l48 : Cert := (.leaf [2,15,4,19,7,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l49 : Cert := (.leaf [2,15,4,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l75 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 1)
noncomputable def l76 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 3)
noncomputable def l77 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 4)
noncomputable def l78 : Cert := (.leaf [2,15,4,16,6,8,9,20,0,11] [21,1,13,3,5,18,7,10] 0 0)
noncomputable def l79 : Cert := (.leaf [2,15,4,16,6,8,10,0,12] [21,1,13,3,5,18,7,11] 0 1)
noncomputable def l80 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,12] 0 1)
noncomputable def l81 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 2)
noncomputable def l82 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,14,3,5,18,7] 0 2)
noncomputable def l83 : Cert := (.leaf [2,15,4,17,6,8,10,0,11] [21,1,13,3,5,18,7,16] 0 4)
noncomputable def l84 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,17] 0 4)
noncomputable def l85 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 5)
noncomputable def l86 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19,7] 0 5)
noncomputable def l87 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7] 0 0)
noncomputable def l88 : Cert := (.leaf [2,15,4,16,6,8,0,11] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l89 : Cert := (.leaf [2,15,4,16,6,8] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l90 : Cert := (.leaf [2,15,4,16,6,8] [21,1,13,3,5,18,7,9,10] 2 0)
noncomputable def l91 : Cert := (.leaf [2,15,4,16,6,8] [21,1,13,3,5,18,7,9,10] 4 0)
noncomputable def l92 : Cert := (.leaf [2,15,4,16,6,8,11] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l93 : Cert := (.leaf [2,15,4,16,6,8,12] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l94 : Cert := (.leaf [2,15,4,16,6,8,13] [21,1,14,3,5,18,7,9,10] 0 0)
noncomputable def l95 : Cert := (.leaf [2,15,4,16,6,8,14] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l96 : Cert := (.leaf [2,15,4,16,6,8] [21,1,13,3,5,18,7,9,10] 1 0)
noncomputable def l97 : Cert := (.leaf [2,15,4,16,6,8] [21,1,13,3,5,18,7,9,10] 3 0)
noncomputable def l98 : Cert := (.leaf [2,15,4,17,6,8] [21,1,13,3,5,18,7,9,10] 3 0)
noncomputable def l99 : Cert := (.leaf [2,15,4,16,6,8,18] [21,1,13,3,5,19,7,9,10] 4 0)
noncomputable def l100 : Cert := (.leaf [2,15,4,16,6,8,19] [21,1,13,3,5,18,7,9,10] 4 0)
noncomputable def l101 : Cert := (.leaf [2,15,4,16,6,8,20,0,11] [21,1,13,3,5,18,7,9,10] 0 0)
noncomputable def l102 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 1)
noncomputable def l103 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 3)
noncomputable def l104 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 4)
noncomputable def l105 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 6)
noncomputable def l106 : Cert := (.leaf [2,15,4,16,6,8,10,0,12] [21,1,13,3,5,18,7,9,11] 0 1)
noncomputable def l107 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,12] 0 1)
noncomputable def l108 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 2)
noncomputable def l109 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,14,3,5,18,7,9] 0 2)
noncomputable def l110 : Cert := (.leaf [2,15,4,17,6,8,10,0,11] [21,1,13,3,5,18,7,9,16] 0 4)
noncomputable def l111 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,17] 0 4)
noncomputable def l112 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 5)
noncomputable def l113 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19,7,9] 0 5)
noncomputable def l114 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9] 0 0)
noncomputable def l115 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 0 1)
noncomputable def l116 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 2 1)
noncomputable def l117 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 4 1)
noncomputable def l118 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 5 1)
noncomputable def l119 : Cert := (.leaf [2,15,4,16,6,8,10,11] [21,0,12,1,13,3,5,18,7,9,20] 0 1)
noncomputable def l120 : Cert := (.leaf [2,15,4,16,6,8,10,12] [21,0,11,1,13,3,5,18,7,9,20] 0 1)
noncomputable def l121 : Cert := (.leaf [2,15,4,16,6,8,10,13] [21,0,11,1,14,3,5,18,7,9,20] 0 1)
noncomputable def l122 : Cert := (.leaf [2,15,4,16,6,8,10,14] [21,0,11,1,13,3,5,18,7,9,20] 0 1)
noncomputable def l123 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 1 1)
noncomputable def l124 : Cert := (.leaf [2,15,4,16,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 3 1)
noncomputable def l125 : Cert := (.leaf [2,15,4,17,6,8,10] [21,0,11,1,13,3,5,18,7,9,20] 3 1)
noncomputable def l126 : Cert := (.leaf [2,15,4,16,6,8,10,18] [21,0,11,1,13,3,5,19,7,9,20] 4 1)
noncomputable def l127 : Cert := (.leaf [2,15,4,16,6,8,10,19] [21,0,11,1,13,3,5,18,7,9,20] 4 1)
noncomputable def l128 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14] 0 1)
noncomputable def l129 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,4,16,6,8,10] 0 0)
noncomputable def l130 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,6,8,10] 0 0)
noncomputable def l131 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,8,10] 0 0)
noncomputable def l132 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,10] 0 0)
noncomputable def l133 : Cert := (.leaf [2,3,4,16,6,8,10,0,12] [21,1,14,11] 0 1)
noncomputable def l134 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14,12] 0 1)
noncomputable def l135 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,13,14] 0 2)
noncomputable def l136 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,15,4,16,6,8,10] 0 0)
noncomputable def l137 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,16,6,8,10] 0 0)
noncomputable def l138 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,17,6,8,10] 0 0)
noncomputable def l139 : Cert := (.leaf [2,3,5,19,7,9,20,0,11] [21,1,14,18,6,8,10] 0 0)
noncomputable def l140 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,1,14,19,6,8,10] 0 0)
noncomputable def l141 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14] 0 0)
noncomputable def l142 : Cert := (.leaf [2,15,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l143 : Cert := (.leaf [2,15] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l144 : Cert := (.leaf [2,15,5,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l145 : Cert := (.leaf [2,15,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l146 : Cert := (.leaf [2,15,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l147 : Cert := (.leaf [2,15,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l148 : Cert := (.leaf [2,15,12] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l149 : Cert := (.leaf [2,15,13] [21,1,14,3,4,16,6,8,10] 0 0)
noncomputable def l150 : Cert := (.leaf [2,15,14] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l151 : Cert := (.leaf [2,15,16,5,18,7,9,20,0,11] [21,1,13,3,4,17,6,8,10] 0 0)
noncomputable def l152 : Cert := (.leaf [2,15,17,5,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l153 : Cert := (.leaf [2,15,18,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l154 : Cert := (.leaf [2,15,19,7,9,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l155 : Cert := (.leaf [2,15,20,0,11] [21,1,13,3,4,16,6,8,10] 0 0)
noncomputable def l156 : Cert := (.leaf [2,15,4,17,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l157 : Cert := (.leaf [2,15,4,17] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l158 : Cert := (.leaf [2,15,4,17] [21,1,13,3,5,18,6,8,10] 2 0)
noncomputable def l159 : Cert := (.leaf [2,15,4,17,7,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l160 : Cert := (.leaf [2,15,4,17,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l161 : Cert := (.leaf [2,15,4,17,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l162 : Cert := (.leaf [2,15,4,17,12] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l163 : Cert := (.leaf [2,15,4,17,13] [21,1,14,3,5,18,6,8,10] 0 0)
noncomputable def l164 : Cert := (.leaf [2,15,4,17,14] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l165 : Cert := (.leaf [2,15,4,17] [21,1,13,3,5,18,6,8,10] 1 0)
noncomputable def l166 : Cert := (.leaf [2,15,4,16,17] [21,1,13,3,5,18,6,8,10] 3 0)
noncomputable def l167 : Cert := (.leaf [2,15,4,17,18,7,9,20,0,11] [21,1,13,3,5,19,6,8,10] 0 0)
noncomputable def l168 : Cert := (.leaf [2,15,4,17,19,7,9,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l169 : Cert := (.leaf [2,15,4,17,20,0,11] [21,1,13,3,5,18,6,8,10] 0 0)
noncomputable def l170 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19] 0 1)
noncomputable def l171 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19] 0 3)
noncomputable def l172 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19] 0 4)
noncomputable def l173 : Cert := (.leaf [2,15,4,16,6,7,9,20,0,11] [21,1,13,3,5,19,8,10] 0 0)
noncomputable def l174 : Cert := (.leaf [2,15,4,16,6,7,9,20,0,11] [21,1,13,3,5,19,10] 0 0)
noncomputable def l175 : Cert := (.leaf [2,15,4,16,6,8,10,0,12] [21,1,13,3,5,19,11] 0 1)
noncomputable def l176 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19,12] 0 1)
noncomputable def l177 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19] 0 2)
noncomputable def l178 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,14,3,5,19] 0 2)
noncomputable def l179 : Cert := (.leaf [2,15,4,17,6,8,10,0,11] [21,1,13,3,5,19,16] 0 4)
noncomputable def l180 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19,17] 0 4)
noncomputable def l181 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,19] 0 5)
noncomputable def l182 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19] 0 0)
noncomputable def l183 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 1)
noncomputable def l184 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 3)
noncomputable def l185 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 4)
noncomputable def l186 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 6)
noncomputable def l187 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 7)
noncomputable def l188 : Cert := (.leaf [2,15,4,16,6,8,10,0,12] [21,1,13,3,5,18,7,9,20,11] 0 1)
noncomputable def l189 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20,12] 0 1)
noncomputable def l190 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 2)
noncomputable def l191 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,14,3,5,18,7,9,20] 0 2)
noncomputable def l192 : Cert := (.leaf [2,15,4,17,6,8,10,0,11] [21,1,13,3,5,18,7,9,20,16] 0 4)
noncomputable def l193 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20,17] 0 4)
noncomputable def l194 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 5)
noncomputable def l195 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,19,7,9,20] 0 5)
noncomputable def l196 : Cert := (.leaf [2,15,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20] 0 0)
noncomputable def l197 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,4,16,6,8,10] 0 0)
noncomputable def l198 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,6,8,10] 0 0)
noncomputable def l199 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,8,10] 0 0)
noncomputable def l200 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,10] 0 0)
noncomputable def l201 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,15,4,16,6,8,10] 0 0)
noncomputable def l202 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,16,6,8,10] 0 0)
noncomputable def l203 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,17,6,8,10] 0 0)
noncomputable def l204 : Cert := (.leaf [2,3,5,19,7,9,20,0,11] [21,18,6,8,10] 0 0)
noncomputable def l205 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,19,6,8,10] 0 0)
noncomputable def l206 : Cert := (.leaf [2,15,4,16,6,1,13] [21,0,3,5,18,7,8,10] 0 1)
noncomputable def l207 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,5,18,7,8,10] 0 1)
noncomputable def l208 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,7,8,10] 0 1)
noncomputable def l209 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,8,10] 0 1)
noncomputable def l210 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,9,10] 0 1)
noncomputable def l211 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,10] 0 1)
noncomputable def l212 : Cert := (.leaf [2,15,4,16,6,1,14] [21,0,13,3,5,18,7,8,10] 0 1)
noncomputable def l213 : Cert := (.leaf [2,15,4,16,6,1,13] [21,0,14,3,5,18,7,8,10] 0 1)
noncomputable def l214 : Cert := (.leaf [2,3,4,17,6,1,13] [21,0,16,5,18,7,8,10] 0 1)
noncomputable def l215 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,17,5,18,7,8,10] 0 1)
noncomputable def l216 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,18,7,8,10] 0 1)
noncomputable def l217 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,19,7,8,10] 0 1)
noncomputable def l218 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,20] 0 1)
noncomputable def l219 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0] 0 0)
noncomputable def l220 : Cert := (.leaf [2,8,10,0,11] [21,1,13,3,4,16,6] 0 1)
noncomputable def l221 : Cert := (.leaf [2,10,0,11] [21,1,13,3,4,16,6] 0 1)
noncomputable def l222 : Cert := (.leaf [2,15,4,8,10,0,11] [21,1,13,3,5,18,6] 0 1)
noncomputable def l223 : Cert := (.leaf [2,15,4,10,0,11] [21,1,13,3,5,18,6] 0 1)
noncomputable def l240 : Cert := (.leaf [2,15,8,10,0,11] [21,1,13,3,4,16,6] 0 1)
noncomputable def l241 : Cert := (.leaf [2,15,10,0,11] [21,1,13,3,4,16,6] 0 1)
noncomputable def l242 : Cert := (.leaf [2,15,4,17,8,10,0,11] [21,1,13,3,5,18,6] 0 1)
noncomputable def l243 : Cert := (.leaf [2,15,4,17,10,0,11] [21,1,13,3,5,18,6] 0 1)
noncomputable def l244 : Cert := (.leaf [2,15,4,16,6,1,13] [21,3,5,18,7,8,10] 0 0)
noncomputable def l245 : Cert := (.leaf [2,3,4,16,6,1,13] [21,5,18,7,8,10] 0 0)
noncomputable def l246 : Cert := (.leaf [2,3,4,16,6,1,13] [21,7,8,10] 0 0)
noncomputable def l247 : Cert := (.leaf [2,3,4,16,6,1,13] [21,9,10] 0 0)
noncomputable def l248 : Cert := (.leaf [2,15,4,16,6,1,14] [21,13,3,5,18,7,8,10] 0 0)
noncomputable def l249 : Cert := (.leaf [2,15,4,16,6,1,13] [21,14,3,5,18,7,8,10] 0 0)
noncomputable def l250 : Cert := (.leaf [2,3,4,16,6,1,13] [21,20,10] 0 0)
noncomputable def l251 : Cert := (.leaf [2,1,13] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l253 : Cert := (.leaf [2,3] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l254 : Cert := (.leaf [2,3,15] [21,0,12,4,16,6,8,10] 1 1)
noncomputable def l258 : Cert := (.leaf [2,3,5,18,7] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l259 : Cert := (.leaf [2,3,5,18,7,15] [21,0,12,4,16,6,8,10] 1 1)
noncomputable def l262 : Cert := (.leaf [2,15,1,13] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l264 : Cert := (.leaf [2,3,5,18,6,1,13] [21,0,12,4,17] 0 0)
noncomputable def l265 : Cert := (.leaf [2,3,5,19] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l266 : Cert := (.leaf [2,3,5,19,15] [21,0,12,4,16,6,8,10] 1 1)
noncomputable def l267 : Cert := (.leaf [2,3,5,18,7,9,20] [21,0,12,4,16,6,8,10] 0 1)
noncomputable def l268 : Cert := (.leaf [2,3,5,18,7,9,20,15] [21,0,12,4,16,6,8,10] 1 1)
noncomputable def l269 : Cert := (.leaf [2,3,5,18,7,9,20,0,11] [21,12,4,16,6,8,10] 0 0)
noncomputable def l270 : Cert := (.leaf [2,3,4,16,6,1,13] [21,0,15] 0 0)
noncomputable def l271 : Cert := (.leaf [2,4,17,1,13] [21,0,6,8,10] 0 1)
noncomputable def l280 : Cert := (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,7,9,20,4,17] 0 1)
noncomputable def l281 : Cert := (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,9,20,4,17] 0 1)
noncomputable def l282 : Cert := (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,20,4,17] 0 1)
noncomputable def l284 : Cert := (.leaf [2,3,7,8,10,0,11] [21,1,14,5,18,6] 0 1)
noncomputable def l285 : Cert := (.leaf [2,3,9,10,0,11] [21,1,14,5,18,6] 0 1)
noncomputable def l286 : Cert := (.leaf [2,3,20,0,11] [21,1,14,5,18,6] 0 1)
noncomputable def l287 : Cert := (.leaf [2,3,4] [21,1,14,5,18,6] 1 1)
noncomputable def l288 : Cert := (.leaf [2,3,4,16,6,8] [21,1,14,5,18,7,9,10] 1 0)
noncomputable def l294 : Cert := (.leaf [2,3,9,20,6,1,13] [21,0,12,4,16,5,18,7,8,10] 0 1)
noncomputable def l295 : Cert := (.leaf [2,3,20,6,1,13] [21,0,12,4,16,5,18,7,8,10] 0 1)
noncomputable def l300 : Cert := (.leaf [2,3,5,18,7,8,10,0,11] [21,1,14,20,6] 0 1)
noncomputable def l308 : Cert := (.leaf [2,4,16,5,19] [21,1,13,3,7,8,10] 1 0)
noncomputable def l309 : Cert := (.leaf [2,4,16,5,19,9,20,0,11] [21,1,13,3,7,8,10] 0 0)
noncomputable def l310 : Cert := (.leaf [2,4,16,5,19,20,0,11] [21,1,13,3,7,8,10] 0 0)
noncomputable def l321 : Cert := (.leaf [2,3,9,20,8] [21,0,12,4,16,6,7] 2 3)
noncomputable def l322 : Cert := (.leaf [2,3,9,20,8] [21,0,12,4,16,6,7] 2 5)
noncomputable def l323 : Cert := (.leaf [2,4,16,6,7,20,0,11] [21,1,13,3,9,10] 0 0)
noncomputable def l338 : Cert := (.leaf [2,3,20,8,1,13] [21,0,12,4,16,6,7,9,10] 0 1)
noncomputable def l339 : Cert := (.leaf [2,3,20,8] [21,0,12,4,16,6,7,9,10] 1 1)
noncomputable def l342 : Cert := (.leaf [2,4,16,6,7,9,10,0,11] [21,1,13,3,20,8] 0 0)
noncomputable def l354 : Cert := (.leaf [2,4,16,6,7,9,20] [21,0,11,1,13,3] 1 1)
noncomputable def l357 : Cert := (.leaf [2,4,16,6,7,9,20] [21,0,11,1,14] 1 1)
noncomputable def l361 : Cert := (.leaf [2,4,16,6,7,9,20] [21,0,11,1,13,3] 3 1)
noncomputable def l365 : Cert := (.leaf [2,4,16,6,7,9,20] [21,0,11,1,13,3,5,19] 3 1)
noncomputable def l368 : Cert := (.leaf [2,4,16,6,8,9,20] [21,0,11,1,13,3] 4 1)
noncomputable def l370 : Cert := (.leaf [2,4,16,6,8,9,20] [21,0,11,1,13,3,5,18,7] 4 1)
noncomputable def l372 : Cert := (.leaf [2,4,16,6,8,9,20] [21,0,11,1,13,3,5,19] 4 1)
noncomputable def l376 : Cert := (.leaf [2,4,16,5,18,6,8] [21,1,13,3,20,10] 3 0)
noncomputable def l377 : Cert := (.leaf [2,4,16,6,7,8] [21,1,13,3,20,10] 4 0)
noncomputable def l384 : Cert := (.leaf [2,3,5,18,7,9,20,0,1,13] [21,11,12,4,16,6,8,10] 0 0)
noncomputable def l385 : Cert := (.leaf [2,3,5,18,7,9,20,0] [21,11,12,4,16,6,8,10] 0 0)
noncomputable def l392 : Cert := (.leaf [2,3,4,17] [21,0,11,1,14] 1 1)
noncomputable def l393 : Cert := (.leaf [2,3,4,17] [21,1,14,5,18,6] 1 1)
noncomputable def l394 : Cert := (.leaf [2,3,4,17] [21,1,14,7,8,10] 1 0)
noncomputable def l395 : Cert := (.leaf [2,3,4,17] [21,1,14,9,10] 1 0)
noncomputable def l396 : Cert := (.leaf [2,3,4,17] [21,1,14,20,10] 1 0)
noncomputable def l397 : Cert := (.leaf [2,3,4,17,1,13] [21,0,6,8,10] 0 1)
noncomputable def l415 : Cert := (.leaf [2,3,7,9,20,6] [21,0,12,4,16,5,19] 2 3)
noncomputable def l416 : Cert := (.leaf [2,15,4,16,5,19,9,20,0,11] [21,1,13,3,7,8,10] 0 0)
noncomputable def l417 : Cert := (.leaf [2,15,4,16,5,19,20,0,11] [21,1,13,3,7,8,10] 0 0)
noncomputable def l424 : Cert := (.leaf [2,3,7,8,9,20] [21,0,12,4,16,5,19] 3 3)
noncomputable def l427 : Cert := (.leaf [2,15,4,16,6,7,20,0,11] [21,1,13,3,9,10] 0 0)
noncomputable def l436 : Cert := (.leaf [2,15,4,16,6,7,9,10,0,11] [21,1,13,3,20,8] 0 0)
noncomputable def l445 : Cert := (.leaf [2,15,4,16,6,7,9,20] [21,0,11,1,13,3] 2 1)
noncomputable def l448 : Cert := (.leaf [2,3,4,16,6,7,9,20] [21,0,11,1,14] 2 1)
noncomputable def l451 : Cert := (.leaf [2,15,4,16,6,7,9,20] [21,0,11,1,13,3] 4 1)
noncomputable def l454 : Cert := (.leaf [2,3,4,16,6,7,9,20] [21,0,11,1,14] 4 1)
noncomputable def l455 : Cert := (.leaf [2,15,4,16,6,7,9,20] [21,0,11,1,13,3,5,19] 4 1)
noncomputable def l458 : Cert := (.leaf [2,15,4,16,6,8,9,20] [21,0,11,1,13,3] 5 1)
noncomputable def l460 : Cert := (.leaf [2,15,4,16,6,8,9,20] [21,0,11,1,13,3,5,18,7] 5 1)
noncomputable def l461 : Cert := (.leaf [2,3,4,16,6,8,9,20] [21,0,11,1,14] 5 1)
noncomputable def l462 : Cert := (.leaf [2,15,4,16,6,8,9,20] [21,0,11,1,13,3,5,19] 5 1)
noncomputable def l465 : Cert := (.leaf [2,15,4,16,5,18,6,8] [21,1,13,3,20,10] 4 0)
noncomputable def l466 : Cert := (.leaf [2,15,4,16,6,7,8] [21,1,13,3,20,10] 5 0)
noncomputable def l473 : Cert := (.leaf [2,1,13] [21,0,12,6,8,10] 0 1)
noncomputable def l474 : Cert := (.leaf [2,3] [21,0,12,6,8,10] 0 1)
noncomputable def l475 : Cert := (.leaf [2,3,15] [21,0,12,6,8,10] 1 1)
noncomputable def l481 : Cert := (.leaf [2,3,5,18,7] [21,0,12,6,8,10] 0 1)
noncomputable def l482 : Cert := (.leaf [2,3,4,16,5,18,7] [21,0,12,6,8,10] 2 1)
noncomputable def l483 : Cert := (.leaf [2,3,5,18,7,15] [21,0,12,6,8,10] 1 1)
noncomputable def l484 : Cert := (.leaf [2,3,5,18,7,9] [21,0,12,6,8,10] 0 1)
noncomputable def l485 : Cert := (.leaf [2,3,4,16,5,18,7,9] [21,0,12,6,8,10] 2 1)
noncomputable def l486 : Cert := (.leaf [2,3,5,18,7,9,15] [21,0,12,6,8,10] 1 1)
noncomputable def l487 : Cert := (.leaf [2,15,1,13] [21,0,12,6,8,10] 0 1)
noncomputable def l488 : Cert := (.leaf [2,3,4,17,1,13] [21,0,12,6,8,10] 0 1)
noncomputable def l490 : Cert := (.leaf [2,3,5,19] [21,0,12,6,8,10] 0 1)
noncomputable def l491 : Cert := (.leaf [2,3,4,16,5,19] [21,0,12,6,8,10] 2 1)
noncomputable def l492 : Cert := (.leaf [2,3,5,19,15] [21,0,12,6,8,10] 1 1)
noncomputable def l493 : Cert := (.leaf [2,3,5,18,7,9,20] [21,0,12,6,8,10] 0 1)
noncomputable def l494 : Cert := (.leaf [2,3,4,16,5,18,7,9,20] [21,0,12,6,8,10] 2 1)
noncomputable def l495 : Cert := (.leaf [2,3,5,18,7,9,20,15] [21,0,12,6,8,10] 1 1)
noncomputable def l499 : Cert := (.leaf [2,6,8,10,0,11] [21,1,13,3,4,17] 0 0)
noncomputable def l500 : Cert := (.leaf [2,15,6,8,10,0,11] [21,1,13,3,4,17] 0 0)
noncomputable def l519 : Cert := (.leaf [2,3,5,18,7,20,0,11] [21,1,14,9,10] 0 0)
noncomputable def l521 : Cert := (.leaf [2,15,4,16,5,18,7,8,10,0,11] [21,1,13,3,9,20,6] 0 1)
noncomputable def l522 : Cert := (.leaf [2,15,4,16,5,18,7,8,10,0,11] [21,1,13,3,20,6] 0 1)
noncomputable def l527 : Cert := (.leaf [2,3,4,16,6,7] [21,1,14,9,10] 4 0)
noncomputable def l532 : Cert := (.leaf [2,15,4,16,6,8,9,0,11] [21,1,13,3,5,18,7,20,10] 0 0)
noncomputable def l534 : Cert := (.leaf [2,15,4,16,6,8,9] [21,1,13,3,5,18,7,20,10] 5 0)
noncomputable def l537 : Cert := (.leaf [2,1,13] [21,0,12,15,4,16,6,8,10] 0 1)
noncomputable def l540 : Cert := (.leaf [2,3] [21,0,12,15,4,16,6,8,10] 0 1)
noncomputable def l541 : Cert := (.leaf [2,3,5,18,6,1,13] [21,0,12,15,4] 0 0)
noncomputable def l543 : Cert := (.leaf [2,3,5,18,7] [21,0,12,15,4,16,6,8,10] 0 1)
noncomputable def l546 : Cert := (.leaf [2,3,5,18,6,1,13] [21,0,12,15,4,17] 0 0)
noncomputable def l547 : Cert := (.leaf [2,3,5,19] [21,0,12,15,4,16,6,8,10] 0 1)
noncomputable def l548 : Cert := (.leaf [2,3,5,18,7,9,20] [21,0,12,15,4,16,6,8,10] 0 1)
noncomputable def l550 : Cert := (.leaf [2,15,1,13] [21,0,4,16,6,8,10] 0 1)
noncomputable def l551 : Cert := (.leaf [2,15,1,13] [21,0,6,8,10] 0 1)
noncomputable def l552 : Cert := (.leaf [2,3,15] [21,1,14,5,18,6] 1 1)
noncomputable def l558 : Cert := (.leaf [2,3,7,9,20,6] [21,0,12,15,4,16,5,19] 2 4)
noncomputable def l559 : Cert := (.leaf [2,3,7,9,20,6] [21,0,12,15,4,16,5,19] 2 3)
noncomputable def l562 : Cert := (.leaf [2,3,15] [21,1,14,7,8,10] 1 0)
noncomputable def l563 : Cert := (.leaf [2,3,7,8,9,20] [21,0,12,15,4,16,5,19] 3 4)
noncomputable def l564 : Cert := (.leaf [2,3,7,8,9,20] [21,0,12,15,4,16,5,19] 3 3)
noncomputable def l567 : Cert := (.leaf [2,3,9,20,8] [21,0,12,15,4,16,6,7] 2 4)
noncomputable def l568 : Cert := (.leaf [2,3,9,20,8] [21,0,12,15,4,16,6,7] 2 6)
noncomputable def l569 : Cert := (.leaf [2,3,9,20,8] [21,0,12,15,4,16,6,7] 2 3)
noncomputable def l575 : Cert := (.leaf [2,3,15] [21,1,14,9,10] 1 0)
noncomputable def l576 : Cert := (.leaf [2,3,15] [21,0,1,14,20] 1 1)
noncomputable def l582 : Cert := (.leaf [2,3,20,8,1,13] [21,0,12,15,4,16,6,7,9,10] 0 1)
noncomputable def l583 : Cert := (.leaf [2,3,20,8] [21,0,12,15,4,16,6,7,9,10] 1 1)
noncomputable def l595 : Cert := (.leaf [2,3,5,18,7,9,20,15] [21,0,1,14] 1 1)
noncomputable def l596 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14,5,18,7,9,20,15] 0 1)
noncomputable def l597 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14,7,9,20,15] 0 1)
noncomputable def l598 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14,9,20,15] 0 1)
noncomputable def l599 : Cert := (.leaf [2,3,4,16,6,8,10,0,11] [21,1,14,20,15] 0 1)
noncomputable def l607 : Cert := (.leaf [2,3,4] [21,1,14,7,8,10] 1 0)
noncomputable def l608 : Cert := (.leaf [2,3,4] [21,1,14,9,10] 1 0)
noncomputable def l611 : Cert := (.leaf [2,3,15] [21,1,14,20,10] 1 0)
noncomputable def l617 : Cert := (.leaf [2,3,5,18,7,9,20,15] [21,0,11,1,14] 1 1)
noncomputable def l621 : Cert := (.leaf [2,3,4] [21,0,11,1,14] 1 1)
noncomputable def l622 : Cert := (.leaf [2,3,4] [21,1,14,20,10] 1 0)
noncomputable def l743 : Cert := (.leaf [2,15,4,17,8,10,0,11] [21,1,13,3,5,18,6] 0 0)
noncomputable def l744 : Cert := (.leaf [2,15,4,17,10,0,11] [21,1,13,3,5,18,6] 0 0)
noncomputable def l782 : Cert := (.leaf [2,3,5,18,7,8,1,13] [21,0,12,15,4,16,6] 0 0)
noncomputable def l840 : Cert := (.leaf [2,3,5,18,7,8,1,13] [21,0,12,4,16,6] 0 0)
noncomputable def l845 : Cert := (.leaf [2,3,5,18,7,8,10,1,13] [21,0,12,4,16,6] 0 0)
noncomputable def l846 : Cert := (.leaf [2,3,5,18,7,8,10] [21,0,12,4,16,6] 1 0)
noncomputable def l847 : Cert := (.leaf [2,3,5,18,7,8,10] [21,0,12,4,16,6] 2 0)
noncomputable def l848 : Cert := (.leaf [2,3,5,18,7,8,10] [21,0,12,4,16,6] 4 0)
noncomputable def l849 : Cert := (.leaf [2,3,5,18,7,9,10] [21,0,12,4,16,6] 5 0)
noncomputable def l850 : Cert := (.leaf [2,3,5,18,7,8,10,20] [21,0,12,4,16,6] 6 0)
noncomputable def l863 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,17,5,18,7,9,10] 0 1)
noncomputable def l955 : Cert := (.leaf [2,4,16,6,8,10,0,11] [21,1,13,3,15] 0 3)
noncomputable def l957 : Cert := (.leaf [2,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,15] 0 3)
noncomputable def l959 : Cert := (.leaf [2,4,16,6,8,10,0,11] [21,1,13,3,5,19,15] 0 3)
noncomputable def l976 : Cert := (.leaf [2,3,5,18,7,9,20] [21,0,12,8,10] 0 1)
noncomputable def l983 : Cert := (.leaf [2,3,5,18,7,9,20] [21,0,11,1,14] 0 1)
noncomputable def l997 : Cert := (.leaf [2,3] [21,1,14,5,18,6] 0 0)
noncomputable def l998 : Cert := (.leaf [2,3] [21,1,14,7,8,10] 0 0)
noncomputable def l999 : Cert := (.leaf [2,3] [21,1,14,9,10] 0 0)
noncomputable def l1000 : Cert := (.leaf [2,3] [21,1,14,20,10] 0 0)
noncomputable def l1010 : Cert := (.leaf [2,4,16,5,19] [21,1,13,3,7,8,10] 0 0)
noncomputable def l1016 : Cert := (.leaf [2,4,16,6,7] [21,1,13,3,9,10] 0 0)
noncomputable def l1017 : Cert := (.leaf [2,4,16,6,7] [21,1,13,3,9,10] 1 0)
noncomputable def l1018 : Cert := (.leaf [2,4,16,6,7] [21,1,13,3,9,10] 3 0)
noncomputable def l1072 : Cert := (.leaf [2,3,7,8,10,0,11] [21,1,14,5,18,6] 0 0)
noncomputable def l1073 : Cert := (.leaf [2,3,9,10,0,11] [21,1,14,5,18,6] 0 0)
noncomputable def l1074 : Cert := (.leaf [2,3,20,0,11] [21,1,14,5,18,6] 0 0)
noncomputable def l1229 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12] 0 1)
noncomputable def l1230 : Cert := (.leaf [2,15,4,16,6,8,1,13] [21,0,12,3,5,18,7,9,10] 0 1)
noncomputable def l1231 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,5,18,7,9,10] 0 1)
noncomputable def l1232 : Cert := (.leaf [2,3,5,18,7,8,1,13] [21,0,12,6] 0 0)
noncomputable def l1233 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,7,9,10] 0 1)
noncomputable def l1234 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,9,10] 0 1)
noncomputable def l1235 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,10] 0 1)
noncomputable def l1236 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,11,12] 0 2)
noncomputable def l1237 : Cert := (.leaf [2,15,4,16,6,8,1,14] [21,0,12,13,3,5,18,7,9,10] 0 1)
noncomputable def l1238 : Cert := (.leaf [2,15,4,16,6,8,1,13] [21,0,12,14,3,5,18,7,9,10] 0 1)
noncomputable def l1239 : Cert := (.leaf [2,3,4,17,6,8,1,13] [21,0,12,16,5,18,7,9,10] 0 1)
noncomputable def l1240 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,18,7,9,10] 0 1)
noncomputable def l1241 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,19,7,9,10] 0 1)
noncomputable def l1242 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12,20] 0 1)
noncomputable def l1243 : Cert := (.leaf [2,3,4,16,6,8,1,13] [21,0,12] 0 0)
noncomputable def l1255 : Cert := (.leaf [2,3,5,18,7] [21,0,12,8,10] 0 1)
noncomputable def l1257 : Cert := (.leaf [2,3,4,16,6,7] [21,0,12,8,10] 4 1)
noncomputable def l1258 : Cert := (.leaf [2,3,5,18,7,15] [21,0,12,8,10] 1 1)
noncomputable def l1259 : Cert := (.leaf [2,3,5,18,7,9] [21,0,12,8,10] 0 1)
noncomputable def l1261 : Cert := (.leaf [2,3,4,16,6,7,9] [21,0,12,8,10] 4 1)
noncomputable def l1262 : Cert := (.leaf [2,3,5,18,7,9,15] [21,0,12,8,10] 1 1)
noncomputable def l1267 : Cert := (.leaf [2,3,4,16,6,7,9,20] [21,0,12,8,10] 4 1)
noncomputable def l1268 : Cert := (.leaf [2,3,5,18,7,9,20,15] [21,0,12,8,10] 1 1)
noncomputable def l1305 : Cert := (.leaf [2,3,4,16,6,8] [21,0,11,1,14] 1 1)
noncomputable def l1306 : Cert := (.leaf [2,3,4,16,6,8] [21,1,14,7,9,10] 1 0)
noncomputable def l1307 : Cert := (.leaf [2,3,4,16,6,8] [21,1,14,9,10] 1 0)
noncomputable def l1308 : Cert := (.leaf [2,3,4,16,6,8] [21,1,14,20,10] 1 0)
noncomputable def l1341 : Cert := (.leaf [2,3,5,18,6,8] [21,0,11,1,14] 2 1)
noncomputable def l1342 : Cert := (.leaf [2,3,5,18,6,8] [21,1,14,7,9,10] 2 0)
noncomputable def l1343 : Cert := (.leaf [2,3,5,18,6,8] [21,1,14,9,10] 2 0)
noncomputable def l1344 : Cert := (.leaf [2,3,5,18,6,8] [21,1,14,20,10] 2 0)
noncomputable def l1348 : Cert := (.leaf [2,3,15] [21,1,14,5,18,6] 1 0)
noncomputable def l1382 : Cert := (.leaf [2,3,5,18,7,8] [21,0,11,1,14] 4 1)
noncomputable def l1383 : Cert := (.leaf [2,3,5,18,7,8] [21,1,14,9,10] 4 0)
noncomputable def l1384 : Cert := (.leaf [2,3,5,18,7,8] [21,1,14,20,10] 4 0)
noncomputable def l1385 : Cert := (.leaf [2,15,4,16,6,7,8] [21,0,11,1,13,3,5,19] 5 1)
noncomputable def l1386 : Cert := (.leaf [2,15,4,16,6,7,8] [21,1,13,3,5,19,9,10] 5 0)
noncomputable def l1387 : Cert := (.leaf [2,15,4,16,6,7,8] [21,1,13,3,5,19,20,10] 5 0)
noncomputable def l1399 : Cert := (.leaf [2,3,5,19] [21,1,14,7,8] 0 3)
noncomputable def l1401 : Cert := (.leaf [2,3,5,19,15] [21,1,14,7,8] 1 3)
noncomputable def l1425 : Cert := (.leaf [2,3,0,11] [21,1,14,5,18,6] 0 0)
noncomputable def l1433 : Cert := (.leaf [2,3,5,19,0,11] [21,1,14,7,8] 0 0)
noncomputable def l1434 : Cert := (.leaf [2,3,5,19] [21,1,14,7,8] 0 0)
noncomputable def l1436 : Cert := (.leaf [2,3,5,19,9,10,0,11] [21,1,14,7,8] 0 0)
noncomputable def l1437 : Cert := (.leaf [2,3,5,19,15] [21,1,14,7,8] 1 0)
noncomputable def l1438 : Cert := (.leaf [2,3,5,19,20,0,11] [21,1,14,7,8] 0 0)
noncomputable def l1445 : Cert := (.leaf [2,3,5,18,7,0,11] [21,1,14,9,10] 0 0)
noncomputable def l1446 : Cert := (.leaf [2,3,5,18,7] [21,1,14,9,10] 0 0)
noncomputable def l1448 : Cert := (.leaf [2,3,5,18,7,15] [21,1,14,9,10] 1 0)
noncomputable def l1470 : Cert := (.leaf [2,3,5,18,7,9,0,11] [21,1,14,20,10] 0 0)
noncomputable def l1471 : Cert := (.leaf [2,3,5,18,7,9] [21,1,14,20,10] 0 0)
noncomputable def l1473 : Cert := (.leaf [2,3,4,16,6,7,9] [21,1,14,20,10] 4 0)
noncomputable def l1474 : Cert := (.leaf [2,3,4,16,6,8,9] [21,1,14,20,10] 5 0)
noncomputable def l1475 : Cert := (.leaf [2,3,5,18,7,9,15] [21,1,14,20,10] 1 0)
noncomputable def l1495 : Cert := (.leaf [2,3,4,16,5,19] [21,1,14,7,8] 2 3)
noncomputable def l1501 : Cert := (.leaf [2,3,4,16,5,19] [21,1,14,7,8] 2 0)
noncomputable def d49 : Cert := (.split 3 0 (.leaf [2,4,16,6,7,9,20] [21,0,1,13,3] 1 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d65 : Cert := (.split 14 0 (.leaf [2,4,16,6,7,9,20] [21,0,1,14] 1 1) (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d49 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d90 : Cert := (.split 19 0 (.leaf [2,4,16,6,7,9,20] [21,0,1,13,3,5,19] 3 1) (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d105 : Cert := (.split 3 0 (.leaf [2,4,16,6,7,9,20] [21,0,1,13,3] 3 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d90 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d130 : Cert := (.split 19 0 (.leaf [2,4,16,6,8,9,20] [21,0,1,13,3,5,19] 4 1) (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d151 : Cert := (.split 7 0 (.leaf [2,4,16,6,8,9,20] [21,0,1,13,3,5,18,7] 4 1) (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l323 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d181 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 (.leaf [2,4,16,5,18,6,8] [21,0,1,13,3,20] 3 1) (.split 8 6 l91 (.split 8 7 (.leaf [2,4,16,6,7,8] [21,0,1,13,3,20] 4 1) (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l342 (.dead 8))))))))))))))))))))
noncomputable def d183 : Cert := (.split 3 0 (.leaf [2,4,16,6,8,9,20] [21,0,1,13,3] 4 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d130 (.split 3 8 l27 (.split 3 9 d151 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d181 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d195 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d65 (.split 20 5 l185 (.split 20 6 d105 (.split 20 7 l186 (.split 20 8 d183 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d221 : Cert := (.split 3 0 l354 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d237 : Cert := (.split 14 0 l357 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d221 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d262 : Cert := (.split 19 0 l365 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d277 : Cert := (.split 3 0 l361 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d262 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d302 : Cert := (.split 19 0 l372 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d323 : Cert := (.split 7 0 l370 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l323 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d353 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l376 (.split 8 6 l91 (.split 8 7 l377 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l342 (.dead 8))))))))))))))))))))
noncomputable def d355 : Cert := (.split 3 0 l368 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d302 (.split 3 8 l27 (.split 3 9 d323 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d353 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d367 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d237 (.split 20 5 l185 (.split 20 6 d277 (.split 20 7 l186 (.split 20 8 d355 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d394 : Cert := (.split 3 0 l354 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d410 : Cert := (.split 14 0 l357 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d394 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d435 : Cert := (.split 19 0 l365 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d450 : Cert := (.split 3 0 l361 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d435 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d475 : Cert := (.split 19 0 l372 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d496 : Cert := (.split 7 0 l370 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l323 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d526 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l376 (.split 8 6 l91 (.split 8 7 l377 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l342 (.dead 8))))))))))))))))))))
noncomputable def d528 : Cert := (.split 3 0 l368 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d475 (.split 3 8 l27 (.split 3 9 d496 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d526 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d540 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d410 (.split 20 5 l185 (.split 20 6 d450 (.split 20 7 l186 (.split 20 8 d528 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d556 : Cert := (.split 0 1 d195 (.split 0 2 d367 (.split 0 3 l206 (.split 0 4 d540 (.split 0 5 l207 (.split 0 6 l271 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 l270 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d593 : Cert := (.split 3 0 l354 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d609 : Cert := (.split 14 0 l357 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d593 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d634 : Cert := (.split 19 0 l365 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d649 : Cert := (.split 3 0 l361 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d634 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d674 : Cert := (.split 19 0 l372 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l309 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l310 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d695 : Cert := (.split 7 0 l370 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l323 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d725 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l376 (.split 8 6 l91 (.split 8 7 l377 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l342 (.dead 8))))))))))))))))))))
noncomputable def d727 : Cert := (.split 3 0 l368 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d674 (.split 3 8 l27 (.split 3 9 d695 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d725 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d739 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d609 (.split 20 5 l185 (.split 20 6 d649 (.split 20 7 l186 (.split 20 8 d727 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d755 : Cert := (.split 0 1 l384 (.split 0 2 l385 (.split 0 3 l206 (.split 0 4 d739 (.split 0 5 l207 (.split 0 6 l271 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 l270 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d765 : Cert := (.split 21 2 d556 (.split 21 3 l244 (.split 21 4 l197 (.split 21 5 l245 (.split 21 6 l198 (.split 21 7 l246 (.split 21 8 l199 (.split 21 9 l247 (.split 21 10 l200 (.split 21 11 d755 (.split 21 12 l269 (.split 21 13 l248 (.split 21 14 l249 (.split 21 15 l201 (.split 21 16 l202 (.split 21 17 l203 (.split 21 18 l204 (.split 21 19 l205 (.split 21 20 l250 (.dead 21))))))))))))))))))))
noncomputable def d786 : Cert := (.split 14 0 l392 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l393 (.split 14 6 l130 (.split 14 7 l394 (.split 14 8 l131 (.split 14 9 l395 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l396 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d802 : Cert := (.split 17 0 l156 (.split 17 1 d765 (.split 17 2 l157 (.split 17 3 d786 (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l242 (.split 17 9 l160 (.split 17 10 l243 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 l264 (.dead 17))))))))))))))))))))
noncomputable def d844 : Cert := (.split 3 0 (.leaf [2,15,4,16,6,7,9,20] [21,0,1,13,3] 2 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d860 : Cert := (.split 14 0 (.leaf [2,3,4,16,6,7,9,20] [21,0,1,14] 2 1) (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d844 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d885 : Cert := (.split 19 0 (.leaf [2,15,4,16,6,7,9,20] [21,0,1,13,3,5,19] 4 1) (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l415 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d900 : Cert := (.split 3 0 (.leaf [2,15,4,16,6,7,9,20] [21,0,1,13,3] 4 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d885 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d925 : Cert := (.split 19 0 (.leaf [2,15,4,16,6,8,9,20] [21,0,1,13,3,5,19] 5 1) (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l424 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d946 : Cert := (.split 7 0 (.leaf [2,15,4,16,6,8,9,20] [21,0,1,13,3,5,18,7] 5 1) (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d976 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 (.leaf [2,15,4,16,5,18,6,8] [21,0,1,13,3,20] 4 1) (.split 8 6 l91 (.split 8 7 (.leaf [2,15,4,16,6,7,8] [21,0,1,13,3,20] 5 1) (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d978 : Cert := (.split 3 0 (.leaf [2,15,4,16,6,8,9,20] [21,0,1,13,3] 5 1) (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d925 (.split 3 8 l27 (.split 3 9 d946 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d976 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d990 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d860 (.split 20 5 l185 (.split 20 6 d900 (.split 20 7 l186 (.split 20 8 d978 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1016 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1032 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d1016 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d1057 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l415 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1072 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1057 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1097 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l424 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1118 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d1148 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d1150 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1097 (.split 3 8 l27 (.split 3 9 d1118 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d1148 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1162 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d1032 (.split 20 5 l185 (.split 20 6 d1072 (.split 20 7 l186 (.split 20 8 d1150 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1189 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1205 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d1189 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d1230 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l415 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1245 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1230 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1270 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l424 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1291 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d1321 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d1323 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1270 (.split 3 8 l27 (.split 3 9 d1291 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d1321 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1335 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d1205 (.split 20 5 l185 (.split 20 6 d1245 (.split 20 7 l186 (.split 20 8 d1323 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1351 : Cert := (.split 0 1 d990 (.split 0 2 d1162 (.split 0 3 l206 (.split 0 4 d1335 (.split 0 5 l207 (.split 0 6 l397 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 l270 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d1388 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1404 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d1388 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d1429 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l415 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1444 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1429 (.split 3 8 l27 (.split 3 9 l294 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l295 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1469 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l265 (.split 19 3 l171 (.split 19 4 l424 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l266 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1490 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l258 (.split 7 3 l76 (.split 7 4 l321 (.split 7 5 l77 (.split 7 6 l322 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l259 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d1520 : Cert := (.split 8 0 l88 (.split 8 1 l338 (.split 8 2 l89 (.split 8 3 l339 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d1522 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l253 (.split 3 6 l26 (.split 3 7 d1469 (.split 3 8 l27 (.split 3 9 d1490 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l254 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d1520 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1534 : Cert := (.split 20 1 l183 (.split 20 2 l267 (.split 20 3 l184 (.split 20 4 d1404 (.split 20 5 l185 (.split 20 6 d1444 (.split 20 7 l186 (.split 20 8 d1522 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1550 : Cert := (.split 0 1 l384 (.split 0 2 l385 (.split 0 3 l206 (.split 0 4 d1534 (.split 0 5 l207 (.split 0 6 l397 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 l270 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d1560 : Cert := (.split 21 2 d1351 (.split 21 3 l244 (.split 21 4 l197 (.split 21 5 l245 (.split 21 6 l198 (.split 21 7 l246 (.split 21 8 l199 (.split 21 9 l247 (.split 21 10 l200 (.split 21 11 d1550 (.split 21 12 l269 (.split 21 13 l248 (.split 21 14 l249 (.split 21 15 l201 (.split 21 16 l202 (.split 21 17 l203 (.split 21 18 l204 (.split 21 19 l205 (.split 21 20 l250 (.dead 21))))))))))))))))))))
noncomputable def d1581 : Cert := (.split 14 0 l392 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l393 (.split 14 6 l130 (.split 14 7 l394 (.split 14 8 l131 (.split 14 9 l395 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l396 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d1597 : Cert := (.split 17 0 l156 (.split 17 1 d1560 (.split 17 2 l157 (.split 17 3 d1581 (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l242 (.split 17 9 l160 (.split 17 10 l243 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 l264 (.dead 17))))))))))))))))))))
noncomputable def d1598 : Cert := (.split 2 0 l12 (.split 2 1 l251 (.split 2 4 d802 (.split 2 5 l13 (.split 2 6 (.leaf [2,6,1,13] [21,0,12,4,16,5,18,7,8,10] 0 1) (.split 2 7 l14 (.split 2 8 l220 (.split 2 9 l15 (.split 2 10 l221 (.split 2 11 l16 (.split 2 12 l17 (.split 2 13 l18 (.split 2 14 l19 (.split 2 16 l20 (.split 2 17 l21 (.split 2 18 l22 (.split 2 19 l23 (.split 2 20 l24 (.split 2 21 d1597 (.dead 2))))))))))))))))))))
noncomputable def d1599 : Cert := (.split 15 0 l142 (.split 15 1 l262 (.split 15 2 l143 (.split 15 5 l144 (.split 15 6 (.leaf [2,15,6,1,13] [21,0,12,4,16,5,18,7,8,10] 0 1) (.split 15 7 l145 (.split 15 8 l240 (.split 15 9 l146 (.split 15 10 l241 (.split 15 11 l147 (.split 15 12 l148 (.split 15 13 l149 (.split 15 14 l150 (.split 15 16 l151 (.split 15 17 l152 (.split 15 18 l153 (.split 15 19 l154 (.split 15 20 l155 (.split 15 21 d1598 (.dead 15))))))))))))))))))))
noncomputable def d1667 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l490 (.split 19 3 l171 (.split 19 4 l491 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l492 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1682 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l474 (.split 3 6 l26 (.split 3 7 d1667 (.split 3 8 l27 (.split 3 9 (.leaf [2,4,16,5,18,7,8,10,0,11] [21,1,13,3,9,20,6] 0 1) (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l475 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 (.leaf [2,4,16,5,18,7,8,10,0,11] [21,1,13,3,20,6] 0 1) (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1709 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l490 (.split 19 3 l171 (.split 19 4 l491 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 (.leaf [2,4,16,6,7] [21,1,13,3,5,19,9,10] 3 0) (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l492 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 (.leaf [2,4,16,6,7] [21,1,13,3,5,19,20,10] 3 0) (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1739 : Cert := (.split 9 0 (.leaf [2,4,16,6,8,9,0,11] [21,1,13,3,5,18,7,20,10] 0 0) (.split 9 1 l102 (.split 9 2 l484 (.split 9 3 l103 (.split 9 4 l485 (.split 9 5 l104 (.split 9 6 (.leaf [2,4,16,6,8,9] [21,1,13,3,5,18,7,20,10] 3 0) (.split 9 7 l105 (.split 9 8 (.leaf [2,4,16,6,8,9] [21,1,13,3,5,18,7,20,10] 4 0) (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l486 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d1741 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l481 (.split 7 3 l76 (.split 7 4 l482 (.split 7 5 l77 (.split 7 6 d1709 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l483 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 d1739 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d1753 : Cert := (.split 20 1 l183 (.split 20 2 l493 (.split 20 3 l184 (.split 20 4 l494 (.split 20 5 l185 (.split 20 6 d1682 (.split 20 7 l186 (.split 20 8 d1741 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l495 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1797 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l490 (.split 19 3 l171 (.split 19 4 l491 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l492 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1812 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l474 (.split 3 6 l26 (.split 3 7 d1797 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l475 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1839 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l490 (.split 19 3 l171 (.split 19 4 l491 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 (.leaf [2,15,4,16,6,7] [21,1,13,3,5,19,9,10] 4 0) (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l492 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 (.leaf [2,15,4,16,6,7] [21,1,13,3,5,19,20,10] 4 0) (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d1869 : Cert := (.split 9 0 l532 (.split 9 1 l102 (.split 9 2 l484 (.split 9 3 l103 (.split 9 4 l485 (.split 9 5 l104 (.split 9 6 (.leaf [2,15,4,16,6,8,9] [21,1,13,3,5,18,7,20,10] 4 0) (.split 9 7 l105 (.split 9 8 l534 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l486 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d1871 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l481 (.split 7 3 l76 (.split 7 4 l482 (.split 7 5 l77 (.split 7 6 d1839 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l483 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 d1869 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d1883 : Cert := (.split 20 1 l183 (.split 20 2 l493 (.split 20 3 l184 (.split 20 4 l494 (.split 20 5 l185 (.split 20 6 d1812 (.split 20 7 l186 (.split 20 8 d1871 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l495 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d1884 : Cert := (.split 2 0 l12 (.split 2 1 l473 (.split 2 4 d1753 (.split 2 5 l13 (.split 2 6 l499 (.split 2 7 l14 (.split 2 8 l220 (.split 2 9 l15 (.split 2 10 l221 (.split 2 11 l16 (.split 2 12 l17 (.split 2 13 l18 (.split 2 14 l19 (.split 2 16 l20 (.split 2 17 l21 (.split 2 18 l22 (.split 2 19 l23 (.split 2 20 l24 (.split 2 21 d1883 (.dead 2))))))))))))))))))))
noncomputable def d1885 : Cert := (.split 15 0 l142 (.split 15 1 l487 (.split 15 2 l143 (.split 15 5 l144 (.split 15 6 l500 (.split 15 7 l145 (.split 15 8 l240 (.split 15 9 l146 (.split 15 10 l241 (.split 15 11 l147 (.split 15 12 l148 (.split 15 13 l149 (.split 15 14 l150 (.split 15 16 l151 (.split 15 17 l152 (.split 15 18 l153 (.split 15 19 l154 (.split 15 20 l155 (.split 15 21 d1884 (.dead 15))))))))))))))))))))
noncomputable def d1886 : Cert := (.split 17 0 l156 (.split 17 1 l488 (.split 17 2 l157 (.split 17 3 (.leaf [2,3,4,17] [21,0,12,6,8,10] 1 1) (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l242 (.split 17 9 l160 (.split 17 10 l243 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 d1885 (.dead 17))))))))))))))))))))
noncomputable def d1940 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d1956 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d1940 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d1981 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2008 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 (.leaf [2,3,5,18,7,8,10,0,11] [21,1,14,9,20,6] 0 1) (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l300 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2015 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d1981 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2008 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2040 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2061 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d2086 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l576 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2110 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d2112 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2040 (.split 3 8 l27 (.split 3 9 d2061 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2086 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d2110 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2137 : Cert := (.split 14 0 l595 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2143 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d1956 (.split 20 5 l185 (.split 20 6 d2015 (.split 20 7 l186 (.split 20 8 d2112 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d2137 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d2164 : Cert := (.split 14 0 (.leaf [2,3,4] [21,0,1,14] 1 1) (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l287 (.split 14 6 l130 (.split 14 7 l607 (.split 14 8 l131 (.split 14 9 l608 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 (.leaf [2,3,4] [21,0,1,14,20] 1 1) (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2190 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2206 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d2190 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2231 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2258 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l576 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2265 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2231 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2258 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2290 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2311 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d2336 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l576 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2360 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d2362 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2290 (.split 3 8 l27 (.split 3 9 d2311 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2336 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d2360 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2387 : Cert := (.split 14 0 l595 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2393 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d2206 (.split 20 5 l185 (.split 20 6 d2265 (.split 20 7 l186 (.split 20 8 d2362 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d2387 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d2419 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2435 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d2419 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2460 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2487 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l576 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2494 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2460 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2487 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2519 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2540 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d2565 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l576 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2589 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d2591 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2519 (.split 3 8 l27 (.split 3 9 d2540 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2565 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d2589 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2616 : Cert := (.split 14 0 l595 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2622 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d2435 (.split 20 5 l185 (.split 20 6 d2494 (.split 20 7 l186 (.split 20 8 d2591 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d2616 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d2636 : Cert := (.split 4 0 l38 (.split 4 1 d2143 (.split 4 2 l39 (.split 4 3 d2164 (.split 4 5 d2393 (.split 4 6 d2622 (.split 4 7 l40 (.split 4 8 l222 (.split 4 9 l41 (.split 4 10 l223 (.split 4 11 l42 (.split 4 12 l43 (.split 4 13 l44 (.split 4 14 l45 (.split 4 15 l46 (.split 4 18 l47 (.split 4 19 l48 (.split 4 20 l49 (.split 4 21 l541 (.dead 4))))))))))))))))))))
noncomputable def d2663 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2679 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d2663 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2704 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2731 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l300 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2738 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2704 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2731 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2763 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2784 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d2809 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2833 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d2835 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2763 (.split 3 8 l27 (.split 3 9 d2784 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2809 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d2833 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2860 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2866 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d2679 (.split 20 5 l185 (.split 20 6 d2738 (.split 20 7 l186 (.split 20 8 d2835 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d2860 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d2887 : Cert := (.split 14 0 l621 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l287 (.split 14 6 l130 (.split 14 7 l607 (.split 14 8 l131 (.split 14 9 l608 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l622 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2913 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d2929 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d2913 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2954 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d2981 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d2988 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d2954 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d2981 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3013 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3034 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d3059 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3083 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d3085 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3013 (.split 3 8 l27 (.split 3 9 d3034 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3059 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d3083 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3110 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3116 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d2929 (.split 20 5 l185 (.split 20 6 d2988 (.split 20 7 l186 (.split 20 8 d3085 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d3110 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d3142 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3158 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d3142 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3183 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3210 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3217 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3183 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3210 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3242 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3263 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d3288 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3312 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d3314 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3242 (.split 3 8 l27 (.split 3 9 d3263 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3288 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d3312 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3339 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3345 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d3158 (.split 20 5 l185 (.split 20 6 d3217 (.split 20 7 l186 (.split 20 8 d3314 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d3339 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d3359 : Cert := (.split 4 0 l38 (.split 4 1 d2866 (.split 4 2 l39 (.split 4 3 d2887 (.split 4 5 d3116 (.split 4 6 d3345 (.split 4 7 l40 (.split 4 8 l222 (.split 4 9 l41 (.split 4 10 l223 (.split 4 11 l42 (.split 4 12 l43 (.split 4 13 l44 (.split 4 14 l45 (.split 4 15 l46 (.split 4 18 l47 (.split 4 19 l48 (.split 4 20 l49 (.split 4 21 l541 (.dead 4))))))))))))))))))))
noncomputable def d3396 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3412 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d3396 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3437 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3464 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3471 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3437 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3464 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3496 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3517 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d3542 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3566 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d3568 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3496 (.split 3 8 l27 (.split 3 9 d3517 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3542 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d3566 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3593 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3599 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d3412 (.split 20 5 l185 (.split 20 6 d3471 (.split 20 7 l186 (.split 20 8 d3568 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d3593 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d3620 : Cert := (.split 14 0 l621 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l287 (.split 14 6 l130 (.split 14 7 l607 (.split 14 8 l131 (.split 14 9 l608 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l622 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3646 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3662 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d3646 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3687 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3714 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3721 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3687 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3714 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3746 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3767 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d3792 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3816 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d3818 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3746 (.split 3 8 l27 (.split 3 9 d3767 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3792 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d3816 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3843 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3849 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d3662 (.split 20 5 l185 (.split 20 6 d3721 (.split 20 7 l186 (.split 20 8 d3818 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d3843 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d3875 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3891 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d3875 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3916 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3943 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d3950 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3916 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d3943 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d3975 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d3996 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d4021 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4045 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d4047 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d3975 (.split 3 8 l27 (.split 3 9 d3996 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4021 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d4045 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4072 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4078 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d3891 (.split 20 5 l185 (.split 20 6 d3950 (.split 20 7 l186 (.split 20 8 d4047 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d4072 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d4092 : Cert := (.split 4 0 l38 (.split 4 1 d3599 (.split 4 2 l39 (.split 4 3 d3620 (.split 4 5 d3849 (.split 4 6 d4078 (.split 4 7 l40 (.split 4 8 l222 (.split 4 9 l41 (.split 4 10 l223 (.split 4 11 l42 (.split 4 12 l43 (.split 4 13 l44 (.split 4 14 l45 (.split 4 15 l46 (.split 4 18 l47 (.split 4 19 l48 (.split 4 20 l49 (.split 4 21 l541 (.dead 4))))))))))))))))))))
noncomputable def d4099 : Cert := (.split 0 1 d2636 (.split 0 2 d3359 (.split 0 3 l206 (.split 0 4 l550 (.split 0 5 l207 (.split 0 6 l551 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 d4092 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d4146 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4162 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d4146 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4187 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4214 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4221 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4187 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4214 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4246 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4267 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d4292 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4316 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d4318 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4246 (.split 3 8 l27 (.split 3 9 d4267 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4292 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d4316 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4343 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4349 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d4162 (.split 20 5 l185 (.split 20 6 d4221 (.split 20 7 l186 (.split 20 8 d4318 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d4343 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d4370 : Cert := (.split 14 0 l621 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l287 (.split 14 6 l130 (.split 14 7 l607 (.split 14 8 l131 (.split 14 9 l608 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l622 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4396 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4412 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d4396 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4437 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4464 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4471 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4437 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4464 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4496 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4517 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d4542 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4566 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d4568 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4496 (.split 3 8 l27 (.split 3 9 d4517 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4542 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d4566 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4593 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4599 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d4412 (.split 20 5 l185 (.split 20 6 d4471 (.split 20 7 l186 (.split 20 8 d4568 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d4593 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d4625 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 l284 (.split 3 8 l27 (.split 3 9 l285 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l552 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l286 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4641 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d4625 (.split 14 6 l130 (.split 14 7 l280 (.split 14 8 l131 (.split 14 9 l281 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l282 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4666 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l558 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l559 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4693 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4700 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4666 (.split 3 8 l27 (.split 3 9 l521 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4693 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l522 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4725 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l547 (.split 19 3 l171 (.split 19 4 l563 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l564 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d4746 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l543 (.split 7 3 l76 (.split 7 4 l567 (.split 7 5 l77 (.split 7 6 l568 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l569 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d4771 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l552 (.split 14 6 l130 (.split 14 7 l562 (.split 14 8 l131 (.split 14 9 l575 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l611 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4795 : Cert := (.split 8 0 l88 (.split 8 1 l582 (.split 8 2 l89 (.split 8 3 l583 (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d4797 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 l540 (.split 3 6 l26 (.split 3 7 d4725 (.split 3 8 l27 (.split 3 9 d4746 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 d4771 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d4795 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d4822 : Cert := (.split 14 0 l617 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l596 (.split 14 6 l130 (.split 14 7 l597 (.split 14 8 l131 (.split 14 9 l598 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l599 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4828 : Cert := (.split 20 1 l183 (.split 20 2 l548 (.split 20 3 l184 (.split 20 4 d4641 (.split 20 5 l185 (.split 20 6 d4700 (.split 20 7 l186 (.split 20 8 d4797 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 d4822 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d4842 : Cert := (.split 4 0 l38 (.split 4 1 d4349 (.split 4 2 l39 (.split 4 3 d4370 (.split 4 5 d4599 (.split 4 6 d4828 (.split 4 7 l40 (.split 4 8 l222 (.split 4 9 l41 (.split 4 10 l223 (.split 4 11 l42 (.split 4 12 l43 (.split 4 13 l44 (.split 4 14 l45 (.split 4 15 l46 (.split 4 18 l47 (.split 4 19 l48 (.split 4 20 l49 (.split 4 21 l541 (.dead 4))))))))))))))))))))
noncomputable def d4849 : Cert := (.split 0 1 (.leaf [2,3,5,18,7,9,20,0,1,13] [21,11,12,15,4,16,6,8,10] 0 0) (.split 0 2 (.leaf [2,3,5,18,7,9,20,0] [21,11,12,15,4,16,6,8,10] 0 0) (.split 0 3 l206 (.split 0 4 l550 (.split 0 5 l207 (.split 0 6 l551 (.split 0 7 l208 (.split 0 8 l209 (.split 0 9 l210 (.split 0 10 l211 (.split 0 13 l212 (.split 0 14 l213 (.split 0 15 d4842 (.split 0 16 l214 (.split 0 17 l215 (.split 0 18 l216 (.split 0 19 l217 (.split 0 20 l218 (.split 0 21 l219 (.dead 0))))))))))))))))))))
noncomputable def d4859 : Cert := (.split 21 2 d4099 (.split 21 3 l244 (.split 21 4 l197 (.split 21 5 l245 (.split 21 6 l198 (.split 21 7 l246 (.split 21 8 l199 (.split 21 9 l247 (.split 21 10 l200 (.split 21 11 d4849 (.split 21 12 (.leaf [2,3,5,18,7,9,20,0,11] [21,12,15,4,16,6,8,10] 0 0) (.split 21 13 l248 (.split 21 14 l249 (.split 21 15 l201 (.split 21 16 l202 (.split 21 17 l203 (.split 21 18 l204 (.split 21 19 l205 (.split 21 20 l250 (.dead 21))))))))))))))))))))
noncomputable def d4880 : Cert := (.split 14 0 l392 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l393 (.split 14 6 l130 (.split 14 7 l394 (.split 14 8 l131 (.split 14 9 l395 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l396 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4896 : Cert := (.split 17 0 l156 (.split 17 1 d4859 (.split 17 2 l157 (.split 17 3 d4880 (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l242 (.split 17 9 l160 (.split 17 10 l243 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 l546 (.dead 17))))))))))))))))))))
noncomputable def d4918 : Cert := (.split 17 0 l156 (.split 17 1 (.leaf [2,3,4,17,1,13] [21,0,12,15,6,8,10] 0 1) (.split 17 2 l157 (.split 17 3 (.leaf [2,3,4,17] [21,0,12,15,6,8,10] 1 1) (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l242 (.split 17 9 l160 (.split 17 10 l243 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 l546 (.dead 17))))))))))))))))))))
noncomputable def d4933 : Cert := (.split 15 0 l142 (.split 15 1 d4896 (.split 15 2 l143 (.split 15 5 l144 (.split 15 6 d4918 (.split 15 7 l145 (.split 15 8 l240 (.split 15 9 l146 (.split 15 10 l241 (.split 15 11 l147 (.split 15 12 l148 (.split 15 13 l149 (.split 15 14 l150 (.split 15 16 l151 (.split 15 17 l152 (.split 15 18 l153 (.split 15 19 l154 (.split 15 20 l155 (.split 15 21 (.leaf [2,3,4,16,6,1,13] [21,0,12,15] 0 0) (.dead 15))))))))))))))))))))
noncomputable def d4934 : Cert := (.split 2 0 l12 (.split 2 1 l537 (.split 2 4 (.leaf [2,4,16,6,1,13] [21,0,12,15,3,5,18,7,8,10] 0 1) (.split 2 5 l13 (.split 2 6 (.leaf [2,6,1,13] [21,0,12,15,3,5,18,7,8,10] 0 1) (.split 2 7 l14 (.split 2 8 l220 (.split 2 9 l15 (.split 2 10 l221 (.split 2 11 l16 (.split 2 12 l17 (.split 2 13 l18 (.split 2 14 l19 (.split 2 16 l20 (.split 2 17 l21 (.split 2 18 l22 (.split 2 19 l23 (.split 2 20 l24 (.split 2 21 d4933 (.dead 2))))))))))))))))))))
noncomputable def d4941 : Cert := (.split 12 0 (.leaf [2,3,4,16,6,1,13] [21,0,12] 0 1) (.split 12 3 (.leaf [2,15,4,16,6,1,13] [21,0,12,3,5,18,7,8,10] 0 1) (.split 12 4 d1599 (.split 12 5 (.leaf [2,3,4,16,6,1,13] [21,0,12,5,18,7,8,10] 0 1) (.split 12 6 d1886 (.split 12 7 (.leaf [2,3,4,16,6,1,13] [21,0,12,7,8,10] 0 1) (.split 12 8 (.leaf [2,3,4,16,6,1,13] [21,0,12,8,10] 0 1) (.split 12 9 (.leaf [2,3,4,16,6,1,13] [21,0,12,9,10] 0 1) (.split 12 10 (.leaf [2,3,4,16,6,1,13] [21,0,12,10] 0 1) (.split 12 11 (.leaf [2,3,4,16,6,1,13] [21,0,11,12] 0 2) (.split 12 13 (.leaf [2,15,4,16,6,1,14] [21,0,12,13,3,5,18,7,8,10] 0 1) (.split 12 14 (.leaf [2,15,4,16,6,1,13] [21,0,12,14,3,5,18,7,8,10] 0 1) (.split 12 15 d4934 (.split 12 16 (.leaf [2,3,4,17,6,1,13] [21,0,12,16,5,18,7,8,10] 0 1) (.split 12 17 (.leaf [2,3,4,16,6,1,13] [21,0,12,17,5,18,7,8,10] 0 1) (.split 12 18 (.leaf [2,3,4,16,6,1,13] [21,0,12,18,7,8,10] 0 1) (.split 12 19 (.leaf [2,3,4,16,6,1,13] [21,0,12,19,7,8,10] 0 1) (.split 12 20 (.leaf [2,3,4,16,6,1,13] [21,0,12,20] 0 1) (.split 12 21 (.leaf [2,3,4,16,6,1,13] [21,0,12] 0 0) (.dead 12))))))))))))))))))))
noncomputable def d4962 : Cert := (.split 14 0 (.leaf [2,3,4,16,6] [21,0,11,1,14] 1 1) (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 (.leaf [2,3,4,16,6] [21,1,14,5,18,7,8,10] 1 0) (.split 14 6 l130 (.split 14 7 (.leaf [2,3,4,16,6] [21,1,14,7,8,10] 1 0) (.split 14 8 l131 (.split 14 9 (.leaf [2,3,4,16,6] [21,1,14,9,10] 1 0) (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 (.leaf [2,3,4,16,6] [21,1,14,20,10] 1 0) (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d4986 : Cert := (.split 3 0 (.leaf [2,15,4,16,5,18,6] [21,0,11,1,13,3] 4 1) (.split 3 1 l25 (.split 3 2 (.leaf [2,3] [21,1,14,5,18,6] 0 3) (.split 3 6 l26 (.split 3 7 (.leaf [2,15,4,16,5,18,6] [21,1,13,3,7,8,10] 4 0) (.split 3 8 l27 (.split 3 9 (.leaf [2,15,4,16,5,18,6] [21,1,13,3,9,10] 4 0) (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 (.leaf [2,3,15] [21,1,14,5,18,6] 1 3) (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 (.leaf [2,15,4,16,5,18,6] [21,1,13,3,20,10] 4 0) (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5002 : Cert := (.split 14 0 (.leaf [2,3,5,18,6] [21,0,11,1,14] 2 1) (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d4986 (.split 14 6 l130 (.split 14 7 (.leaf [2,3,5,18,6] [21,1,14,7,8,10] 2 0) (.split 14 8 l131 (.split 14 9 (.leaf [2,3,5,18,6] [21,1,14,9,10] 2 0) (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 (.leaf [2,3,5,18,6] [21,1,14,20,10] 2 0) (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5023 : Cert := (.split 8 0 l88 (.split 8 1 (.leaf [2,15,4,16,6,10,0,11] [21,1,13,3,5,18,7,8] 0 1) (.split 8 2 l89 (.split 8 3 (.leaf [2,15,4,16,6,10,0,11] [21,1,13,3,5,18,7,8] 0 3) (.split 8 4 l90 (.split 8 5 (.leaf [2,15,4,16,6,10,0,11] [21,1,13,3,5,18,7,8] 0 4) (.split 8 6 l91 (.split 8 7 (.leaf [2,15,4,16,6,10,0,11] [21,1,13,3,5,18,7,8] 0 6) (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 (.leaf [2,15,4,16,6,10,0,11] [21,1,13,3,5,18,7,8] 0 0) (.dead 8))))))))))))))))))))
noncomputable def d5066 : Cert := (.split 10 1 (.leaf [2,3,5,18,7,8,10,1,13] [21,0,12,15,4,16,6] 0 0) (.split 10 2 l115 (.split 10 3 (.leaf [2,3,5,18,7,8,10] [21,0,12,15,4,16,6] 1 0) (.split 10 4 l116 (.split 10 5 (.leaf [2,3,5,18,7,8,10] [21,0,12,15,4,16,6] 2 0) (.split 10 6 l117 (.split 10 7 (.leaf [2,3,5,18,7,8,10] [21,0,12,15,4,16,6] 4 0) (.split 10 8 l118 (.split 10 9 (.leaf [2,3,5,18,7,9,10] [21,0,12,15,4,16,6] 5 0) (.split 10 11 l119 (.split 10 12 l120 (.split 10 13 l121 (.split 10 14 l122 (.split 10 15 l123 (.split 10 16 l124 (.split 10 17 l125 (.split 10 18 l126 (.split 10 19 l127 (.split 10 20 (.leaf [2,3,5,18,7,8,10,20] [21,0,12,15,4,16,6] 6 0) (.dead 10))))))))))))))))))))
noncomputable def d5073 : Cert := (.split 12 0 (.leaf [2,15,1,13] [21,0,12] 0 1) (.split 12 3 (.leaf [2,15,1,13] [21,0,12,3,4,16,6] 0 0) (.split 12 4 l262 (.split 12 5 (.leaf [2,15,1,13] [21,0,12,5,18,6] 0 0) (.split 12 6 l487 (.split 12 7 (.leaf [2,15,1,13] [21,0,12,7,8,10] 0 1) (.split 12 8 (.leaf [2,15,1,13] [21,0,12,8,10] 0 1) (.split 12 9 (.leaf [2,15,1,13] [21,0,12,9,10] 0 1) (.split 12 10 (.leaf [2,15,1,13] [21,0,12,10] 0 1) (.split 12 11 (.leaf [2,15,1,13] [21,0,11,12] 0 2) (.split 12 13 (.leaf [2,15,1,14] [21,0,12,13,3,4,16,6] 0 0) (.split 12 14 (.leaf [2,15,1,13] [21,0,12,14,3,4,16,6] 0 0) (.split 12 15 d5066 (.split 12 16 (.leaf [2,15,1,13] [21,0,12,16,6] 0 0) (.split 12 17 (.leaf [2,15,1,13] [21,0,12,17,6] 0 0) (.split 12 18 (.leaf [2,15,1,13] [21,0,12,18,6] 0 0) (.split 12 19 (.leaf [2,15,1,13] [21,0,12,19,6] 0 0) (.split 12 20 (.leaf [2,15,1,13] [21,0,12,20] 0 1) (.split 12 21 (.leaf [2,15,1,13] [21,0,12] 0 0) (.dead 12))))))))))))))))))))
noncomputable def d5095 : Cert := (.split 17 0 l156 (.split 17 1 (.leaf [2,15,6,8,10,0,11] [21,1,13,3,4,17] 0 1) (.split 17 2 l157 (.split 17 3 (.leaf [2,15,6,8,10,0,11] [21,1,13,3,4,17] 0 3) (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l743 (.split 17 9 l160 (.split 17 10 l744 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 l500 (.dead 17))))))))))))))))))))
noncomputable def d5131 : Cert := (.split 10 1 l845 (.split 10 2 l115 (.split 10 3 l846 (.split 10 4 l116 (.split 10 5 l847 (.split 10 6 l117 (.split 10 7 l848 (.split 10 8 l118 (.split 10 9 l849 (.split 10 11 l119 (.split 10 12 l120 (.split 10 13 l121 (.split 10 14 l122 (.split 10 15 l123 (.split 10 16 l124 (.split 10 17 l125 (.split 10 18 l126 (.split 10 19 l127 (.split 10 20 l850 (.dead 10))))))))))))))))))))
noncomputable def d5162 : Cert := (.split 10 1 (.leaf [2,3,4,16,6,8,10,1,13] [21,0,12,17,5,18,7,9,20] 0 1) (.split 10 2 l115 (.split 10 3 (.leaf [2,3,4,16,6,8,10] [21,0,12,17,5,18,7,9,20] 1 1) (.split 10 4 l116 (.split 10 5 (.leaf [2,3,5,18,7,8,10] [21,0,12,17,6] 2 0) (.split 10 6 l117 (.split 10 7 (.leaf [2,3,5,18,7,8,10] [21,0,12,17,6] 4 0) (.split 10 8 l118 (.split 10 9 (.leaf [2,3,5,18,7,9,10] [21,0,12,17,6] 5 0) (.split 10 11 l119 (.split 10 12 l120 (.split 10 13 l121 (.split 10 14 l122 (.split 10 15 l123 (.split 10 16 l124 (.split 10 17 l125 (.split 10 18 l126 (.split 10 19 l127 (.split 10 20 (.leaf [2,3,5,18,7,8,10,20] [21,0,12,17,6] 6 0) (.dead 10))))))))))))))))))))
noncomputable def d5167 : Cert := (.split 12 0 (.leaf [2,3,4,17,1,13] [21,0,12] 0 1) (.split 12 3 (.leaf [2,15,4,17,1,13] [21,0,12,3,5,18,6] 0 0) (.split 12 4 d5131 (.split 12 5 (.leaf [2,3,4,17,1,13] [21,0,12,5,18,6] 0 0) (.split 12 6 l488 (.split 12 7 (.leaf [2,3,4,17,1,13] [21,0,12,7,8,10] 0 1) (.split 12 8 (.leaf [2,3,4,17,1,13] [21,0,12,8,10] 0 1) (.split 12 9 (.leaf [2,3,4,17,1,13] [21,0,12,9,10] 0 1) (.split 12 10 (.leaf [2,3,4,17,1,13] [21,0,12,10] 0 1) (.split 12 11 (.leaf [2,3,4,17,1,13] [21,0,11,12] 0 2) (.split 12 13 (.leaf [2,15,4,17,1,14] [21,0,12,13,3,5,18,6] 0 0) (.split 12 14 (.leaf [2,15,4,17,1,13] [21,0,12,14,3,5,18,6] 0 0) (.split 12 15 (.leaf [2,3,4,17,1,13] [21,0,12,15] 0 0) (.split 12 16 (.leaf [2,3,4,17,1,13] [21,0,12,16,6] 0 0) (.split 12 17 d5162 (.split 12 18 (.leaf [2,3,4,17,1,13] [21,0,12,18,6] 0 0) (.split 12 19 (.leaf [2,3,4,17,1,13] [21,0,12,19,6] 0 0) (.split 12 20 (.leaf [2,3,4,17,1,13] [21,0,12,20] 0 1) (.split 12 21 (.leaf [2,3,4,17,1,13] [21,0,12] 0 0) (.dead 12))))))))))))))))))))
noncomputable def d5188 : Cert := (.split 14 0 l392 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 (.leaf [2,3,4,17] [21,1,14,5,18,6] 1 0) (.split 14 6 l130 (.split 14 7 l394 (.split 14 8 l131 (.split 14 9 l395 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l396 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5223 : Cert := (.split 12 0 (.leaf [2,1,13] [21,0,12] 0 1) (.split 12 3 (.leaf [2,1,13] [21,0,12,3,4,17] 0 0) (.split 12 4 l251 (.split 12 5 (.leaf [2,1,13] [21,0,12,5,18,6] 0 0) (.split 12 6 l473 (.split 12 7 (.leaf [2,1,13] [21,0,12,7,8,10] 0 1) (.split 12 8 (.leaf [2,1,13] [21,0,12,8,10] 0 1) (.split 12 9 (.leaf [2,1,13] [21,0,12,9,10] 0 1) (.split 12 10 (.leaf [2,1,13] [21,0,12,10] 0 1) (.split 12 11 (.leaf [2,1,13] [21,0,11,12] 0 2) (.split 12 13 (.leaf [2,1,14] [21,0,12,13,3,4,17] 0 0) (.split 12 14 (.leaf [2,1,13] [21,0,12,14,3,4,17] 0 0) (.split 12 15 l537 (.split 12 16 (.leaf [2,1,13] [21,0,12,16,6] 0 0) (.split 12 17 (.leaf [2,1,13] [21,0,12,17,6] 0 0) (.split 12 18 (.leaf [2,1,13] [21,0,12,18,6] 0 0) (.split 12 19 (.leaf [2,1,13] [21,0,12,19,6] 0 0) (.split 12 20 (.leaf [2,1,13] [21,0,12,20] 0 1) (.split 12 21 (.leaf [2,1,13] [21,0,12] 0 0) (.dead 12))))))))))))))))))))
noncomputable def d5246 : Cert := (.split 14 0 l983 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l997 (.split 14 6 l130 (.split 14 7 l998 (.split 14 8 l131 (.split 14 9 l999 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1000 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5267 : Cert := (.split 19 0 (.leaf [2,4,16,6,7,9,20] [21,0,11,1,13,3,5,19] 0 1) (.split 19 1 l170 (.split 19 2 l1010 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l959 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d5288 : Cert := (.split 7 0 (.leaf [2,4,16,6,8,9,20] [21,0,11,1,13,3,5,18,7] 0 1) (.split 7 1 l75 (.split 7 2 l1016 (.split 7 3 l76 (.split 7 4 l1017 (.split 7 5 l77 (.split 7 6 l1018 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l957 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d5318 : Cert := (.split 9 0 (.leaf [2,15,4,16,6,7,9,0,11] [21,1,13,3,20,10] 0 0) (.split 9 1 l102 (.split 9 2 (.leaf [2,4,16,6,7,9] [21,1,13,3,20,10] 0 0) (.split 9 3 l103 (.split 9 4 (.leaf [2,15,4,16,6,7,9] [21,1,13,3,20,10] 2 0) (.split 9 5 l104 (.split 9 6 (.leaf [2,15,4,16,6,7,9] [21,1,13,3,20,10] 4 0) (.split 9 7 l105 (.split 9 8 (.leaf [2,15,4,16,6,8,9] [21,1,13,3,20,10] 5 0) (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 (.leaf [2,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,15] 0 3) (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d5320 : Cert := (.split 3 0 (.leaf [2,4,16,6,7,9,20] [21,0,11,1,13,3] 0 1) (.split 3 1 l25 (.split 3 2 d5246 (.split 3 6 l26 (.split 3 7 d5267 (.split 3 8 l27 (.split 3 9 d5288 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l955 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d5318 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5344 : Cert := (.split 3 0 l445 (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l955 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5360 : Cert := (.split 14 0 l448 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d5344 (.split 14 6 l130 (.split 14 7 (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,7,9,20,4,17] 0 0) (.split 14 8 l131 (.split 14 9 (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,9,20,4,17] 0 0) (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 (.leaf [2,3,5,18,6,8,10,0,11] [21,1,14,20,4,17] 0 0) (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5383 : Cert := (.split 14 0 l454 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l997 (.split 14 6 l130 (.split 14 7 l998 (.split 14 8 l131 (.split 14 9 (.leaf [2,3,5,18,7,8,10,0,11] [21,1,14,9,20,6] 0 0) (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 (.leaf [2,3,5,18,7,8,10,0,11] [21,1,14,20,6] 0 0) (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5404 : Cert := (.split 19 0 l455 (.split 19 1 l170 (.split 19 2 l1010 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l959 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d5419 : Cert := (.split 3 0 l451 (.split 3 1 l25 (.split 3 2 d5383 (.split 3 6 l26 (.split 3 7 d5404 (.split 3 8 l27 (.split 3 9 (.leaf [2,4,16,5,18,7,8,10,0,11] [21,1,13,3,9,20,6] 0 0) (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l955 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 (.leaf [2,4,16,5,18,7,8,10,0,11] [21,1,13,3,20,6] 0 0) (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5442 : Cert := (.split 14 0 l461 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l997 (.split 14 6 l130 (.split 14 7 l998 (.split 14 8 l131 (.split 14 9 l999 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1000 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5463 : Cert := (.split 19 0 l462 (.split 19 1 l170 (.split 19 2 l1010 (.split 19 3 l171 (.split 19 4 l308 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l416 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l959 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l417 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d5484 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l1016 (.split 7 3 l76 (.split 7 4 l1017 (.split 7 5 l77 (.split 7 6 l1018 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l957 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l427 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d5514 : Cert := (.split 8 0 l88 (.split 8 1 (.leaf [2,4,16,6,7,9,10,0,11] [21,1,13,3,20,8] 0 1) (.split 8 2 l89 (.split 8 3 (.leaf [2,4,16,6,7,9,10,0,11] [21,1,13,3,20,8] 0 3) (.split 8 4 l90 (.split 8 5 l465 (.split 8 6 l91 (.split 8 7 l466 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 l436 (.dead 8))))))))))))))))))))
noncomputable def d5516 : Cert := (.split 3 0 l458 (.split 3 1 l25 (.split 3 2 d5442 (.split 3 6 l26 (.split 3 7 d5463 (.split 3 8 l27 (.split 3 9 d5484 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l955 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 d5514 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5528 : Cert := (.split 20 1 l183 (.split 20 2 d5320 (.split 20 3 l184 (.split 20 4 d5360 (.split 20 5 l185 (.split 20 6 d5419 (.split 20 7 l186 (.split 20 8 d5516 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 (.leaf [2,4,16,6,8,10,0,11] [21,1,13,3,5,18,7,9,20,15] 0 3) (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d5566 : Cert := (.split 10 1 l845 (.split 10 2 l115 (.split 10 3 l846 (.split 10 4 l116 (.split 10 5 l847 (.split 10 6 l117 (.split 10 7 l848 (.split 10 8 l118 (.split 10 9 l849 (.split 10 11 l119 (.split 10 12 l120 (.split 10 13 l121 (.split 10 14 l122 (.split 10 15 l123 (.split 10 16 l124 (.split 10 17 l125 (.split 10 18 l126 (.split 10 19 l127 (.split 10 20 l850 (.dead 10))))))))))))))))))))
noncomputable def d5583 : Cert := (.split 12 0 (.leaf [2,3,4,1,13] [21,0,12] 0 1) (.split 12 3 (.leaf [2,15,4,1,13] [21,0,12,3,5,18,6] 0 0) (.split 12 4 d5566 (.split 12 5 (.leaf [2,3,4,1,13] [21,0,12,5,18,6] 0 0) (.split 12 6 (.leaf [2,3,4,1,13] [21,0,12,6,8,10] 0 1) (.split 12 7 (.leaf [2,3,4,1,13] [21,0,12,7,8,10] 0 1) (.split 12 8 (.leaf [2,3,4,1,13] [21,0,12,8,10] 0 1) (.split 12 9 (.leaf [2,3,4,1,13] [21,0,12,9,10] 0 1) (.split 12 10 (.leaf [2,3,4,1,13] [21,0,12,10] 0 1) (.split 12 11 (.leaf [2,3,4,1,13] [21,0,11,12] 0 2) (.split 12 13 (.leaf [2,15,4,1,14] [21,0,12,13,3,5,18,6] 0 0) (.split 12 14 (.leaf [2,15,4,1,13] [21,0,12,14,3,5,18,6] 0 0) (.split 12 15 (.leaf [2,3,4,1,13] [21,0,12,15] 0 0) (.split 12 16 (.leaf [2,3,4,1,13] [21,0,12,16,6] 0 0) (.split 12 17 (.leaf [2,3,4,1,13] [21,0,12,17,6] 0 0) (.split 12 18 (.leaf [2,3,4,1,13] [21,0,12,18,6] 0 0) (.split 12 19 (.leaf [2,3,4,1,13] [21,0,12,19,6] 0 0) (.split 12 20 (.leaf [2,3,4,1,13] [21,0,12,20] 0 1) (.split 12 21 (.leaf [2,3,4,1,13] [21,0,12] 0 0) (.dead 12))))))))))))))))))))
noncomputable def d5604 : Cert := (.split 14 0 l621 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 (.leaf [2,3,4] [21,1,14,5,18,6] 1 0) (.split 14 6 l130 (.split 14 7 l607 (.split 14 8 l131 (.split 14 9 l608 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l622 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5655 : Cert := (.split 9 0 l532 (.split 9 1 l102 (.split 9 2 l1259 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,5,18,7,9] [21,0,12,8,10] 2 1) (.split 9 5 l104 (.split 9 6 l1261 (.split 9 7 l105 (.split 9 8 l534 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1262 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d5657 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l1255 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,5,18,7] [21,0,12,8,10] 2 1) (.split 7 5 l77 (.split 7 6 l1257 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1258 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 d5655 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d5669 : Cert := (.split 20 1 l183 (.split 20 2 l976 (.split 20 3 l184 (.split 20 4 (.leaf [2,3,4,5,18,7,9,20] [21,0,12,8,10] 2 1) (.split 20 5 l185 (.split 20 6 l1267 (.split 20 7 l186 (.split 20 8 d5657 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l1268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d5682 : Cert := (.split 12 0 l1229 (.split 12 3 l1230 (.split 12 4 l840 (.split 12 5 l1231 (.split 12 6 l1232 (.split 12 7 l1233 (.split 12 8 d5669 (.split 12 9 l1234 (.split 12 10 l1235 (.split 12 11 l1236 (.split 12 13 l1237 (.split 12 14 l1238 (.split 12 15 l782 (.split 12 16 l1239 (.split 12 17 l863 (.split 12 18 l1240 (.split 12 19 l1241 (.split 12 20 l1242 (.split 12 21 l1243 (.dead 12))))))))))))))))))))
noncomputable def d5703 : Cert := (.split 14 0 l1305 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l288 (.split 14 6 l130 (.split 14 7 l1306 (.split 14 8 l131 (.split 14 9 l1307 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1308 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5727 : Cert := (.split 3 0 (.leaf [2,15,4,5,18,6,8] [21,0,11,1,13,3] 3 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5743 : Cert := (.split 14 0 l1341 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d5727 (.split 14 6 l130 (.split 14 7 l1342 (.split 14 8 l131 (.split 14 9 l1343 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1344 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5767 : Cert := (.split 3 0 (.leaf [2,15,4,5,18,7,8] [21,0,11,1,13,3] 5 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5788 : Cert := (.split 19 0 l1385 (.split 19 1 l170 (.split 19 2 l1399 (.split 19 3 l171 (.split 19 4 (.leaf [2,3,4,5,19] [21,1,14,7,8] 2 3) (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1386 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1401 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1387 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d5802 : Cert := (.split 14 0 l1382 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d5767 (.split 14 6 l130 (.split 14 7 d5788 (.split 14 8 l131 (.split 14 9 l1383 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1384 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5832 : Cert := (.split 20 1 l183 (.split 20 2 l983 (.split 20 3 l184 (.split 20 4 l448 (.split 20 5 l185 (.split 20 6 l454 (.split 20 7 l186 (.split 20 8 l461 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l617 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d5854 : Cert := (.split 3 0 l1425 (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d5875 : Cert := (.split 19 0 l1433 (.split 19 1 l170 (.split 19 2 l1434 (.split 19 3 l171 (.split 19 4 (.leaf [2,3,4,5,19] [21,1,14,7,8] 2 0) (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1436 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1437 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1438 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d5896 : Cert := (.split 7 0 l1445 (.split 7 1 l75 (.split 7 2 l1446 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,5,18,7] [21,1,14,9,10] 2 0) (.split 7 5 l77 (.split 7 6 l527 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1448 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l519 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d5925 : Cert := (.split 9 0 l1470 (.split 9 1 l102 (.split 9 2 l1471 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,5,18,7,9] [21,1,14,20,10] 2 0) (.split 9 5 l104 (.split 9 6 l1473 (.split 9 7 l105 (.split 9 8 l1474 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1475 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d5927 : Cert := (.split 14 0 d5832 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d5854 (.split 14 6 l130 (.split 14 7 d5875 (.split 14 8 l131 (.split 14 9 d5896 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 d5925 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d5928 : Cert := (.split 8 0 l88 (.split 8 1 d5682 (.split 8 2 l89 (.split 8 3 d5703 (.split 8 4 l90 (.split 8 5 d5743 (.split 8 6 l91 (.split 8 7 d5802 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 d5927 (.dead 8))))))))))))))))))))
noncomputable def d5979 : Cert := (.split 9 0 l532 (.split 9 1 l102 (.split 9 2 l1259 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,6,7,9] [21,0,12,8,10] 2 1) (.split 9 5 l104 (.split 9 6 l1261 (.split 9 7 l105 (.split 9 8 l534 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1262 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d5981 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l1255 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,6,7] [21,0,12,8,10] 2 1) (.split 7 5 l77 (.split 7 6 l1257 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1258 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 d5979 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d5993 : Cert := (.split 20 1 l183 (.split 20 2 l976 (.split 20 3 l184 (.split 20 4 (.leaf [2,3,4,6,7,9,20] [21,0,12,8,10] 2 1) (.split 20 5 l185 (.split 20 6 l1267 (.split 20 7 l186 (.split 20 8 d5981 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l1268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d6006 : Cert := (.split 12 0 l1229 (.split 12 3 l1230 (.split 12 4 l840 (.split 12 5 l1231 (.split 12 6 l1232 (.split 12 7 l1233 (.split 12 8 d5993 (.split 12 9 l1234 (.split 12 10 l1235 (.split 12 11 l1236 (.split 12 13 l1237 (.split 12 14 l1238 (.split 12 15 l782 (.split 12 16 l1239 (.split 12 17 l863 (.split 12 18 l1240 (.split 12 19 l1241 (.split 12 20 l1242 (.split 12 21 l1243 (.dead 12))))))))))))))))))))
noncomputable def d6027 : Cert := (.split 14 0 l1305 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l288 (.split 14 6 l130 (.split 14 7 l1306 (.split 14 8 l131 (.split 14 9 l1307 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1308 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6051 : Cert := (.split 3 0 (.leaf [2,15,4,6,8,5,18] [21,0,11,1,13,3] 3 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6067 : Cert := (.split 14 0 l1341 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6051 (.split 14 6 l130 (.split 14 7 l1342 (.split 14 8 l131 (.split 14 9 l1343 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1344 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6091 : Cert := (.split 3 0 (.leaf [2,15,4,6,7,8] [21,0,11,1,13,3] 4 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6112 : Cert := (.split 19 0 l1385 (.split 19 1 l170 (.split 19 2 l1399 (.split 19 3 l171 (.split 19 4 l1495 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1386 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1401 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1387 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d6126 : Cert := (.split 14 0 l1382 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6091 (.split 14 6 l130 (.split 14 7 d6112 (.split 14 8 l131 (.split 14 9 l1383 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1384 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6156 : Cert := (.split 20 1 l183 (.split 20 2 l983 (.split 20 3 l184 (.split 20 4 l448 (.split 20 5 l185 (.split 20 6 l454 (.split 20 7 l186 (.split 20 8 l461 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l617 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d6178 : Cert := (.split 3 0 l1425 (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6199 : Cert := (.split 19 0 l1433 (.split 19 1 l170 (.split 19 2 l1434 (.split 19 3 l171 (.split 19 4 l1501 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1436 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1437 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1438 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d6220 : Cert := (.split 7 0 l1445 (.split 7 1 l75 (.split 7 2 l1446 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,6,7] [21,1,14,9,10] 2 0) (.split 7 5 l77 (.split 7 6 l527 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1448 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l519 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d6249 : Cert := (.split 9 0 l1470 (.split 9 1 l102 (.split 9 2 l1471 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,6,7,9] [21,1,14,20,10] 2 0) (.split 9 5 l104 (.split 9 6 l1473 (.split 9 7 l105 (.split 9 8 l1474 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1475 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d6251 : Cert := (.split 14 0 d6156 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6178 (.split 14 6 l130 (.split 14 7 d6199 (.split 14 8 l131 (.split 14 9 d6220 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 d6249 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6252 : Cert := (.split 8 0 l88 (.split 8 1 d6006 (.split 8 2 l89 (.split 8 3 d6027 (.split 8 4 l90 (.split 8 5 d6067 (.split 8 6 l91 (.split 8 7 d6126 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 d6251 (.dead 8))))))))))))))))))))
noncomputable def d6315 : Cert := (.split 9 0 l532 (.split 9 1 l102 (.split 9 2 l1259 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,16,6,7,9] [21,0,12,8,10] 2 1) (.split 9 5 l104 (.split 9 6 l1261 (.split 9 7 l105 (.split 9 8 l534 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1262 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d6317 : Cert := (.split 7 0 l460 (.split 7 1 l75 (.split 7 2 l1255 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,16,6,7] [21,0,12,8,10] 2 1) (.split 7 5 l77 (.split 7 6 l1257 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1258 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 d6315 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d6329 : Cert := (.split 20 1 l183 (.split 20 2 l976 (.split 20 3 l184 (.split 20 4 (.leaf [2,3,4,16,6,7,9,20] [21,0,12,8,10] 2 1) (.split 20 5 l185 (.split 20 6 l1267 (.split 20 7 l186 (.split 20 8 d6317 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l1268 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d6342 : Cert := (.split 12 0 l1229 (.split 12 3 l1230 (.split 12 4 l840 (.split 12 5 l1231 (.split 12 6 l1232 (.split 12 7 l1233 (.split 12 8 d6329 (.split 12 9 l1234 (.split 12 10 l1235 (.split 12 11 l1236 (.split 12 13 l1237 (.split 12 14 l1238 (.split 12 15 l782 (.split 12 16 l1239 (.split 12 17 l863 (.split 12 18 l1240 (.split 12 19 l1241 (.split 12 20 l1242 (.split 12 21 l1243 (.dead 12))))))))))))))))))))
noncomputable def d6363 : Cert := (.split 14 0 l1305 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 l288 (.split 14 6 l130 (.split 14 7 l1306 (.split 14 8 l131 (.split 14 9 l1307 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1308 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6387 : Cert := (.split 3 0 (.leaf [2,15,4,16,5,18,6,8] [21,0,11,1,13,3] 4 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6403 : Cert := (.split 14 0 l1341 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6387 (.split 14 6 l130 (.split 14 7 l1342 (.split 14 8 l131 (.split 14 9 l1343 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1344 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6427 : Cert := (.split 3 0 (.leaf [2,15,4,16,6,7,8] [21,0,11,1,13,3] 5 1) (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6448 : Cert := (.split 19 0 l1385 (.split 19 1 l170 (.split 19 2 l1399 (.split 19 3 l171 (.split 19 4 l1495 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1386 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1401 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1387 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d6462 : Cert := (.split 14 0 l1382 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6427 (.split 14 6 l130 (.split 14 7 d6448 (.split 14 8 l131 (.split 14 9 l1383 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 l1384 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6492 : Cert := (.split 20 1 l183 (.split 20 2 l983 (.split 20 3 l184 (.split 20 4 l448 (.split 20 5 l185 (.split 20 6 l454 (.split 20 7 l186 (.split 20 8 l461 (.split 20 9 l187 (.split 20 11 l188 (.split 20 12 l189 (.split 20 13 l190 (.split 20 14 l191 (.split 20 15 l617 (.split 20 16 l192 (.split 20 17 l193 (.split 20 18 l194 (.split 20 19 l195 (.split 20 21 l196 (.dead 20))))))))))))))))))))
noncomputable def d6514 : Cert := (.split 3 0 l1425 (.split 3 1 l25 (.split 3 2 l997 (.split 3 6 l26 (.split 3 7 l1072 (.split 3 8 l27 (.split 3 9 l1073 (.split 3 10 l28 (.split 3 11 l29 (.split 3 12 l30 (.split 3 13 l31 (.split 3 14 l32 (.split 3 15 l1348 (.split 3 16 l33 (.split 3 17 l34 (.split 3 18 l35 (.split 3 19 l36 (.split 3 20 l1074 (.split 3 21 l37 (.dead 3))))))))))))))))))))
noncomputable def d6535 : Cert := (.split 19 0 l1433 (.split 19 1 l170 (.split 19 2 l1434 (.split 19 3 l171 (.split 19 4 l1501 (.split 19 5 l172 (.split 19 8 l173 (.split 19 9 l1436 (.split 19 10 l174 (.split 19 11 l175 (.split 19 12 l176 (.split 19 13 l177 (.split 19 14 l178 (.split 19 15 l1437 (.split 19 16 l179 (.split 19 17 l180 (.split 19 18 l181 (.split 19 20 l1438 (.split 19 21 l182 (.dead 19))))))))))))))))))))
noncomputable def d6556 : Cert := (.split 7 0 l1445 (.split 7 1 l75 (.split 7 2 l1446 (.split 7 3 l76 (.split 7 4 (.leaf [2,3,4,16,6,7] [21,1,14,9,10] 2 0) (.split 7 5 l77 (.split 7 6 l527 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l80 (.split 7 13 l81 (.split 7 14 l82 (.split 7 15 l1448 (.split 7 16 l83 (.split 7 17 l84 (.split 7 18 l85 (.split 7 19 l86 (.split 7 20 l519 (.split 7 21 l87 (.dead 7))))))))))))))))))))
noncomputable def d6585 : Cert := (.split 9 0 l1470 (.split 9 1 l102 (.split 9 2 l1471 (.split 9 3 l103 (.split 9 4 (.leaf [2,3,4,16,6,7,9] [21,1,14,20,10] 2 0) (.split 9 5 l104 (.split 9 6 l1473 (.split 9 7 l105 (.split 9 8 l1474 (.split 9 11 l106 (.split 9 12 l107 (.split 9 13 l108 (.split 9 14 l109 (.split 9 15 l1475 (.split 9 16 l110 (.split 9 17 l111 (.split 9 18 l112 (.split 9 19 l113 (.split 9 21 l114 (.dead 9))))))))))))))))))))
noncomputable def d6587 : Cert := (.split 14 0 d6492 (.split 14 1 l128 (.split 14 4 l129 (.split 14 5 d6514 (.split 14 6 l130 (.split 14 7 d6535 (.split 14 8 l131 (.split 14 9 d6556 (.split 14 10 l132 (.split 14 11 l133 (.split 14 12 l134 (.split 14 13 l135 (.split 14 15 l136 (.split 14 16 l137 (.split 14 17 l138 (.split 14 18 l139 (.split 14 19 l140 (.split 14 20 d6585 (.split 14 21 l141 (.dead 14))))))))))))))))))))
noncomputable def d6588 : Cert := (.split 8 0 l88 (.split 8 1 d6342 (.split 8 2 l89 (.split 8 3 d6363 (.split 8 4 l90 (.split 8 5 d6403 (.split 8 6 l91 (.split 8 7 d6462 (.split 8 11 l92 (.split 8 12 l93 (.split 8 13 l94 (.split 8 14 l95 (.split 8 15 l96 (.split 8 16 l97 (.split 8 17 l98 (.split 8 18 l99 (.split 8 19 l100 (.split 8 20 l101 (.split 8 21 d6587 (.dead 8))))))))))))))))))))
noncomputable def d6589 : Cert := (.split 4 0 l38 (.split 4 1 d5583 (.split 4 2 l39 (.split 4 3 d5604 (.split 4 5 d5928 (.split 4 6 d6252 (.split 4 7 l40 (.split 4 8 (.leaf [2,15,4,8,10,0,11] [21,1,13,3,5,18,6] 0 0) (.split 4 9 l41 (.split 4 10 (.leaf [2,15,4,10,0,11] [21,1,13,3,5,18,6] 0 0) (.split 4 11 l42 (.split 4 12 l43 (.split 4 13 l44 (.split 4 14 l45 (.split 4 15 l46 (.split 4 18 l47 (.split 4 19 l48 (.split 4 20 l49 (.split 4 21 d6588 (.dead 4))))))))))))))))))))
noncomputable def d6590 : Cert := (.split 2 0 l12 (.split 2 1 d5223 (.split 2 4 d5528 (.split 2 5 l13 (.split 2 6 l499 (.split 2 7 l14 (.split 2 8 (.leaf [2,8,10,0,11] [21,1,13,3,4,16,6] 0 0) (.split 2 9 l15 (.split 2 10 (.leaf [2,10,0,11] [21,1,13,3,4,16,6] 0 0) (.split 2 11 l16 (.split 2 12 l17 (.split 2 13 l18 (.split 2 14 l19 (.split 2 16 l20 (.split 2 17 l21 (.split 2 18 l22 (.split 2 19 l23 (.split 2 20 l24 (.split 2 21 d6589 (.dead 2))))))))))))))))))))
noncomputable def d6591 : Cert := (.split 17 0 l156 (.split 17 1 d5167 (.split 17 2 l157 (.split 17 3 d5188 (.split 17 4 l158 (.split 17 7 l159 (.split 17 8 l743 (.split 17 9 l160 (.split 17 10 l744 (.split 17 11 l161 (.split 17 12 l162 (.split 17 13 l163 (.split 17 14 l164 (.split 17 15 l165 (.split 17 16 l166 (.split 17 18 l167 (.split 17 19 l168 (.split 17 20 l169 (.split 17 21 d6590 (.dead 17))))))))))))))))))))
noncomputable def d6592 : Cert := (.split 15 0 l142 (.split 15 1 d5073 (.split 15 2 l143 (.split 15 5 l144 (.split 15 6 d5095 (.split 15 7 l145 (.split 15 8 (.leaf [2,15,8,10,0,11] [21,1,13,3,4,16,6] 0 0) (.split 15 9 l146 (.split 15 10 (.leaf [2,15,10,0,11] [21,1,13,3,4,16,6] 0 0) (.split 15 11 l147 (.split 15 12 l148 (.split 15 13 l149 (.split 15 14 l150 (.split 15 16 l151 (.split 15 17 l152 (.split 15 18 l153 (.split 15 19 l154 (.split 15 20 l155 (.split 15 21 d6591 (.dead 15))))))))))))))))))))
noncomputable def d6593 : Cert := (.split 6 0 (.leaf [2,15,4,16,6,0,11] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 1 d4941 (.split 6 2 (.leaf [2,15,4,16,6] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 3 d4962 (.split 6 4 (.leaf [2,15,4,16,6] [21,1,13,3,5,18,7,8,10] 2 0) (.split 6 5 d5002 (.split 6 9 (.leaf [2,15,4,16,6,9,20,0,11] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 10 d5023 (.split 6 11 (.leaf [2,15,4,16,6,11] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 12 (.leaf [2,15,4,16,6,12] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 13 (.leaf [2,15,4,16,6,13] [21,1,14,3,5,18,7,8,10] 0 0) (.split 6 14 (.leaf [2,15,4,16,6,14] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 15 (.leaf [2,15,4,16,6] [21,1,13,3,5,18,7,8,10] 1 0) (.split 6 16 (.leaf [2,15,4,16,6] [21,1,13,3,5,18,7,8,10] 3 0) (.split 6 17 (.leaf [2,15,4,17,6] [21,1,13,3,5,18,7,8,10] 3 0) (.split 6 18 (.leaf [2,15,4,16,6,18] [21,1,13,3,5,19,7,8,10] 4 0) (.split 6 19 (.leaf [2,15,4,16,6,19] [21,1,13,3,5,18,7,8,10] 4 0) (.split 6 20 (.leaf [2,15,4,16,6,20,0,11] [21,1,13,3,5,18,7,8,10] 0 0) (.split 6 21 d6592 (.dead 6))))))))))))))))))))
noncomputable def cert : Cert := d6593

set_option maxRecDepth 100000 in
theorem ok : chkTop 22 NN 2 21 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30805_aux

theorem PEqualNP.Outside.L_lib_30805 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [18, 19], [7, 8], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [6, 7, 19], [6, 7], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30805_aux.sound 22 PEqualNP.Outside.L_lib_30805_aux.NN 2 21 PEqualNP.Outside.L_lib_30805_aux.arcs PEqualNP.Outside.L_lib_30805_aux.cert (by decide) PEqualNP.Outside.L_lib_30805_aux.ok
