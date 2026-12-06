import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29492_aux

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

def NN : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [7, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8], [0, 8], [0, 1]]

def arcs : List ℕ := [9,10,43,44,67,77,110,111,133,134,176,177,199,210,232,243,256,276,289,290,298,321,322,354,355,364,386,387,419,420,452,453,463,484,485,518,519,529,550,551,583,584,608,616,640,641]

noncomputable def l21 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 5 0)
noncomputable def l22 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 1 0)
noncomputable def l23 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 3 0)
noncomputable def l24 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 6 0)
noncomputable def l25 : Cert := (.leaf [15,5,16,7,19,0,10,2] [18,8,20,1,11,3,14,4,6] 6 0)
noncomputable def l26 : Cert := (.leaf [15,5,16,7,19,0,9,2,11] [18,8,20,1,12,3,14,4,6] 7 0)
noncomputable def l27 : Cert := (.leaf [15,5,16,7,19,0,9,2,12] [18,8,20,1,11,3,14,4,6] 7 0)
noncomputable def l28 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 0 0)
noncomputable def l29 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 2 0)
noncomputable def l30 : Cert := (.leaf [15,5,17,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 2 0)
noncomputable def l31 : Cert := (.leaf [15,5,16,7,19,0,9,2] [18,8,20,1,11,3,14,4,6] 4 0)
noncomputable def l32 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3] 1 3)
noncomputable def l33 : Cert := (.leaf [15,4,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,6] 1 0)
noncomputable def l34 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3] 1 1)
noncomputable def l35 : Cert := (.leaf [15,4,6,7,19,0,10,2,13] [18,8,20,1,11,3,9] 1 3)
noncomputable def l36 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3,10] 1 3)
noncomputable def l37 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3] 1 4)
noncomputable def l38 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,12,3] 1 4)
noncomputable def l39 : Cert := (.leaf [15,4,5,17,7,19,0,9,2,13] [18,8,20,1,11,3,16,6] 1 0)
noncomputable def l40 : Cert := (.leaf [15,4,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,17,6] 1 0)
noncomputable def l41 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3] 1 0)
noncomputable def l42 : Cert := (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3] 1 2)
noncomputable def l43 : Cert := (.leaf [15,4,0,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l44 : Cert := (.leaf [15,4,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l45 : Cert := (.leaf [15,4,7,19,0,9,2,13] [18,8,20,1,11,3,14,5,16,6] 1 0)
noncomputable def l46 : Cert := (.leaf [15,4,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l47 : Cert := (.leaf [15,4,10,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l48 : Cert := (.leaf [15,4,11,2,13] [18,7,8,20,1,12,3,14,5,16] 1 1)
noncomputable def l49 : Cert := (.leaf [15,4,12,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l50 : Cert := (.leaf [15,4,13] [18,7,8,0,9,2,3,14,5,16] 1 1)
noncomputable def l51 : Cert := (.leaf [15,4] [18,7,8,0,9,2,3,14,5,16] 0 1)
noncomputable def l52 : Cert := (.leaf [15,4,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,5,17,6] 1 0)
noncomputable def l53 : Cert := (.leaf [15,4,17,7,19,0,9,2,13] [18,8,20,1,11,3,14,5,16,6] 1 0)
noncomputable def l54 : Cert := (.leaf [15,4,19,0,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l66 : Cert := (.leaf [15,4,6,0,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l67 : Cert := (.leaf [15,4,6,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l68 : Cert := (.leaf [15,4,6] [18,7,8,0,9,2,3,14,5,16] 1 1)
noncomputable def l69 : Cert := (.leaf [15,4,6,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l70 : Cert := (.leaf [15,4,6,10,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l71 : Cert := (.leaf [15,4,6,11,2,13] [18,7,8,20,1,12,3,14,5,16] 1 1)
noncomputable def l72 : Cert := (.leaf [15,4,6,12,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l73 : Cert := (.leaf [15,4,6,13] [18,7,8,0,9,2,3,14,5,16] 1 1)
noncomputable def l74 : Cert := (.leaf [15,4,6] [18,7,8,0,9,2,3,14,5,16] 0 1)
noncomputable def l75 : Cert := (.leaf [15,4,6,16] [18,7,8,0,9,2,3,14,5,17] 2 1)
noncomputable def l76 : Cert := (.leaf [15,4,6,17] [18,7,8,0,9,2,3,14,5,16] 2 1)
noncomputable def l77 : Cert := (.leaf [15,4,6,19,0,9,2,13] [18,7,8,20,1,11,3,14,5,16] 1 1)
noncomputable def l102 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 5 0)
noncomputable def l103 : Cert := (.leaf [15,5,16,7,19,0,10,3] [18,8,20,1,11,2,13,4,6] 0 0)
noncomputable def l104 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 1 0)
noncomputable def l105 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 3 0)
noncomputable def l106 : Cert := (.leaf [15,5,16,7,19,0,9,10] [18,8,20,1,11,2,13,4,6] 6 0)
noncomputable def l107 : Cert := (.leaf [15,5,16,7,19,0,10,11,3] [18,8,20,1,12,2,13,4,6] 0 0)
noncomputable def l108 : Cert := (.leaf [15,5,16,7,19,0,10,12,3] [18,8,20,1,11,2,13,4,6] 0 0)
noncomputable def l109 : Cert := (.leaf [15,5,16,7,19,0,10,14] [18,8,20,1,11,2,13,4,6] 1 0)
noncomputable def l110 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 0 0)
noncomputable def l111 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 2 0)
noncomputable def l112 : Cert := (.leaf [15,5,17,7,19,0,10] [18,8,20,1,11,2,13,4,6] 2 0)
noncomputable def l113 : Cert := (.leaf [15,5,16,7,19,0,10] [18,8,20,1,11,2,13,4,6] 4 0)
noncomputable def l127 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 5 0)
noncomputable def l128 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 7 0)
noncomputable def l129 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 1 0)
noncomputable def l130 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 3 0)
noncomputable def l131 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 6 0)
noncomputable def l132 : Cert := (.leaf [15,5,16,7,19,0,10,2,13] [18,8,20,1,11,3,14,4,6] 6 0)
noncomputable def l133 : Cert := (.leaf [15,5,16,7,19,0,9,2,13,11] [18,8,20,1,12,3,14,4,6] 7 0)
noncomputable def l134 : Cert := (.leaf [15,5,16,7,19,0,9,2,13,12] [18,8,20,1,11,3,14,4,6] 7 0)
noncomputable def l135 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 0 0)
noncomputable def l136 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 2 0)
noncomputable def l137 : Cert := (.leaf [15,5,17,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 2 0)
noncomputable def l138 : Cert := (.leaf [15,5,16,7,19,0,9,2,13] [18,8,20,1,11,3,14,4,6] 4 0)
noncomputable def l161 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,0,9,2,13,4,6] 0 0)
noncomputable def l162 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,2,13,4,6] 0 0)
noncomputable def l163 : Cert := (.leaf [15,5,16,7,8,0,9,2,3] [18,4,6] 0 0)
noncomputable def l164 : Cert := (.leaf [15,5,16,7,8,0,9,2,3] [18,6] 0 0)
noncomputable def l165 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,9,2,13,4,6] 0 0)
noncomputable def l166 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,10,2,13,4,6] 0 0)
noncomputable def l167 : Cert := (.leaf [15,5,16,7,8,20,1,12,3] [18,11,2,13,4,6] 0 0)
noncomputable def l168 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,12,2,13,4,6] 0 0)
noncomputable def l169 : Cert := (.leaf [15,5,16,7,8,0,9,2,3] [18,13,4,6] 0 0)
noncomputable def l170 : Cert := (.leaf [15,5,16,7,8,0,9,2,3] [18,14,4,6] 0 0)
noncomputable def l171 : Cert := (.leaf [15,5,17,7,8,0,9,2,3] [18,16,6] 0 0)
noncomputable def l172 : Cert := (.leaf [15,5,16,7,8,0,9,2,3] [18,17,6] 0 0)
noncomputable def l173 : Cert := (.leaf [15,5,16,7,8,20,1,11,3] [18,19,0,9,2,13,4,6] 0 0)
noncomputable def l174 : Cert := (.leaf [15,5,16,7,19,1,11,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l175 : Cert := (.leaf [15,5,16,7,19,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l176 : Cert := (.leaf [15,5,16,7,19] [18,8,0,9,2,13,4,6] 1 0)
noncomputable def l177 : Cert := (.leaf [15,5,16,7,19] [18,8,0,9,2,13,4,6] 3 0)
noncomputable def l178 : Cert := (.leaf [15,5,16,7,19,9,1,11,3] [18,8,0,10,2,13,4,6] 0 0)
noncomputable def l179 : Cert := (.leaf [15,5,16,7,19,10,1,11,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l180 : Cert := (.leaf [15,5,16,7,19,11,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l181 : Cert := (.leaf [15,5,16,7,19,12,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l182 : Cert := (.leaf [15,5,16,7,19,14] [18,8,0,9,2,13,4,6] 1 0)
noncomputable def l183 : Cert := (.leaf [15,5,16,7,19] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l184 : Cert := (.leaf [15,5,16,7,19] [18,8,0,9,2,13,4,6] 2 0)
noncomputable def l185 : Cert := (.leaf [15,5,17,7,19] [18,8,0,9,2,13,4,6] 2 0)
noncomputable def l186 : Cert := (.leaf [15,5,16,7,19,20,1,11,3] [18,8,0,9,2,13,4,6] 0 0)
noncomputable def l230 : Cert := (.leaf [15,4,6,20,1,11,3] [18,7,19] 0 0)
noncomputable def l233 : Cert := (.leaf [15,4,3] [18,7,8,20,1,12,5,16] 0 1)
noncomputable def l234 : Cert := (.leaf [15,4,14] [18,7,8,20,1,12,5,16] 1 1)
noncomputable def l235 : Cert := (.leaf [15,4,6,3] [18,7,8,20,1,12,5,16] 0 1)
noncomputable def l236 : Cert := (.leaf [15,4,6,14] [18,7,8,20,1,12,5,16] 1 1)
noncomputable def l245 : Cert := (.leaf [15,5,16,7,8,20,1,12] [18,3,14,4,6] 1 0)
noncomputable def l270 : Cert := (.leaf [15,5,16,6] [18,8,0,9,2,13,4] 1 1)
noncomputable def l271 : Cert := (.leaf [15,5,16,6] [18,8,0,9,2,13,4] 1 0)
noncomputable def l272 : Cert := (.leaf [15,5,16,6] [18,8,0,9,2,13,4,20] 1 2)
noncomputable def l320 : Cert := (.leaf [15,4,6,7,19,0,10] [18,8,20,1,11,2,13] 1 3)
noncomputable def l323 : Cert := (.leaf [15,4,6,7,19] [18,8,20,1,11,2,13] 1 3)
noncomputable def l324 : Cert := (.leaf [15,5,16,7,19,13,1,12] [18,8,0,9,2,3,14,4,6] 1 0)
noncomputable def l331 : Cert := (.leaf [15,5,16,7,19,2,3] [18,8,0,10,13,4,6] 0 0)
noncomputable def l335 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2,6] 0 1)
noncomputable def l336 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2,14,5,16] 0 1)
noncomputable def l337 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2] 0 0)
noncomputable def l343 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,10,6] 0 1)
noncomputable def l344 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,10] 0 0)
noncomputable def l345 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2,13,6] 0 1)
noncomputable def l346 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2,13,14,5,16] 0 1)
noncomputable def l347 : Cert := (.leaf [15,4,8,20,1,11,3] [18,7,19,0,9,2,13] 0 0)
noncomputable def l351 : Cert := (.leaf [15,5,16,6,7,19] [18,8,0,9,2,13,4] 3 1)
noncomputable def l352 : Cert := (.leaf [15,4,8,0,9,2,3] [18,7,19] 0 0)
noncomputable def l373 : Cert := (.leaf [15,4,6,7,19,0,10] [18,8,20,1,11,2,13] 1 1)
noncomputable def l376 : Cert := (.leaf [15,4,6,7,19] [18,8,0,9,2,13] 1 1)
noncomputable def l379 : Cert := (.leaf [15,4,8,0,10] [18,7,19,2,3,14,5,16] 2 1)
noncomputable def l380 : Cert := (.leaf [15,4,8,0,10,20] [18,7,19,2,3,14,5,16] 3 1)
noncomputable def l384 : Cert := (.leaf [15,4,6,7,19,13] [18,8,20,1,11,2] 1 3)
noncomputable def l385 : Cert := (.leaf [15,4,8,0,9,2] [18,7,19,13,3,14,5,16] 1 1)
noncomputable def l386 : Cert := (.leaf [15,4,6,7,19,13] [18,8,0,9,2] 1 1)
noncomputable def l387 : Cert := (.leaf [15,4,6,7,19,13] [18,8,0,9,2,20] 1 2)
noncomputable def l401 : Cert := (.leaf [15,4,6,7,19,0,10] [18,8,20,1,11,2,13] 1 2)
noncomputable def l404 : Cert := (.leaf [15,4,6,7,19] [18,8,0,9,2,13,20] 1 2)
noncomputable def l445 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,10,6] 0 0)
noncomputable def l446 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,10] 0 1)
noncomputable def l447 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,10] 0 0)
noncomputable def l448 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,9,2,13,6] 0 0)
noncomputable def l449 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,9,2,13] 0 1)
noncomputable def l450 : Cert := (.leaf [15,4,20,1,11,3] [18,7,8,0,9,2,13,14,5,16] 0 1)
noncomputable def l451 : Cert := (.leaf [15,4,20,1,11,3] [18,8,0,9,2,13] 0 0)
noncomputable def l454 : Cert := (.leaf [15,4,20,1,11,3] [18,7,19,6] 0 1)
noncomputable def l475 : Cert := (.leaf [15,4,20,0,10] [18,7,19,2,3,14,5,16] 2 1)
noncomputable def d34 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,4,6,1,11,3] [18,7,19] 0 0) (.split 6 2 l67 (.split 6 3 (.leaf [15,4,6,3] [18,8,0,9,1,12] 0 2) (.split 6 4 l68 (.split 6 5 (.leaf [15,5,16,6] [18,8,0,9,1,12] 1 2) (.split 6 8 (.leaf [15,4,6,8,0,9,1,12] [18,7,19] 4 0) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 (.leaf [15,4,6,14] [18,8,0,9,1,12] 1 2) (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 l230 (.dead 6)))))))))))))))))))
noncomputable def d36 : Cert := (.split 19 1 l174 (.split 19 2 (.leaf [15,4,6,7,19,2,3] [18,8,0,9,1,12] 0 2) (.split 19 3 l175 (.split 19 4 (.leaf [15,4,6,7,19] [18,8,0,9,1,12] 1 2) (.split 19 5 l176 (.split 19 6 (.leaf [15,4,6,7,19] [18,8,0,9,1,12] 2 2) (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 (.leaf [15,4,6,7,19,13] [18,8,0,9,1,12] 1 2) (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 d34 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d66 : Cert := (.split 4 0 l43 (.split 4 1 (.leaf [15,5,16,6] [18,8,20,1,11,2,13,4] 1 3) (.split 4 2 l44 (.split 4 3 l233 (.split 4 7 l45 (.split 4 8 l270 (.split 4 9 l46 (.split 4 10 l47 (.split 4 11 l48 (.split 4 12 l49 (.split 4 13 l50 (.split 4 14 l234 (.split 4 15 l51 (.split 4 16 l52 (.split 4 17 l53 (.split 4 18 l271 (.split 4 19 l54 (.split 4 20 l272 (.dead 4)))))))))))))))))))
noncomputable def d79 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,6,1,11,3] [18,7,8,0,9,2,13,4,5,16] 0 1) (.split 6 2 l67 (.split 6 3 l235 (.split 6 4 l68 (.split 6 5 d66 (.split 6 8 (.leaf [15,6,8,20,1,11,3] [18,7,19,0,9,2,13,4,5,16] 0 1) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 l236 (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 (.leaf [15,6,20,1,11,3] [18,7,8,0,9,2,13,4,5,16] 0 1) (.dead 6)))))))))))))))))))
noncomputable def d120 : Cert := (.split 2 0 l21 (.split 2 1 (.leaf [15,4,1,11,2] [18,7,8,0,10,13,3,14,5,16] 2 1) (.split 2 4 (.leaf [15,4,1,11,2] [18,7,8,0,10,13,3,14,5,16] 1 1) (.split 2 5 l22 (.split 2 6 (.leaf [15,4,1,11,3] [18,8,0,9,2,6] 0 0) (.split 2 7 l23 (.split 2 8 (.leaf [15,4,1,11,3] [18,8,0,9,2] 0 1) (.split 2 9 l24 (.split 2 10 l25 (.split 2 11 l26 (.split 2 12 l27 (.split 2 14 (.leaf [15,4,1,11,3] [18,7,8,0,9,2,14,5,16] 0 1) (.split 2 15 l28 (.split 2 16 l29 (.split 2 17 l30 (.split 2 18 (.leaf [15,4,1,11,3] [18,8,0,9,2] 0 0) (.split 2 19 l31 (.split 2 20 (.leaf [15,4,1,11,3] [18,8,0,9,2,20] 0 2) (.dead 2)))))))))))))))))))
noncomputable def d128 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l320 (.split 10 5 l104 (.split 10 6 (.leaf [15,4,1,11,3] [18,8,0,10,6] 0 0) (.split 10 7 l105 (.split 10 8 (.leaf [15,4,1,11,3] [18,8,0,10] 0 1) (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 d120 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 (.leaf [15,4,1,11,3] [18,8,0,10] 0 0) (.split 10 19 l113 (.split 10 20 (.leaf [15,4,1,11,3] [18,8,0,10,20] 0 2) (.dead 10)))))))))))))))))))
noncomputable def d145 : Cert := (.split 13 0 l127 (.split 13 1 d128 (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 (.leaf [15,4,1,11,3] [18,8,0,9,2,13,6] 0 0) (.split 13 7 l130 (.split 13 8 (.leaf [15,4,1,11,3] [18,8,0,9,2,13] 0 1) (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 (.leaf [15,4,1,11,3] [18,7,8,0,9,2,13,14,5,16] 0 1) (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 (.leaf [15,4,1,11,3] [18,8,0,9,2,13] 0 0) (.split 13 19 l138 (.split 13 20 (.leaf [15,4,1,11,3] [18,8,0,9,2,13,20] 0 2) (.dead 13)))))))))))))))))))
noncomputable def d191 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l320 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 (.leaf [15,4,8,0,10] [18,7,19,2,13,1,11] 2 3) (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 (.leaf [15,4,8,0,10,20] [18,7,19,2,13,1,11] 3 3) (.dead 10)))))))))))))))))))
noncomputable def d208 : Cert := (.split 19 1 l174 (.split 19 2 d191 (.split 19 3 l175 (.split 19 4 l323 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 l324 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d232 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l373 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 l379 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 l380 (.dead 10)))))))))))))))))))
noncomputable def d260 : Cert := (.split 2 0 l21 (.split 2 1 l384 (.split 2 4 l385 (.split 2 5 l22 (.split 2 6 l335 (.split 2 7 l23 (.split 2 8 l386 (.split 2 9 l24 (.split 2 10 l25 (.split 2 11 l26 (.split 2 12 l27 (.split 2 14 l336 (.split 2 15 l28 (.split 2 16 l29 (.split 2 17 l30 (.split 2 18 l337 (.split 2 19 l31 (.split 2 20 l387 (.dead 2)))))))))))))))))))
noncomputable def d267 : Cert := (.split 19 1 l174 (.split 19 2 d232 (.split 19 3 l175 (.split 19 4 l376 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 d260 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d297 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l401 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 l379 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 l380 (.dead 10)))))))))))))))))))
noncomputable def d314 : Cert := (.split 19 1 l174 (.split 19 2 d297 (.split 19 3 l175 (.split 19 4 l404 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 (.leaf [15,4,8,0,9,2,3] [18,7,19,13,20,1,12,5,16] 1 1) (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d315 : Cert := (.split 13 0 l127 (.split 13 1 d208 (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 l345 (.split 13 7 l130 (.split 13 8 d267 (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 l346 (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 l347 (.split 13 19 l138 (.split 13 20 d314 (.dead 13)))))))))))))))))))
noncomputable def d336 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l320 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 l379 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 l380 (.dead 10)))))))))))))))))))
noncomputable def d353 : Cert := (.split 19 1 l174 (.split 19 2 d336 (.split 19 3 l175 (.split 19 4 l323 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 l324 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d377 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l373 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 l379 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 l380 (.dead 10)))))))))))))))))))
noncomputable def d405 : Cert := (.split 2 0 l21 (.split 2 1 l384 (.split 2 4 l385 (.split 2 5 l22 (.split 2 6 l335 (.split 2 7 l23 (.split 2 8 l386 (.split 2 9 l24 (.split 2 10 l25 (.split 2 11 l26 (.split 2 12 l27 (.split 2 14 l336 (.split 2 15 l28 (.split 2 16 l29 (.split 2 17 l30 (.split 2 18 l337 (.split 2 19 l31 (.split 2 20 l387 (.dead 2)))))))))))))))))))
noncomputable def d412 : Cert := (.split 19 1 l174 (.split 19 2 d377 (.split 19 3 l175 (.split 19 4 l376 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 d405 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d442 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l401 (.split 10 5 l104 (.split 10 6 l343 (.split 10 7 l105 (.split 10 8 l379 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l344 (.split 10 19 l113 (.split 10 20 l380 (.dead 10)))))))))))))))))))
noncomputable def d459 : Cert := (.split 19 1 l174 (.split 19 2 d442 (.split 19 3 l175 (.split 19 4 l404 (.split 19 5 l176 (.split 19 6 l351 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 (.leaf [15,4,8,0,9,2,3] [18,7,19,13,20,1,12,5,16] 0 1) (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l352 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d460 : Cert := (.split 13 0 l127 (.split 13 1 d353 (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 l345 (.split 13 7 l130 (.split 13 8 d412 (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 l346 (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 l347 (.split 13 19 l138 (.split 13 20 d459 (.dead 13)))))))))))))))))))
noncomputable def d474 : Cert := (.split 3 0 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,3] 1 3) (.split 3 1 l32 (.split 3 2 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,3] 1 5) (.split 3 4 d315 (.split 3 5 d460 (.split 3 6 l33 (.split 3 7 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,3] 1 1) (.split 3 8 l34 (.split 3 9 l35 (.split 3 10 l36 (.split 3 11 l37 (.split 3 12 l38 (.split 3 13 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,3,13] 1 6) (.split 3 16 l39 (.split 3 17 l40 (.split 3 18 l41 (.split 3 19 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,3] 1 2) (.split 3 20 l42 (.dead 3)))))))))))))))))))
noncomputable def d479 : Cert := (.split 18 0 l161 (.split 18 1 (.leaf [15,4,8,0,9,2,3] [18,1,12,5,16,6] 0 0) (.split 18 2 l162 (.split 18 3 l245 (.split 18 4 l163 (.split 18 5 (.leaf [15,4,8,0,9,2,3] [18,5,16,6] 0 0) (.split 18 6 l164 (.split 18 9 l165 (.split 18 10 l166 (.split 18 11 l167 (.split 18 12 l168 (.split 18 13 l169 (.split 18 14 l170 (.split 18 15 d474 (.split 18 16 l171 (.split 18 17 l172 (.split 18 19 l173 (.split 18 20 (.leaf [15,4,8,0,9,2,3] [18,20,1,12,5,16,6] 0 0) (.dead 18)))))))))))))))))))
noncomputable def d491 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,5,16,6,1,12] [18,8,0,9,2,13,4] 1 1) (.split 6 2 l67 (.split 6 3 l235 (.split 6 4 l68 (.split 6 5 l270 (.split 6 8 d479 (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 l236 (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 (.leaf [15,5,16,6,20,1,12] [18,8,0,9,2,13,4] 1 1) (.dead 6)))))))))))))))))))
noncomputable def d519 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,5,16,6,1,12] [18,8,0,9,2,13,4] 1 0) (.split 6 2 l67 (.split 6 3 l235 (.split 6 4 l68 (.split 6 5 l271 (.split 6 8 (.leaf [15,5,16,6,8,20,1,12] [18,7,19,0,9,2,13,4] 1 0) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 l236 (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 (.leaf [15,5,16,6,20,1,12] [18,8,0,9,2,13,4] 1 0) (.dead 6)))))))))))))))))))
noncomputable def d587 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l320 (.split 10 5 l104 (.split 10 6 l445 (.split 10 7 l105 (.split 10 8 l446 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l447 (.split 10 19 l113 (.split 10 20 (.leaf [15,4,20,0,10] [18,7,19,2,13,1,11] 2 3) (.dead 10)))))))))))))))))))
noncomputable def d604 : Cert := (.split 19 1 l174 (.split 19 2 d587 (.split 19 3 l175 (.split 19 4 l323 (.split 19 5 l176 (.split 19 6 l454 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 l324 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l230 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d639 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l401 (.split 10 5 l104 (.split 10 6 l445 (.split 10 7 l105 (.split 10 8 l446 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l447 (.split 10 19 l113 (.split 10 20 l475 (.dead 10)))))))))))))))))))
noncomputable def d656 : Cert := (.split 19 1 l174 (.split 19 2 d639 (.split 19 3 l175 (.split 19 4 l404 (.split 19 5 l176 (.split 19 6 l454 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 (.leaf [15,5,16,7,19,13,20,1,12] [18,8,0,9,2,3,4,6] 1 0) (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l230 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d657 : Cert := (.split 13 0 l127 (.split 13 1 d604 (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 l448 (.split 13 7 l130 (.split 13 8 l449 (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 l450 (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 l451 (.split 13 19 l138 (.split 13 20 d656 (.dead 13)))))))))))))))))))
noncomputable def d678 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l320 (.split 10 5 l104 (.split 10 6 l445 (.split 10 7 l105 (.split 10 8 l446 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l447 (.split 10 19 l113 (.split 10 20 l475 (.dead 10)))))))))))))))))))
noncomputable def d695 : Cert := (.split 19 1 l174 (.split 19 2 d678 (.split 19 3 l175 (.split 19 4 l323 (.split 19 5 l176 (.split 19 6 l454 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 l324 (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l230 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d730 : Cert := (.split 10 0 l102 (.split 10 3 l103 (.split 10 4 l401 (.split 10 5 l104 (.split 10 6 l445 (.split 10 7 l105 (.split 10 8 l446 (.split 10 9 l106 (.split 10 11 l107 (.split 10 12 l108 (.split 10 13 l331 (.split 10 14 l109 (.split 10 15 l110 (.split 10 16 l111 (.split 10 17 l112 (.split 10 18 l447 (.split 10 19 l113 (.split 10 20 l475 (.dead 10)))))))))))))))))))
noncomputable def d747 : Cert := (.split 19 1 l174 (.split 19 2 d730 (.split 19 3 l175 (.split 19 4 l404 (.split 19 5 l176 (.split 19 6 l454 (.split 19 7 l177 (.split 19 9 l178 (.split 19 10 l179 (.split 19 11 l180 (.split 19 12 l181 (.split 19 13 (.leaf [15,5,16,7,19,13,20,1,12] [18,8,0,9,2,3,14,4,6] 1 0) (.split 19 14 l182 (.split 19 15 l183 (.split 19 16 l184 (.split 19 17 l185 (.split 19 18 l230 (.split 19 20 l186 (.dead 19)))))))))))))))))))
noncomputable def d748 : Cert := (.split 13 0 l127 (.split 13 1 d695 (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 l448 (.split 13 7 l130 (.split 13 8 l449 (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 l450 (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 l451 (.split 13 19 l138 (.split 13 20 d747 (.dead 13)))))))))))))))))))
noncomputable def d762 : Cert := (.split 3 0 (.leaf [15,5,16,6,20,1,12] [18,8,0,9,2,3] 1 2) (.split 3 1 l32 (.split 3 2 (.leaf [15,5,16,6,20,1,12] [18,8,0,9,2,3] 1 4) (.split 3 4 d657 (.split 3 5 d748 (.split 3 6 l33 (.split 3 7 (.leaf [15,5,16,6,20,1,12] [18,7,8,0,9,2,3] 1 1) (.split 3 8 l34 (.split 3 9 l35 (.split 3 10 l36 (.split 3 11 l37 (.split 3 12 l38 (.split 3 13 (.leaf [15,5,16,6,20,1,12] [18,8,0,9,2,3,13] 1 5) (.split 3 16 l39 (.split 3 17 l40 (.split 3 18 l41 (.split 3 19 (.leaf [15,5,16,6,20,1,12] [18,7,19,0,9,2,3] 1 2) (.split 3 20 l42 (.dead 3)))))))))))))))))))
noncomputable def d767 : Cert := (.split 18 0 l161 (.split 18 1 (.leaf [15,4,20,0,9,2,3] [18,1,12,5,16,6] 0 0) (.split 18 2 l162 (.split 18 3 l245 (.split 18 4 l163 (.split 18 5 (.leaf [15,4,20,1,11,3] [18,5,16,6] 0 0) (.split 18 6 l164 (.split 18 9 l165 (.split 18 10 l166 (.split 18 11 l167 (.split 18 12 l168 (.split 18 13 l169 (.split 18 14 l170 (.split 18 15 d762 (.split 18 16 l171 (.split 18 17 l172 (.split 18 19 l173 (.split 18 20 (.leaf [15,5,16,7,8] [18,20,0,9,2,13,4] 0 1) (.dead 18)))))))))))))))))))
noncomputable def d768 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,5,16,6,1,12] [18,8,0,9,2,13,4,20] 1 2) (.split 6 2 l67 (.split 6 3 l235 (.split 6 4 l68 (.split 6 5 l272 (.split 6 8 (.leaf [15,4,6,8] [18,7,19,0,9,1,12,5,16] 0 1) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 l236 (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 d767 (.dead 6)))))))))))))))))))
noncomputable def d773 : Cert := (.split 8 1 (.leaf [15,4,20,0,9,2,3] [18,7,8,1,12,5,16] 0 1) (.split 8 2 (.leaf [15,5,16,7,19,0,9,1,11,3] [18,8,2,13,4,6] 0 0) (.split 8 3 (.leaf [15,5,16,7,19,0,9,1,12] [18,8,3,14,4,6] 1 0) (.split 8 4 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,4,6] 0 0) (.split 8 5 (.leaf [15,4,20,1,11,3] [18,7,8,5,16] 0 1) (.split 8 6 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,6] 0 0) (.split 8 7 (.leaf [15,4,20,1,11,3] [18,7,8] 0 1) (.split 8 9 (.leaf [15,5,16,7,19,0,10,1,11,3] [18,8,9,2,13,4,6] 0 0) (.split 8 10 (.leaf [15,5,16,7,19,0,9,1,11,3] [18,8,10,2,13,4,6] 0 0) (.split 8 11 (.leaf [15,5,16,7,19,0,9,1,12,3] [18,8,11,2,13,4,6] 0 0) (.split 8 12 (.leaf [15,5,16,7,19,0,9,1,11,3] [18,8,12,2,13,4,6] 0 0) (.split 8 13 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,13,4,6] 0 0) (.split 8 14 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,14,4,6] 0 0) (.split 8 15 d768 (.split 8 16 (.leaf [15,5,17,7,19,0,9,2,3] [18,8,16,6] 0 0) (.split 8 17 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,17,6] 0 0) (.split 8 18 (.leaf [15,4,6,7,19,0,9,2,3] [18,8] 0 0) (.split 8 19 (.leaf [15,4,20,1,11,3] [18,8,19] 0 1) (.dead 8)))))))))))))))))))
noncomputable def d774 : Cert := (.split 4 0 l43 (.split 4 1 d145 (.split 4 2 l44 (.split 4 3 l233 (.split 4 7 l45 (.split 4 8 d491 (.split 4 9 l46 (.split 4 10 l47 (.split 4 11 l48 (.split 4 12 l49 (.split 4 13 l50 (.split 4 14 l234 (.split 4 15 l51 (.split 4 16 l52 (.split 4 17 l53 (.split 4 18 d519 (.split 4 19 l54 (.split 4 20 d773 (.dead 4)))))))))))))))))))
noncomputable def d777 : Cert := (.split 15 0 (.leaf [15,0,9,2,3] [18,7,8,20,1,12,5,16] 0 1) (.split 15 1 (.leaf [15,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 15 2 (.leaf [15,2,3] [18,7,8,20,1,12,5,16] 0 1) (.split 15 3 (.leaf [15,3] [18,8,0,9,2,13,4,6] 0 0) (.split 15 6 d79 (.split 15 7 (.leaf [15,7,19,0,9,2,3] [18,8,20,1,12,5,16,6] 0 0) (.split 15 8 (.leaf [15,8,20,1,11,3] [18,7,19,0,9,2,13,4,6] 0 1) (.split 15 9 (.leaf [15,9,1,11,3] [18,8,0,10,2,13,4,6] 0 0) (.split 15 10 (.leaf [15,10,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 15 11 (.leaf [15,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 15 12 (.leaf [15,12,3] [18,8,0,9,2,13,4,6] 0 0) (.split 15 13 (.leaf [15,13,3] [18,7,8,20,1,12,5,16] 0 1) (.split 15 14 (.leaf [15,14] [18,8,0,9,2,13,4,6] 0 0) (.split 15 16 (.leaf [15,16,7,19,0,9,2,3] [18,8,20,1,12,5,17,6] 0 0) (.split 15 17 (.leaf [15,17,7,19,0,9,2,3] [18,8,20,1,12,5,16,6] 0 0) (.split 15 18 d774 (.split 15 19 (.leaf [15,19,0,9,2,3] [18,7,8,20,1,12,5,16] 0 1) (.split 15 20 (.leaf [15,20,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.dead 15)))))))))))))))))))
noncomputable def d797 : Cert := (.split 17 0 (.leaf [15,5,17,0,9,2,3] [18,7,8,20,1,12] 0 1) (.split 17 1 (.leaf [15,5,17,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 17 2 (.leaf [15,5,17,2,3] [18,7,8,20,1,12] 0 1) (.split 17 3 (.leaf [15,5,17,3] [18,8,0,9,2,13,4,6] 0 0) (.split 17 4 (.leaf [15,4,5,17] [18,7,8,20,1,12] 1 1) (.split 17 5 (.leaf [15,5,17] [18,8,0,9,2,13,4,6] 1 0) (.split 17 8 (.leaf [15,5,17,8,20,1,11,3] [18,7,19,0,9,2,13,4,6] 0 1) (.split 17 9 (.leaf [15,5,17,9,1,11,3] [18,8,0,10,2,13,4,6] 0 0) (.split 17 10 (.leaf [15,5,17,10,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 17 11 (.leaf [15,5,17,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 17 12 (.leaf [15,5,17,12,3] [18,8,0,9,2,13,4,6] 0 0) (.split 17 13 (.leaf [15,4,5,17,13] [18,7,8,20,1,12] 1 1) (.split 17 14 (.leaf [15,5,17,14] [18,8,0,9,2,13,4,6] 1 0) (.split 17 15 (.leaf [15,5,17] [18,8,0,9,2,13,4,6] 0 0) (.split 17 16 (.leaf [15,5,16,17] [18,8,0,9,2,13,4,6] 2 0) (.split 17 18 (.leaf [15,4,6,7,19,0,9,2,13] [18,8,20,1,11,3,14,5,17] 1 0) (.split 17 19 (.leaf [15,5,17,19,0,9,2,3] [18,7,8,20,1,12] 0 1) (.split 17 20 (.leaf [15,5,17,20,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.dead 17)))))))))))))))))))
noncomputable def d825 : Cert := (.split 13 0 l127 (.split 13 1 (.leaf [15,4,3] [18,8,20,1,11,2,13] 0 3) (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 (.leaf [15,4,3] [18,8,0,9,2,13,6] 0 0) (.split 13 7 l130 (.split 13 8 (.leaf [15,4,3] [18,8,0,9,2,13] 0 1) (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 (.leaf [15,4,3] [18,7,8,0,9,2,13,14,5,16] 0 1) (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 (.leaf [15,4,3] [18,8,0,9,2,13] 0 0) (.split 13 19 l138 (.split 13 20 (.leaf [15,4,3] [18,8,0,9,2,13,20] 0 2) (.dead 13)))))))))))))))))))
noncomputable def d854 : Cert := (.split 13 0 l127 (.split 13 1 (.leaf [15,4,14] [18,8,20,1,11,2,13] 1 3) (.split 13 2 l128 (.split 13 5 l129 (.split 13 6 (.leaf [15,4,14] [18,8,0,9,2,13,6] 1 0) (.split 13 7 l130 (.split 13 8 (.leaf [15,4,14] [18,8,0,9,2,13] 1 1) (.split 13 9 l131 (.split 13 10 l132 (.split 13 11 l133 (.split 13 12 l134 (.split 13 14 (.leaf [15,5,16,7,19,0,9,2,13,14] [18,8,20,1,11,3,4,6] 1 0) (.split 13 15 l135 (.split 13 16 l136 (.split 13 17 l137 (.split 13 18 (.leaf [15,4,14] [18,8,0,9,2,13] 1 0) (.split 13 19 l138 (.split 13 20 (.leaf [15,4,14] [18,8,0,9,2,13,20] 1 2) (.dead 13)))))))))))))))))))
noncomputable def d869 : Cert := (.split 3 0 (.leaf [15,4,14] [18,8,0,9,2,3] 1 2) (.split 3 1 l32 (.split 3 2 (.leaf [15,4,14] [18,8,0,9,2,3] 1 4) (.split 3 4 d854 (.split 3 5 (.leaf [15,4,14] [18,7,8,0,9,2,3,5,16] 1 1) (.split 3 6 l33 (.split 3 7 (.leaf [15,4,14] [18,7,8,0,9,2,3] 1 1) (.split 3 8 l34 (.split 3 9 l35 (.split 3 10 l36 (.split 3 11 l37 (.split 3 12 l38 (.split 3 13 (.leaf [15,4,14] [18,8,0,9,2,3,13] 1 5) (.split 3 16 l39 (.split 3 17 l40 (.split 3 18 l41 (.split 3 19 (.leaf [15,4,14] [18,7,19,0,9,2,3] 1 2) (.split 3 20 l42 (.dead 3)))))))))))))))))))
noncomputable def d891 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,4,6,1,12] [18,7,8,0,9,2,3,14,5,16] 0 1) (.split 6 2 l67 (.split 6 3 (.leaf [15,5,16,6,3] [18,8,0,9,2,13,4] 0 0) (.split 6 4 l68 (.split 6 5 l271 (.split 6 8 (.leaf [15,4,6,8,20,1,12] [18,7,19,0,9,2,3,14,5,16] 0 1) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 (.leaf [15,5,16,6,14] [18,8,0,9,2,13,4] 1 0) (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 (.leaf [15,4,6,20,1,12] [18,7,8,0,9,2,3,14,5,16] 0 1) (.dead 6)))))))))))))))))))
noncomputable def d894 : Cert := (.split 4 0 l43 (.split 4 1 (.leaf [15,4,1,12] [18,7,8,0,9,2,3,14,5,16] 0 1) (.split 4 2 l44 (.split 4 3 d825 (.split 4 7 l45 (.split 4 8 (.leaf [15,4,8,20,1,12] [18,7,19,0,9,2,3,14,5,16] 0 1) (.split 4 9 l46 (.split 4 10 l47 (.split 4 11 l48 (.split 4 12 l49 (.split 4 13 l50 (.split 4 14 d869 (.split 4 15 l51 (.split 4 16 l52 (.split 4 17 l53 (.split 4 18 d891 (.split 4 19 l54 (.split 4 20 (.leaf [15,4,20,1,12] [18,7,8,0,9,2,3,14,5,16] 0 1) (.dead 4)))))))))))))))))))
noncomputable def d932 : Cert := (.split 6 0 l66 (.split 6 1 (.leaf [15,4,6,1,11,3] [18,7] 0 0) (.split 6 2 l67 (.split 6 3 (.leaf [15,4,6,3] [18,8,20,1,12,19] 0 1) (.split 6 4 l68 (.split 6 5 (.leaf [15,5,16,6] [18,8,20,1,12,19] 1 1) (.split 6 8 (.leaf [15,4,6,8,0,9,2,3] [18,7] 0 0) (.split 6 9 l69 (.split 6 10 l70 (.split 6 11 l71 (.split 6 12 l72 (.split 6 13 l73 (.split 6 14 (.leaf [15,4,6,14] [18,8,20,1,12,19] 1 1) (.split 6 15 l74 (.split 6 16 l75 (.split 6 17 l76 (.split 6 19 l77 (.split 6 20 (.leaf [15,4,6,20,1,11,3] [18,7] 0 0) (.dead 6)))))))))))))))))))
noncomputable def d934 : Cert := (.split 7 0 (.leaf [15,4,6,7,0,9,2,3] [18,8,20,1,12,19] 0 1) (.split 7 1 (.leaf [15,5,16,7,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 7 2 (.leaf [15,4,6,7,2,3] [18,8,20,1,12,19] 0 1) (.split 7 3 (.leaf [15,5,16,7,3] [18,8,0,9,2,13,4,6] 0 0) (.split 7 4 (.leaf [15,4,6,7] [18,8,20,1,12,19] 1 1) (.split 7 5 (.leaf [15,5,16,7] [18,8,0,9,2,13,4,6] 1 0) (.split 7 6 (.leaf [15,4,6,7] [18,8,20,1,12,19] 2 1) (.split 7 9 (.leaf [15,5,16,7,9,1,11,3] [18,8,0,10,2,13,4,6] 0 0) (.split 7 10 (.leaf [15,5,16,7,10,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 7 11 (.leaf [15,5,16,7,11,3] [18,8,0,9,2,13,4,6] 0 0) (.split 7 12 (.leaf [15,5,16,7,12,3] [18,8,0,9,2,13,4,6] 0 0) (.split 7 13 (.leaf [15,4,6,7,13] [18,8,20,1,12,19] 1 1) (.split 7 14 (.leaf [15,5,16,7,14] [18,8,0,9,2,13,4,6] 1 0) (.split 7 15 (.leaf [15,5,16,7] [18,8,0,9,2,13,4,6] 0 0) (.split 7 16 (.leaf [15,5,16,7] [18,8,0,9,2,13,4,6] 2 0) (.split 7 17 (.leaf [15,5,17,7] [18,8,0,9,2,13,4,6] 2 0) (.split 7 18 d932 (.split 7 20 (.leaf [15,5,16,7,20,1,11,3] [18,8,0,9,2,13,4,6] 0 0) (.dead 7)))))))))))))))))))
noncomputable def d936 : Cert := (.split 12 0 d36 (.split 12 1 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,12] 0 3) (.split 12 4 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,20,1,12,4,6] 0 0) (.split 12 5 d777 (.split 12 6 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,20,1,12,6] 0 0) (.split 12 7 d797 (.split 12 8 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,12] 0 1) (.split 12 9 (.leaf [15,4,6,7,19,0,10,2,3] [18,8,20,1,12,9] 0 3) (.split 12 10 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,12,10] 0 3) (.split 12 11 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,11,12] 0 4) (.split 12 13 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,20,1,12,13,4,6] 0 0) (.split 12 14 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,20,1,12,14,4,6] 0 0) (.split 12 15 d894 (.split 12 16 (.leaf [15,5,17,7,19,0,9,2,3] [18,8,20,1,12,16,6] 0 0) (.split 12 17 (.leaf [15,5,16,7,19,0,9,2,3] [18,8,20,1,12,17,6] 0 0) (.split 12 18 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,12] 0 0) (.split 12 19 d934 (.split 12 20 (.leaf [15,4,6,7,19,0,9,2,3] [18,8,20,1,12] 0 2) (.dead 12)))))))))))))))))))
noncomputable def cert : Cert := d936

set_option maxRecDepth 100000 in
theorem ok : chkTop 21 NN 15 18 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29492_aux

theorem PEqualNP.Outside.L_lib_29492 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [7, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29492_aux.sound 21 PEqualNP.Outside.L_lib_29492_aux.NN 15 18 PEqualNP.Outside.L_lib_29492_aux.arcs PEqualNP.Outside.L_lib_29492_aux.cert (by decide) PEqualNP.Outside.L_lib_29492_aux.ok
