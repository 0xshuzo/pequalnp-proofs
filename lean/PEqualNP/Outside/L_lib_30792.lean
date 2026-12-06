import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30792_aux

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

def NN : List (List ℕ) := [[1, 9], [10, 11], [3, 4], [12, 13], [5, 6], [6, 7], [14, 15], [8, 16], [17, 18, 19], [1, 2], [2, 3, 11], [2, 3], [4, 5, 13], [4, 5], [7, 8, 15], [7, 8], [0, 8], [0, 1, 18, 19], [0, 1, 19], [0, 1]]

def arcs : List ℕ := [1,9,42,43,67,68,108,109,133,134,166,167,206,207,232,240,273,274,275,289,290,322,323,331,354,355,388,389,397,420,421,455,456,463,487,488,512,520,544,545,562,563,576,577,595,608,609]

noncomputable def l23 : Cert := (.leaf [9,2,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l24 : Cert := (.leaf [9,2,5,7,16,0] [17,1,10,3,12,4,6,14,8] 0 0)
noncomputable def l25 : Cert := (.leaf [9,2,7,16,0] [17,1,10,3,12,4,6,14,8] 0 0)
noncomputable def l26 : Cert := (.leaf [9,2] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l27 : Cert := (.leaf [9,2,10] [17,1,11,3,12,5,7,8] 1 0)
noncomputable def l28 : Cert := (.leaf [9,2,11] [17,1,10,3,12,5,7,8] 1 0)
noncomputable def l29 : Cert := (.leaf [9,2,12,5,7,16,0] [17,1,10,3,13,4,6,14,8] 0 0)
noncomputable def l30 : Cert := (.leaf [9,2,13,5,7,16,0] [17,1,10,3,12,4,6,14,8] 0 0)
noncomputable def l31 : Cert := (.leaf [9,2,14,7,16,0] [17,1,10,3,12,4,6,15,8] 0 0)
noncomputable def l32 : Cert := (.leaf [9,2,15,7,16,0] [17,1,10,3,12,4,6,14,8] 0 0)
noncomputable def l33 : Cert := (.leaf [9,2,16,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l34 : Cert := (.leaf [9,2,18,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l35 : Cert := (.leaf [9,2,19,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l46 : Cert := (.leaf [9,2,4,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l47 : Cert := (.leaf [9,2,4] [17,1,10,3,12,5,7,8] 1 0)
noncomputable def l48 : Cert := (.leaf [9,2,4,7,16,0] [17,1,10,3,12,5,6,14,8] 0 0)
noncomputable def l49 : Cert := (.leaf [9,2,4] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l50 : Cert := (.leaf [9,2,4,10] [17,1,11,3,12,5,7,8] 1 0)
noncomputable def l51 : Cert := (.leaf [9,2,4,11] [17,1,10,3,12,5,7,8] 1 0)
noncomputable def l52 : Cert := (.leaf [9,2,4,12] [17,1,10,3,13,5,7,8] 2 0)
noncomputable def l53 : Cert := (.leaf [9,2,4,13] [17,1,10,3,12,5,7,8] 2 0)
noncomputable def l54 : Cert := (.leaf [9,2,4,14,7,16,0] [17,1,10,3,12,5,6,15,8] 0 0)
noncomputable def l55 : Cert := (.leaf [9,2,4,15,7,16,0] [17,1,10,3,12,5,6,14,8] 0 0)
noncomputable def l56 : Cert := (.leaf [9,2,4,16,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l57 : Cert := (.leaf [9,2,4,18,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l58 : Cert := (.leaf [9,2,4,19,0] [17,1,10,3,12,5,7,8] 0 0)
noncomputable def l59 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5] 0 1)
noncomputable def l60 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5] 0 3)
noncomputable def l61 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5,8] 0 0)
noncomputable def l62 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5] 0 2)
noncomputable def l63 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,11,3,12,5] 0 2)
noncomputable def l64 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5] 0 4)
noncomputable def l65 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,13,5] 0 4)
noncomputable def l66 : Cert := (.leaf [9,2,4,6,15,7,16,0] [17,1,10,3,12,5,14,8] 0 0)
noncomputable def l67 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5,15,8] 0 0)
noncomputable def l68 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5] 0 0)
noncomputable def l69 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5,18] 0 1)
noncomputable def l70 : Cert := (.leaf [9,2,4,6,14,7,16,0] [17,1,10,3,12,5,19] 0 1)
noncomputable def l82 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 1)
noncomputable def l83 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 3)
noncomputable def l84 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 5)
noncomputable def l85 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 2)
noncomputable def l86 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,11,3,12,5,7] 0 2)
noncomputable def l87 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 4)
noncomputable def l88 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,13,5,7] 0 4)
noncomputable def l89 : Cert := (.leaf [9,2,4,6,15,8,18,0] [17,1,10,3,12,5,7,14] 0 6)
noncomputable def l90 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,15] 0 6)
noncomputable def l91 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7] 0 0)
noncomputable def l92 : Cert := (.leaf [9,2,4,6,14,8,19,0] [17,1,10,3,12,5,7,18] 0 1)
noncomputable def l93 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,19] 0 1)
noncomputable def l94 : Cert := (.leaf [9,0] [17,1,10,2,4,5,7,8] 0 0)
noncomputable def l95 : Cert := (.leaf [9,3,12,5,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l96 : Cert := (.leaf [9,5,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l97 : Cert := (.leaf [9,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l98 : Cert := (.leaf [9,10,3,12,5,7,16,0] [17,1,11,2,4,6,14,8] 0 0)
noncomputable def l99 : Cert := (.leaf [9,11,3,12,5,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l100 : Cert := (.leaf [9,12,5,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l101 : Cert := (.leaf [9,13,5,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l102 : Cert := (.leaf [9,14,7,16,0] [17,1,10,2,4,6,15,8] 0 0)
noncomputable def l103 : Cert := (.leaf [9,15,7,16,0] [17,1,10,2,4,6,14,8] 0 0)
noncomputable def l104 : Cert := (.leaf [9,16,0] [17,1,10,2,4,5,7,8] 0 0)
noncomputable def l105 : Cert := (.leaf [9,18,0] [17,1,10,2,4,5,7,8] 0 0)
noncomputable def l106 : Cert := (.leaf [9,19,0] [17,1,10,2,4,5,7,8] 0 0)
noncomputable def l144 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 1)
noncomputable def l145 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 3)
noncomputable def l146 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 5)
noncomputable def l147 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 6)
noncomputable def l148 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 2)
noncomputable def l149 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,11,3,12,5,7,16] 0 2)
noncomputable def l150 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 4)
noncomputable def l151 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,13,5,7,16] 0 4)
noncomputable def l152 : Cert := (.leaf [9,2,4,6,15,8,18,0] [17,1,10,3,12,5,7,16,14] 0 6)
noncomputable def l153 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16,15] 0 6)
noncomputable def l154 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16] 0 0)
noncomputable def l155 : Cert := (.leaf [9,2,4,6,14,8,19,0] [17,1,10,3,12,5,7,16,18] 0 1)
noncomputable def l156 : Cert := (.leaf [9,2,4,6,14,8,18,0] [17,1,10,3,12,5,7,16,19] 0 1)
noncomputable def l157 : Cert := (.leaf [9,2,4,6,14,8,19] [17,0,1,10,3,12,5,7,16] 1 1)
noncomputable def l158 : Cert := (.leaf [9,2,4,6,14,8,19] [17,0,1,10,3,12,5,7,16] 2 1)
noncomputable def l159 : Cert := (.leaf [9,2,4,5,7,16,0] [17,19,6,14,8] 0 0)
noncomputable def l160 : Cert := (.leaf [9,2,4,5,7,16,0] [17,19,8] 0 0)
noncomputable def l161 : Cert := (.leaf [9,2,4,6,14,8,19] [17,0,1,10,3,12,5,7,16] 0 1)
noncomputable def l162 : Cert := (.leaf [9,2,4,6,14,8,19,10] [17,0,1,11,3,12,5,7,16] 1 1)
noncomputable def l163 : Cert := (.leaf [9,2,4,6,14,8,19,11] [17,0,1,10,3,12,5,7,16] 1 1)
noncomputable def l164 : Cert := (.leaf [9,2,3,13,5,7,16,0] [17,19,12,4,6,14,8] 0 0)
noncomputable def l165 : Cert := (.leaf [9,2,3,12,5,7,16,0] [17,19,13,4,6,14,8] 0 0)
noncomputable def l166 : Cert := (.leaf [9,2,4,5,7,16,0] [17,19,14,8] 0 0)
noncomputable def l167 : Cert := (.leaf [9,2,4,5,7,16,0] [17,19,15,8] 0 0)
noncomputable def l168 : Cert := (.leaf [9,2,4,5,7,16,0] [17,19] 0 0)
noncomputable def l169 : Cert := (.leaf [9,2,4,5,7,16,0] [17,18,19] 0 1)
noncomputable def l250 : Cert := (.leaf [9,2,4,6,14,7] [17,0,1,10,3,12,5,16] 3 1)
noncomputable def d18 : Cert := (.split 19 2 l157 (.split 19 3 (.leaf [9,1,10,2] [17,19,3,12,5,7,8] 1 0) (.split 19 4 l158 (.split 19 5 (.leaf [9,1,10,2] [17,19,5,7,8] 1 0) (.split 19 6 l159 (.split 19 7 (.leaf [9,1,10,2] [17,19,7,8] 1 0) (.split 19 8 l160 (.split 19 9 l161 (.split 19 10 l162 (.split 19 11 l163 (.split 19 12 l164 (.split 19 13 l165 (.split 19 14 l166 (.split 19 15 l167 (.split 19 16 (.leaf [9,1,10,2] [17,19,16,8] 1 0) (.split 19 17 l168 (.split 19 18 l169 (.dead 19))))))))))))))))))
noncomputable def d37 : Cert := (.split 4 0 l46 (.split 4 1 (.leaf [9,1,10,3,12,4] [17,0,2,6,14,8] 1 0) (.split 4 2 l47 (.split 4 3 (.leaf [9,1,10,3,12,4] [17,0,2,6,14,8] 3 0) (.split 4 7 l48 (.split 4 8 (.leaf [9,2,6,14,7,16,0] [17,1,10,3,12,4,8] 1 0) (.split 4 9 l49 (.split 4 10 l50 (.split 4 11 l51 (.split 4 12 l52 (.split 4 13 l53 (.split 4 14 l54 (.split 4 15 l55 (.split 4 16 l56 (.split 4 17 (.leaf [9,1,10,3,12,5,7,8,18] [17,0,2,4] 1 0) (.split 4 18 l57 (.split 4 19 l58 (.dead 4))))))))))))))))))
noncomputable def d56 : Cert := (.split 15 0 (.leaf [9,2,4,6,15,0] [17,1,10,3,12,5,7,8] 0 0) (.split 15 1 (.leaf [9,2,8,18,0] [17,1,10,3,12,4,6,15] 1 1) (.split 15 2 (.leaf [9,2,4,6,15] [17,1,10,3,12,5,7,8] 1 0) (.split 15 3 (.leaf [9,2,8,18,0] [17,1,10,3,12,4,6,15] 1 3) (.split 15 4 (.leaf [9,2,4,6,15] [17,1,10,3,12,5,7,8] 2 0) (.split 15 5 (.leaf [9,2,8,18,0] [17,1,10,3,12,5,6,15] 1 5) (.split 15 6 (.leaf [9,2,4,6,15] [17,1,10,3,12,5,7,8] 3 0) (.split 15 9 (.leaf [9,2,4,6,15] [17,1,10,3,12,5,7,8] 0 0) (.split 15 10 (.leaf [9,2,4,6,15,10] [17,1,11,3,12,5,7,8] 1 0) (.split 15 11 (.leaf [9,2,4,6,15,11] [17,1,10,3,12,5,7,8] 1 0) (.split 15 12 (.leaf [9,2,4,6,15,12] [17,1,10,3,13,5,7,8] 2 0) (.split 15 13 (.leaf [9,2,4,6,15,13] [17,1,10,3,12,5,7,8] 2 0) (.split 15 14 (.leaf [9,2,4,6,14,15] [17,1,10,3,12,5,7,8] 4 0) (.split 15 16 (.leaf [9,2,4,6,15,16,0] [17,1,10,3,12,5,7,8] 0 0) (.split 15 17 (.leaf [9,1,10,3,12,5,7,8,18] [17,0,2,4,6,15] 1 0) (.split 15 18 (.leaf [9,2,4,6,15,18,0] [17,1,10,3,12,5,7,8] 0 0) (.split 15 19 (.leaf [9,2,4,6,15,19,0] [17,1,10,3,12,5,7,8] 0 0) (.dead 15))))))))))))))))))
noncomputable def d68 : Cert := (.split 2 0 l23 (.split 2 1 d18 (.split 2 5 l24 (.split 2 6 d37 (.split 2 7 l25 (.split 2 8 d56 (.split 2 9 l26 (.split 2 10 l27 (.split 2 11 l28 (.split 2 12 l29 (.split 2 13 l30 (.split 2 14 l31 (.split 2 15 l32 (.split 2 16 l33 (.split 2 17 (.leaf [9,1,10,3,12,5,7,8,18] [17,0,2] 1 0) (.split 2 18 l34 (.split 2 19 l35 (.dead 2))))))))))))))))))
noncomputable def d122 : Cert := (.split 13 0 (.leaf [9,2,4,5,7,16] [17,0,1,10,3,13] 2 1) (.split 13 1 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13] 0 1) (.split 13 2 (.leaf [9,2,3,13] [17,0,4,5,7,8] 1 0) (.split 13 3 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13] 0 3) (.split 13 6 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,6,14,8] 0 0) (.split 13 7 (.leaf [9,2,4,5] [17,1,10,3,13,7,8] 2 0) (.split 13 8 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,8] 0 0) (.split 13 9 (.leaf [9,2,3,13] [17,0,4,5,7,8] 0 0) (.split 13 10 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13] 0 2) (.split 13 11 (.leaf [9,2,4,5,7,16,0] [17,1,11,3,13] 0 2) (.split 13 12 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,12,13] 0 4) (.split 13 14 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,14,8] 0 0) (.split 13 15 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,15,8] 0 0) (.split 13 16 (.leaf [9,2,4,5] [17,0,1,10,3,13,16] 2 1) (.split 13 17 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13] 0 0) (.split 13 18 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,18] 0 1) (.split 13 19 (.leaf [9,2,4,5,7,16,0] [17,1,10,3,13,19] 0 1) (.dead 13))))))))))))))))))
noncomputable def d148 : Cert := (.split 7 0 (.leaf [9,2,4,6,14,7,0] [17,1,10,3,12,5,16,8] 2 0) (.split 7 1 l82 (.split 7 2 (.leaf [9,2,3,12,5,7] [17,0,4,6,14,8] 1 0) (.split 7 3 l83 (.split 7 4 (.leaf [9,2,4,6,14,7] [17,0,1,10,3,12,5,16] 2 1) (.split 7 5 l84 (.split 7 6 l250 (.split 7 9 (.leaf [9,2,3,12,5,7] [17,0,4,6,14,8] 0 0) (.split 7 10 l85 (.split 7 11 l86 (.split 7 12 l87 (.split 7 13 l88 (.split 7 14 l89 (.split 7 15 l90 (.split 7 17 l91 (.split 7 18 l92 (.split 7 19 l93 (.dead 7))))))))))))))))))
noncomputable def d152 : Cert := (.split 5 0 (.leaf [9,2,4,6,14,7,16] [17,0,1,10,3,12,5] 2 1) (.split 5 1 l59 (.split 5 2 (.leaf [9,2,3,12,5] [17,0,4,6,14,8] 1 0) (.split 5 3 l60 (.split 5 4 d122 (.split 5 8 l61 (.split 5 9 (.leaf [9,2,3,12,5] [17,0,4,6,14,8] 0 0) (.split 5 10 l62 (.split 5 11 l63 (.split 5 12 l64 (.split 5 13 l65 (.split 5 14 l66 (.split 5 15 l67 (.split 5 16 d148 (.split 5 17 l68 (.split 5 18 l69 (.split 5 19 l70 (.dead 5))))))))))))))))))
noncomputable def d172 : Cert := (.split 19 2 l157 (.split 19 3 (.leaf [9,1,10,2,4] [17,19,3,12,5,7,8] 1 0) (.split 19 4 l158 (.split 19 5 (.leaf [9,1,10,2,4] [17,19,5,7,8] 1 0) (.split 19 6 l159 (.split 19 7 (.leaf [9,1,10,2,4] [17,19,7,8] 1 0) (.split 19 8 l160 (.split 19 9 l161 (.split 19 10 l162 (.split 19 11 l163 (.split 19 12 l164 (.split 19 13 l165 (.split 19 14 l166 (.split 19 15 l167 (.split 19 16 (.leaf [9,1,10,2,4] [17,19,16,8] 1 0) (.split 19 17 l168 (.split 19 18 l169 (.dead 19))))))))))))))))))
noncomputable def d191 : Cert := (.split 11 0 (.leaf [9,2,4,6,14,7,16] [17,0,1,11] 3 1) (.split 11 1 (.leaf [9,2,4,5,7,16,0] [17,1,11] 0 1) (.split 11 4 (.leaf [9,2,3,12,5,7,16,0] [17,1,11,4,6,14,8] 0 0) (.split 11 5 (.leaf [9,2,3,12,4] [17,1,11,5,7,8] 2 0) (.split 11 6 (.leaf [9,2,4,5,7,16,0] [17,1,11,6,14,8] 0 0) (.split 11 7 (.leaf [9,2,3,12,4] [17,1,11,7,8] 2 0) (.split 11 8 (.leaf [9,2,4,5,7,16,0] [17,1,11,8] 0 0) (.split 11 9 (.leaf [9,1,11] [17,0,4,5,7,8] 0 0) (.split 11 10 (.leaf [9,2,4,5,7,16,0] [17,1,10,11] 0 2) (.split 11 12 (.leaf [9,2,3,13,5,7,16,0] [17,1,11,12,4,6,14,8] 0 0) (.split 11 13 (.leaf [9,2,3,12,5,7,16,0] [17,1,11,13,4,6,14,8] 0 0) (.split 11 14 (.leaf [9,2,4,5,7,16,0] [17,1,11,14,8] 0 0) (.split 11 15 (.leaf [9,2,4,5,7,16,0] [17,1,11,15,8] 0 0) (.split 11 16 (.leaf [9,2,3,12,4] [17,0,1,11,16] 2 1) (.split 11 17 (.leaf [9,2,4,5,7,16,0] [17,1,11] 0 0) (.split 11 18 (.leaf [9,2,4,5,7,16,0] [17,1,11,18] 0 1) (.split 11 19 (.leaf [9,2,4,5,7,16,0] [17,1,11,19] 0 1) (.dead 11))))))))))))))))))
noncomputable def d205 : Cert := (.split 4 0 l46 (.split 4 1 d172 (.split 4 2 l47 (.split 4 3 d191 (.split 4 7 l48 (.split 4 8 (.leaf [9,2,4,8,18,0] [17,1,10,3,12,5,6,14,7,16] 2 6) (.split 4 9 l49 (.split 4 10 l50 (.split 4 11 l51 (.split 4 12 l52 (.split 4 13 l53 (.split 4 14 l54 (.split 4 15 l55 (.split 4 16 l56 (.split 4 17 (.leaf [9,1,10,3,12,5,7,8,18] [17,0,4] 1 0) (.split 4 18 l57 (.split 4 19 l58 (.dead 4))))))))))))))))))
noncomputable def d217 : Cert := (.split 16 1 l144 (.split 16 2 (.leaf [9,2,3,12,5,7,16] [17,0,4,6,14,8] 1 0) (.split 16 3 l145 (.split 16 4 d152 (.split 16 5 l146 (.split 16 6 d205 (.split 16 7 l147 (.split 16 9 (.leaf [9,2,3,12,5,7,16] [17,0,4,6,14,8] 0 0) (.split 16 10 l148 (.split 16 11 l149 (.split 16 12 l150 (.split 16 13 l151 (.split 16 14 l152 (.split 16 15 l153 (.split 16 17 l154 (.split 16 18 l155 (.split 16 19 l156 (.dead 16))))))))))))))))))
noncomputable def d220 : Cert := (.split 9 0 l94 (.split 9 3 l95 (.split 9 4 (.leaf [9,4,5,7,16,0] [17,1,10,2] 1 0) (.split 9 5 l96 (.split 9 6 (.leaf [9,6,14,7,16,0] [17,1,10,2] 0 0) (.split 9 7 l97 (.split 9 8 (.leaf [9,8,18,0] [17,1,10,2] 0 0) (.split 9 10 l98 (.split 9 11 l99 (.split 9 12 l100 (.split 9 13 l101 (.split 9 14 l102 (.split 9 15 l103 (.split 9 16 l104 (.split 9 17 d217 (.split 9 18 l105 (.split 9 19 l106 (.dead 9))))))))))))))))))
noncomputable def d223 : Cert := (.split 2 0 l23 (.split 2 1 (.leaf [9,1,10,2] [17,0,4,5,7,8] 1 0) (.split 2 5 l24 (.split 2 6 (.leaf [9,1,10,2,6,14,8,18] [17,0,4,5,7,16] 1 1) (.split 2 7 l25 (.split 2 8 (.leaf [9,1,10,2,8,18] [17,0,4,5,7,16] 1 1) (.split 2 9 l26 (.split 2 10 l27 (.split 2 11 l28 (.split 2 12 l29 (.split 2 13 l30 (.split 2 14 l31 (.split 2 15 l32 (.split 2 16 l33 (.split 2 17 d220 (.split 2 18 l34 (.split 2 19 l35 (.dead 2))))))))))))))))))
noncomputable def d302 : Cert := (.split 7 0 (.leaf [9,2,4,6,14,7,0] [17,1,10,3,12,5,16,8] 3 0) (.split 7 1 l82 (.split 7 2 (.leaf [9,2,4,5,7] [17,0,6,14,8] 1 0) (.split 7 3 l83 (.split 7 4 (.leaf [9,2,4,5,7] [17,0,6,14,8] 2 0) (.split 7 5 l84 (.split 7 6 l250 (.split 7 9 (.leaf [9,2,4,5,7] [17,0,6,14,8] 0 0) (.split 7 10 l85 (.split 7 11 l86 (.split 7 12 l87 (.split 7 13 l88 (.split 7 14 l89 (.split 7 15 l90 (.split 7 17 l91 (.split 7 18 l92 (.split 7 19 l93 (.dead 7))))))))))))))))))
noncomputable def d306 : Cert := (.split 5 0 (.leaf [9,2,4,6,14,7,16] [17,0,1,10,3,12,5] 3 1) (.split 5 1 l59 (.split 5 2 (.leaf [9,2,4,5] [17,0,6,14,8] 1 0) (.split 5 3 l60 (.split 5 4 (.leaf [9,2,4,5] [17,0,6,14,8] 2 0) (.split 5 8 l61 (.split 5 9 (.leaf [9,2,4,5] [17,0,6,14,8] 0 0) (.split 5 10 l62 (.split 5 11 l63 (.split 5 12 l64 (.split 5 13 l65 (.split 5 14 l66 (.split 5 15 l67 (.split 5 16 d302 (.split 5 17 l68 (.split 5 18 l69 (.split 5 19 l70 (.dead 5))))))))))))))))))
noncomputable def d318 : Cert := (.split 16 1 l144 (.split 16 2 (.leaf [9,2,4,5,7,16] [17,0,6,14,8] 1 0) (.split 16 3 l145 (.split 16 4 (.leaf [9,2,4,5,7,16] [17,0,6,14,8] 2 0) (.split 16 5 l146 (.split 16 6 d306 (.split 16 7 l147 (.split 16 9 (.leaf [9,2,4,5,7,16] [17,0,6,14,8] 0 0) (.split 16 10 l148 (.split 16 11 l149 (.split 16 12 l150 (.split 16 13 l151 (.split 16 14 l152 (.split 16 15 l153 (.split 16 17 l154 (.split 16 18 l155 (.split 16 19 l156 (.dead 16))))))))))))))))))
noncomputable def d321 : Cert := (.split 9 0 l94 (.split 9 3 l95 (.split 9 4 (.leaf [9,4,5,7,16,0] [17,1,10,2] 0 0) (.split 9 5 l96 (.split 9 6 (.leaf [9,6,14,7,16,0] [17,1,10,2,4] 1 0) (.split 9 7 l97 (.split 9 8 (.leaf [9,8,18,0] [17,1,10,2,4] 0 0) (.split 9 10 l98 (.split 9 11 l99 (.split 9 12 l100 (.split 9 13 l101 (.split 9 14 l102 (.split 9 15 l103 (.split 9 16 l104 (.split 9 17 d318 (.split 9 18 l105 (.split 9 19 l106 (.dead 9))))))))))))))))))
noncomputable def d324 : Cert := (.split 2 0 l23 (.split 2 1 (.leaf [9,1,10,2] [17,0,6,14,8] 1 0) (.split 2 5 l24 (.split 2 6 (.leaf [9,2,6,14,7,16,0] [17,1,10,3,12,4] 2 0) (.split 2 7 l25 (.split 2 8 (.leaf [9,1,10,2,8,18] [17,0,6,14,7,16] 1 1) (.split 2 9 l26 (.split 2 10 l27 (.split 2 11 l28 (.split 2 12 l29 (.split 2 13 l30 (.split 2 14 l31 (.split 2 15 l32 (.split 2 16 l33 (.split 2 17 d321 (.split 2 18 l34 (.split 2 19 l35 (.dead 2))))))))))))))))))
noncomputable def d327 : Cert := (.split 4 0 l46 (.split 4 1 (.leaf [9,1,10,2,4] [17,0,6,14,8] 1 0) (.split 4 2 l47 (.split 4 3 (.leaf [9,2,3,12,4] [17,0,6,14,8] 2 0) (.split 4 7 l48 (.split 4 8 (.leaf [9,1,10,2,4,8,18] [17,0,6,14,7,16] 1 1) (.split 4 9 l49 (.split 4 10 l50 (.split 4 11 l51 (.split 4 12 l52 (.split 4 13 l53 (.split 4 14 l54 (.split 4 15 l55 (.split 4 16 l56 (.split 4 17 d324 (.split 4 18 l57 (.split 4 19 l58 (.dead 4))))))))))))))))))
noncomputable def d346 : Cert := (.split 16 1 l144 (.split 16 2 (.leaf [9,2,4,5,7,16] [17,0,8] 1 0) (.split 16 3 l145 (.split 16 4 (.leaf [9,2,4,5,7,16] [17,0,8] 2 0) (.split 16 5 l146 (.split 16 6 (.leaf [9,2,4,6,14,7,16] [17,0,8] 3 0) (.split 16 7 l147 (.split 16 9 (.leaf [9,2,4,5,7,16] [17,0,8] 0 0) (.split 16 10 l148 (.split 16 11 l149 (.split 16 12 l150 (.split 16 13 l151 (.split 16 14 l152 (.split 16 15 l153 (.split 16 17 l154 (.split 16 18 l155 (.split 16 19 l156 (.dead 16))))))))))))))))))
noncomputable def d357 : Cert := (.split 0 2 d68 (.split 0 3 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,3,12,5,7,16] 1 1) (.split 0 4 d223 (.split 0 5 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,5,7,16] 1 1) (.split 0 6 d327 (.split 0 7 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,7,16] 1 1) (.split 0 8 d346 (.split 0 10 (.leaf [9,1,11,2,4,6,14,8,18] [17,0,10,3,12,5,7,16] 1 1) (.split 0 11 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,11,3,12,5,7,16] 1 1) (.split 0 12 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,12,5,7,16] 1 1) (.split 0 13 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,13,5,7,16] 1 1) (.split 0 14 (.leaf [9,1,10,2,4,6,15,8,18] [17,0,14,7,16] 1 1) (.split 0 15 (.leaf [9,1,10,2,4,6,14,8,18] [17,0,15,7,16] 1 1) (.split 0 16 (.leaf [9,1,10,2,4,5,7,8,18] [17,0,16] 1 1) (.split 0 17 (.leaf [9,1,10,2,4,5,7,8,18] [17,0] 1 0) (.split 0 18 (.leaf [9,1,10,2,4,5,7,8,19] [17,0,18] 1 1) (.split 0 19 (.leaf [9,1,10,2,4,5,7,8,18] [17,0,19] 1 1) (.dead 0))))))))))))))))))
noncomputable def cert : Cert := d357

set_option maxRecDepth 100000 in
theorem ok : chkTop 20 NN 9 17 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30792_aux

theorem PEqualNP.Outside.L_lib_30792 : let N : List (List ℕ) := [[1, 9], [10, 11], [3, 4], [12, 13], [5, 6], [6, 7], [14, 15], [8, 16], [17, 18, 19], [1, 2], [2, 3, 11], [2, 3], [4, 5, 13], [4, 5], [7, 8, 15], [7, 8], [0, 8], [0, 1, 18, 19], [0, 1, 19], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30792_aux.sound 20 PEqualNP.Outside.L_lib_30792_aux.NN 9 17 PEqualNP.Outside.L_lib_30792_aux.arcs PEqualNP.Outside.L_lib_30792_aux.cert (by decide) PEqualNP.Outside.L_lib_30792_aux.ok
