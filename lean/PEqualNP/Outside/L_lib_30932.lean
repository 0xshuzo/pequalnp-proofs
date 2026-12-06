import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30932_aux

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

def NN : List (List ℕ) := [[1, 3], [2, 14], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1]]

def arcs : List ℕ := [1,3,34,46,64,80,97,100,130,133,161,166,194,199,225,232,258,265,289,298,322,331,353,364,386,397,417,418,450,463,480,482,512,529,545,562,576,595,609,628,640,661,673,694,704,727,736,737]

noncomputable def l0 : Cert := (.leaf [3,1,2,16,17] [21,22,0,14,15] 1 2)
noncomputable def l1 : Cert := (.leaf [3,1,2,16,17] [21,22,0,15] 1 2)
noncomputable def l2 : Cert := (.leaf [3,1,2,16,17] [21,22,0,18] 1 2)
noncomputable def l3 : Cert := (.leaf [3,1,2,16,17] [21,22,0,19,20] 1 2)
noncomputable def l4 : Cert := (.leaf [3,1,2,16,17] [21,22,0,20] 1 2)
noncomputable def l5 : Cert := (.leaf [3,1,2,16,17] [21,22,0] 1 0)
noncomputable def l6 : Cert := (.leaf [3,1,2,16,17] [21,22,0] 1 1)
noncomputable def l7 : Cert := (.leaf [3,1,2,16,17] [21,22,0,23] 1 2)
noncomputable def l25 : Cert := (.leaf [3,4,2] [21,1,14,15,0] 0 1)
noncomputable def l26 : Cert := (.leaf [3,4,2] [21,1,14,15,0] 1 1)
noncomputable def l27 : Cert := (.leaf [3,4,2,5,6] [21,1,14,15,0] 2 1)
noncomputable def l28 : Cert := (.leaf [3,4,2,6] [21,1,14,15,0] 2 1)
noncomputable def l29 : Cert := (.leaf [3,4,2,7,8] [21,1,14,15,0] 2 1)
noncomputable def l30 : Cert := (.leaf [3,4,2,8] [21,1,14,15,0] 2 1)
noncomputable def l31 : Cert := (.leaf [3,4,2,9,10] [21,1,14,15,0] 2 1)
noncomputable def l32 : Cert := (.leaf [3,4,2,10] [21,1,14,15,0] 2 1)
noncomputable def l33 : Cert := (.leaf [3,4,2,11,12] [21,1,14,15,0] 2 1)
noncomputable def l34 : Cert := (.leaf [3,4,2,12] [21,1,14,15,0] 2 1)
noncomputable def l35 : Cert := (.leaf [3,4,2,13] [21,1,14,15,0] 2 1)
noncomputable def l36 : Cert := (.leaf [3,0] [21,1,2,16,17] 0 1)
noncomputable def l37 : Cert := (.leaf [3,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l38 : Cert := (.leaf [3,15,0] [21,1,2,16,17] 0 1)
noncomputable def l39 : Cert := (.leaf [3,18,0] [21,1,2,16,17] 0 1)
noncomputable def l40 : Cert := (.leaf [3,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l41 : Cert := (.leaf [3,20,0] [21,1,2,16,17] 0 1)
noncomputable def l42 : Cert := (.leaf [3,22,0] [21,1,2,16,17] 0 1)
noncomputable def l43 : Cert := (.leaf [3,23,0] [21,1,2,16,17] 0 1)
noncomputable def l44 : Cert := (.leaf [3,4,0] [21,1,2,16,17] 0 1)
noncomputable def l45 : Cert := (.leaf [3,4] [21,1,2,0] 0 1)
noncomputable def l46 : Cert := (.leaf [3,4,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l47 : Cert := (.leaf [3,4,15,0] [21,1,2,16,17] 0 1)
noncomputable def l48 : Cert := (.leaf [3,4,18,0] [21,1,2,16,17] 0 1)
noncomputable def l49 : Cert := (.leaf [3,4,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l50 : Cert := (.leaf [3,4,20,0] [21,1,2,16,17] 0 1)
noncomputable def l51 : Cert := (.leaf [3,4,22,0] [21,1,2,16,17] 0 1)
noncomputable def l52 : Cert := (.leaf [3,4,23,0] [21,1,2,16,17] 0 1)
noncomputable def l53 : Cert := (.leaf [3,4,5,0] [21,1,2,16,17] 0 1)
noncomputable def l54 : Cert := (.leaf [3,4,5] [21,1,2,0] 0 1)
noncomputable def l55 : Cert := (.leaf [3,4,5] [21,1,2,0] 1 1)
noncomputable def l56 : Cert := (.leaf [3,4,5,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l57 : Cert := (.leaf [3,4,5,15,0] [21,1,2,16,17] 0 1)
noncomputable def l58 : Cert := (.leaf [3,4,5,18,0] [21,1,2,16,17] 0 1)
noncomputable def l59 : Cert := (.leaf [3,4,5,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l60 : Cert := (.leaf [3,4,5,20,0] [21,1,2,16,17] 0 1)
noncomputable def l61 : Cert := (.leaf [3,4,5,22,0] [21,1,2,16,17] 0 1)
noncomputable def l62 : Cert := (.leaf [3,4,5,23,0] [21,1,2,16,17] 0 1)
noncomputable def l63 : Cert := (.leaf [3,4,5,6,0] [21,1,2,16,17] 0 1)
noncomputable def l64 : Cert := (.leaf [3,4,5,6] [21,1,2,0] 0 1)
noncomputable def l65 : Cert := (.leaf [3,4,5,6] [21,1,2,0] 1 1)
noncomputable def l66 : Cert := (.leaf [3,4,5,6] [21,1,2,0] 2 1)
noncomputable def l67 : Cert := (.leaf [3,4,5,6,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l68 : Cert := (.leaf [3,4,5,6,15,0] [21,1,2,16,17] 0 1)
noncomputable def l69 : Cert := (.leaf [3,4,5,6,18,0] [21,1,2,16,17] 0 1)
noncomputable def l70 : Cert := (.leaf [3,4,5,6,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l71 : Cert := (.leaf [3,4,5,6,20,0] [21,1,2,16,17] 0 1)
noncomputable def l72 : Cert := (.leaf [3,4,5,6,22,0] [21,1,2,16,17] 0 1)
noncomputable def l73 : Cert := (.leaf [3,4,5,6,23,0] [21,1,2,16,17] 0 1)
noncomputable def l74 : Cert := (.leaf [3,4,5,6,7,0] [21,1,2,16,17] 0 1)
noncomputable def l75 : Cert := (.leaf [3,4,5,6,7] [21,1,2,0] 0 1)
noncomputable def l76 : Cert := (.leaf [3,4,5,6,7] [21,1,2,0] 1 1)
noncomputable def l77 : Cert := (.leaf [3,4,5,6,7] [21,1,2,0] 2 1)
noncomputable def l78 : Cert := (.leaf [3,4,5,6,7] [21,1,2,0] 3 1)
noncomputable def l79 : Cert := (.leaf [3,4,5,6,7,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l80 : Cert := (.leaf [3,4,5,6,7,15,0] [21,1,2,16,17] 0 1)
noncomputable def l81 : Cert := (.leaf [3,4,5,6,7,18,0] [21,1,2,16,17] 0 1)
noncomputable def l82 : Cert := (.leaf [3,4,5,6,7,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l83 : Cert := (.leaf [3,4,5,6,7,20,0] [21,1,2,16,17] 0 1)
noncomputable def l84 : Cert := (.leaf [3,4,5,6,7,22,0] [21,1,2,16,17] 0 1)
noncomputable def l85 : Cert := (.leaf [3,4,5,6,7,23,0] [21,1,2,16,17] 0 1)
noncomputable def l86 : Cert := (.leaf [3,4,5,6,7,8,0] [21,1,2,16,17] 0 1)
noncomputable def l87 : Cert := (.leaf [3,4,5,6,7,8] [21,1,2,0] 0 1)
noncomputable def l88 : Cert := (.leaf [3,4,5,6,7,8] [21,1,2,0] 1 1)
noncomputable def l89 : Cert := (.leaf [3,4,5,6,7,8] [21,1,2,0] 2 1)
noncomputable def l90 : Cert := (.leaf [3,4,5,6,7,8] [21,1,2,0] 3 1)
noncomputable def l91 : Cert := (.leaf [3,4,5,6,7,8] [21,1,2,0] 4 1)
noncomputable def l92 : Cert := (.leaf [3,4,5,6,7,8,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l93 : Cert := (.leaf [3,4,5,6,7,8,15,0] [21,1,2,16,17] 0 1)
noncomputable def l94 : Cert := (.leaf [3,4,5,6,7,8,18,0] [21,1,2,16,17] 0 1)
noncomputable def l95 : Cert := (.leaf [3,4,5,6,7,8,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l96 : Cert := (.leaf [3,4,5,6,7,8,20,0] [21,1,2,16,17] 0 1)
noncomputable def l97 : Cert := (.leaf [3,4,5,6,7,8,22,0] [21,1,2,16,17] 0 1)
noncomputable def l98 : Cert := (.leaf [3,4,5,6,7,8,23,0] [21,1,2,16,17] 0 1)
noncomputable def l99 : Cert := (.leaf [3,4,5,6,7,8,9,0] [21,1,2,16,17] 0 1)
noncomputable def l100 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 0 1)
noncomputable def l101 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 1 1)
noncomputable def l102 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 2 1)
noncomputable def l103 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 3 1)
noncomputable def l104 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 4 1)
noncomputable def l105 : Cert := (.leaf [3,4,5,6,7,8,9] [21,1,2,0] 5 1)
noncomputable def l106 : Cert := (.leaf [3,4,5,6,7,8,9,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l107 : Cert := (.leaf [3,4,5,6,7,8,9,15,0] [21,1,2,16,17] 0 1)
noncomputable def l108 : Cert := (.leaf [3,4,5,6,7,8,9,18,0] [21,1,2,16,17] 0 1)
noncomputable def l109 : Cert := (.leaf [3,4,5,6,7,8,9,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l110 : Cert := (.leaf [3,4,5,6,7,8,9,20,0] [21,1,2,16,17] 0 1)
noncomputable def l111 : Cert := (.leaf [3,4,5,6,7,8,9,22,0] [21,1,2,16,17] 0 1)
noncomputable def l112 : Cert := (.leaf [3,4,5,6,7,8,9,23,0] [21,1,2,16,17] 0 1)
noncomputable def l113 : Cert := (.leaf [3,4,5,6,7,8,9,10,0] [21,1,2,16,17] 0 1)
noncomputable def l114 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 0 1)
noncomputable def l115 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 1 1)
noncomputable def l116 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 2 1)
noncomputable def l117 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 3 1)
noncomputable def l118 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 4 1)
noncomputable def l119 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 5 1)
noncomputable def l120 : Cert := (.leaf [3,4,5,6,7,8,9,10] [21,1,2,0] 6 1)
noncomputable def l121 : Cert := (.leaf [3,4,5,6,7,8,9,10,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l122 : Cert := (.leaf [3,4,5,6,7,8,9,10,15,0] [21,1,2,16,17] 0 1)
noncomputable def l123 : Cert := (.leaf [3,4,5,6,7,8,9,10,18,0] [21,1,2,16,17] 0 1)
noncomputable def l124 : Cert := (.leaf [3,4,5,6,7,8,9,10,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l125 : Cert := (.leaf [3,4,5,6,7,8,9,10,20,0] [21,1,2,16,17] 0 1)
noncomputable def l126 : Cert := (.leaf [3,4,5,6,7,8,9,10,22,0] [21,1,2,16,17] 0 1)
noncomputable def l127 : Cert := (.leaf [3,4,5,6,7,8,9,10,23,0] [21,1,2,16,17] 0 1)
noncomputable def l128 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,0] [21,1,2,16,17] 0 1)
noncomputable def l129 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 0 1)
noncomputable def l130 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 1 1)
noncomputable def l131 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 2 1)
noncomputable def l132 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 3 1)
noncomputable def l133 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 4 1)
noncomputable def l134 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 5 1)
noncomputable def l135 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 6 1)
noncomputable def l136 : Cert := (.leaf [3,4,5,6,7,8,9,10,11] [21,1,2,0] 7 1)
noncomputable def l137 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l138 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,15,0] [21,1,2,16,17] 0 1)
noncomputable def l139 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,18,0] [21,1,2,16,17] 0 1)
noncomputable def l140 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l141 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,20,0] [21,1,2,16,17] 0 1)
noncomputable def l142 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,22,0] [21,1,2,16,17] 0 1)
noncomputable def l143 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,23,0] [21,1,2,16,17] 0 1)
noncomputable def l144 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,0] [21,1,2,16,17] 0 1)
noncomputable def l145 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 0 1)
noncomputable def l146 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 1 1)
noncomputable def l147 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 2 1)
noncomputable def l148 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 3 1)
noncomputable def l149 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 4 1)
noncomputable def l150 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 5 1)
noncomputable def l151 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 6 1)
noncomputable def l152 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 7 1)
noncomputable def l153 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12] [21,1,2,0] 8 1)
noncomputable def l154 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l155 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,15,0] [21,1,2,16,17] 0 1)
noncomputable def l156 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,18,0] [21,1,2,16,17] 0 1)
noncomputable def l157 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l158 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,20,0] [21,1,2,16,17] 0 1)
noncomputable def l159 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,22,0] [21,1,2,16,17] 0 1)
noncomputable def l160 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,23,0] [21,1,2,16,17] 0 1)
noncomputable def l161 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,0] [21,1,2,16,17] 0 1)
noncomputable def l162 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 0 1)
noncomputable def l163 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 1 1)
noncomputable def l164 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 2 1)
noncomputable def l165 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 3 1)
noncomputable def l166 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 4 1)
noncomputable def l167 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 5 1)
noncomputable def l168 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 6 1)
noncomputable def l169 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 7 1)
noncomputable def l170 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 8 1)
noncomputable def l171 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13] [21,1,2,0] 9 1)
noncomputable def l172 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,14,15,0] [21,1,2,16,17] 0 1)
noncomputable def l173 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,15,0] [21,1,2,16,17] 0 1)
noncomputable def l174 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,18,0] [21,1,2,16,17] 0 1)
noncomputable def l175 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,19,20,0] [21,1,2,16,17] 0 1)
noncomputable def l176 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,20,0] [21,1,2,16,17] 0 1)
noncomputable def l177 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,22,0] [21,1,2,16,17] 0 1)
noncomputable def l178 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,23,0] [21,1,2,16,17] 0 1)
noncomputable def l216 : Cert := (.leaf [3,4,2,16] [21,1,14,15,0] 2 1)
noncomputable def l217 : Cert := (.leaf [3,4,2,16] [21,1,14,15,0] 0 1)
noncomputable def l218 : Cert := (.leaf [3,4,2,16] [21,1,14,15,0] 1 1)
noncomputable def l219 : Cert := (.leaf [3,4,2,16,5,6] [21,1,14,15,0] 2 1)
noncomputable def l220 : Cert := (.leaf [3,4,2,16,6] [21,1,14,15,0] 2 1)
noncomputable def l221 : Cert := (.leaf [3,4,2,16,7,8] [21,1,14,15,0] 2 1)
noncomputable def l222 : Cert := (.leaf [3,4,2,16,8] [21,1,14,15,0] 2 1)
noncomputable def l223 : Cert := (.leaf [3,4,2,16,9,10] [21,1,14,15,0] 2 1)
noncomputable def l224 : Cert := (.leaf [3,4,2,16,10] [21,1,14,15,0] 2 1)
noncomputable def l225 : Cert := (.leaf [3,4,2,16,11,12] [21,1,14,15,0] 2 1)
noncomputable def l226 : Cert := (.leaf [3,4,2,16,12] [21,1,14,15,0] 2 1)
noncomputable def l227 : Cert := (.leaf [3,4,2,16,13] [21,1,14,15,0] 2 1)
noncomputable def l228 : Cert := (.leaf [3,4,2,16,17] [21,1,14,15,0] 2 1)
noncomputable def l229 : Cert := (.leaf [3,4,2,16,17] [21,1,14,15,0] 0 1)
noncomputable def l230 : Cert := (.leaf [3,4,2,16,17] [21,1,14,15,0] 1 1)
noncomputable def l231 : Cert := (.leaf [3,4,2,16,17,5,6] [21,1,14,15,0] 2 1)
noncomputable def l232 : Cert := (.leaf [3,4,2,16,17,6] [21,1,14,15,0] 2 1)
noncomputable def l233 : Cert := (.leaf [3,4,2,16,17,7,8] [21,1,14,15,0] 2 1)
noncomputable def l234 : Cert := (.leaf [3,4,2,16,17,8] [21,1,14,15,0] 2 1)
noncomputable def l235 : Cert := (.leaf [3,4,2,16,17,9,10] [21,1,14,15,0] 2 1)
noncomputable def l236 : Cert := (.leaf [3,4,2,16,17,10] [21,1,14,15,0] 2 1)
noncomputable def l237 : Cert := (.leaf [3,4,2,16,17,11,12] [21,1,14,15,0] 2 1)
noncomputable def l238 : Cert := (.leaf [3,4,2,16,17,12] [21,1,14,15,0] 2 1)
noncomputable def l239 : Cert := (.leaf [3,4,2,16,17,13] [21,1,14,15,0] 2 1)
noncomputable def l240 : Cert := (.leaf [3,4,2,16,17] [21,1,14,15,0] 3 1)
noncomputable def l241 : Cert := (.leaf [3,4,2,16,17,18] [21,1,14,15,0] 2 1)
noncomputable def l242 : Cert := (.leaf [3,4,2,16,17,18] [21,1,14,15,0] 0 1)
noncomputable def l243 : Cert := (.leaf [3,4,2,16,17,18] [21,1,14,15,0] 1 1)
noncomputable def l244 : Cert := (.leaf [3,4,2,16,17,18,5,6] [21,1,14,15,0] 2 1)
noncomputable def l245 : Cert := (.leaf [3,4,2,16,17,18,6] [21,1,14,15,0] 2 1)
noncomputable def l246 : Cert := (.leaf [3,4,2,16,17,18,7,8] [21,1,14,15,0] 2 1)
noncomputable def l247 : Cert := (.leaf [3,4,2,16,17,18,8] [21,1,14,15,0] 2 1)
noncomputable def l248 : Cert := (.leaf [3,4,2,16,17,18,9,10] [21,1,14,15,0] 2 1)
noncomputable def l249 : Cert := (.leaf [3,4,2,16,17,18,10] [21,1,14,15,0] 2 1)
noncomputable def l250 : Cert := (.leaf [3,4,2,16,17,18,11,12] [21,1,14,15,0] 2 1)
noncomputable def l251 : Cert := (.leaf [3,4,2,16,17,18,12] [21,1,14,15,0] 2 1)
noncomputable def l252 : Cert := (.leaf [3,4,2,16,17,18,13] [21,1,14,15,0] 2 1)
noncomputable def l253 : Cert := (.leaf [3,4,2,16,17,18] [21,1,14,15,0] 3 1)
noncomputable def l254 : Cert := (.leaf [3,4,2,16,17,18] [21,1,14,15,0] 4 1)
noncomputable def l255 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 2 1)
noncomputable def l256 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 0 1)
noncomputable def l257 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 1 1)
noncomputable def l258 : Cert := (.leaf [3,4,2,16,17,18,19,5,6] [21,1,14,15,0] 2 1)
noncomputable def l259 : Cert := (.leaf [3,4,2,16,17,18,19,6] [21,1,14,15,0] 2 1)
noncomputable def l260 : Cert := (.leaf [3,4,2,16,17,18,19,7,8] [21,1,14,15,0] 2 1)
noncomputable def l261 : Cert := (.leaf [3,4,2,16,17,18,19,8] [21,1,14,15,0] 2 1)
noncomputable def l262 : Cert := (.leaf [3,4,2,16,17,18,19,9,10] [21,1,14,15,0] 2 1)
noncomputable def l263 : Cert := (.leaf [3,4,2,16,17,18,19,10] [21,1,14,15,0] 2 1)
noncomputable def l264 : Cert := (.leaf [3,4,2,16,17,18,19,11,12] [21,1,14,15,0] 2 1)
noncomputable def l265 : Cert := (.leaf [3,4,2,16,17,18,19,12] [21,1,14,15,0] 2 1)
noncomputable def l266 : Cert := (.leaf [3,4,2,16,17,18,19,13] [21,1,14,15,0] 2 1)
noncomputable def l267 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 3 1)
noncomputable def l268 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 4 1)
noncomputable def l269 : Cert := (.leaf [3,4,2,16,17,18,19] [21,1,14,15,0] 5 1)
noncomputable def l270 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 2 1)
noncomputable def l271 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 0 1)
noncomputable def l272 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 1 1)
noncomputable def l273 : Cert := (.leaf [3,4,2,16,17,18,19,20,5,6] [21,1,14,15,0] 2 1)
noncomputable def l274 : Cert := (.leaf [3,4,2,16,17,18,19,20,6] [21,1,14,15,0] 2 1)
noncomputable def l275 : Cert := (.leaf [3,4,2,16,17,18,19,20,7,8] [21,1,14,15,0] 2 1)
noncomputable def l276 : Cert := (.leaf [3,4,2,16,17,18,19,20,8] [21,1,14,15,0] 2 1)
noncomputable def l277 : Cert := (.leaf [3,4,2,16,17,18,19,20,9,10] [21,1,14,15,0] 2 1)
noncomputable def l278 : Cert := (.leaf [3,4,2,16,17,18,19,20,10] [21,1,14,15,0] 2 1)
noncomputable def l279 : Cert := (.leaf [3,4,2,16,17,18,19,20,11,12] [21,1,14,15,0] 2 1)
noncomputable def l280 : Cert := (.leaf [3,4,2,16,17,18,19,20,12] [21,1,14,15,0] 2 1)
noncomputable def l281 : Cert := (.leaf [3,4,2,16,17,18,19,20,13] [21,1,14,15,0] 2 1)
noncomputable def l282 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 3 1)
noncomputable def l283 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 4 1)
noncomputable def l284 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 5 1)
noncomputable def l285 : Cert := (.leaf [3,4,2,16,17,18,19,20] [21,1,14,15,0] 6 1)
noncomputable def l319 : Cert := (.leaf [3,1,14,15,0] [21,22,23,2,16,17,18,19,20] 1 0)
noncomputable def l320 : Cert := (.leaf [3,1,14,15,0] [21,22,23,4,2,16,17,18,19,20] 1 0)
noncomputable def l321 : Cert := (.leaf [3,1,14,15,0] [21,22,23,5,6,2,16,17,18,19,20] 1 0)
noncomputable def l322 : Cert := (.leaf [3,1,14,15,0] [21,22,23,6,2,16,17,18,19,20] 1 0)
noncomputable def l323 : Cert := (.leaf [3,1,14,15,0] [21,22,23,7,8,2,16,17,18,19,20] 1 0)
noncomputable def l324 : Cert := (.leaf [3,1,14,15,0] [21,22,23,8,2,16,17,18,19,20] 1 0)
noncomputable def l325 : Cert := (.leaf [3,1,14,15,0] [21,22,23,9,10,2,16,17,18,19,20] 1 0)
noncomputable def l326 : Cert := (.leaf [3,1,14,15,0] [21,22,23,10,2,16,17,18,19,20] 1 0)
noncomputable def l327 : Cert := (.leaf [3,1,14,15,0] [21,22,23,11,12,2,16,17,18,19,20] 1 0)
noncomputable def l328 : Cert := (.leaf [3,1,14,15,0] [21,22,23,12,2,16,17,18,19,20] 1 0)
noncomputable def l329 : Cert := (.leaf [3,1,14,15,0] [21,22,23,13,2,16,17,18,19,20] 1 0)
noncomputable def l330 : Cert := (.leaf [3,1,2,0] [21,22,23,16,17,18,19,20] 1 0)
noncomputable def l331 : Cert := (.leaf [3,1,2,0] [21,22,23,17,18,19,20] 1 0)
noncomputable def l332 : Cert := (.leaf [3,1,2,0] [21,22,23,18,19,20] 1 0)
noncomputable def l333 : Cert := (.leaf [3,1,2,0] [21,22,23,19,20] 1 0)
noncomputable def l334 : Cert := (.leaf [3,1,2,0] [21,22,23,20] 1 0)
noncomputable def l335 : Cert := (.leaf [3,1,2,0] [21,22,23] 1 0)
noncomputable def l336 : Cert := (.leaf [3,1,2,0] [21,22,23] 1 1)
noncomputable def l361 : Cert := (.leaf [3,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l362 : Cert := (.leaf [3,6,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l363 : Cert := (.leaf [3,7,8,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l364 : Cert := (.leaf [3,8,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l365 : Cert := (.leaf [3,9,10,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l366 : Cert := (.leaf [3,10,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l367 : Cert := (.leaf [3,11,12,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l368 : Cert := (.leaf [3,12,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l369 : Cert := (.leaf [3,13,2,0] [21,1,14,15,4,5] 0 1)
noncomputable def l370 : Cert := (.leaf [3,16,0] [21,1,14,15,4,5] 0 1)
noncomputable def l371 : Cert := (.leaf [3,17,18,0] [21,1,14,15,4,5] 0 1)
noncomputable def l394 : Cert := (.leaf [3,5,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l395 : Cert := (.leaf [3,5,8,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l396 : Cert := (.leaf [3,5,9,10,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l397 : Cert := (.leaf [3,5,10,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l398 : Cert := (.leaf [3,5,11,12,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l399 : Cert := (.leaf [3,5,12,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l400 : Cert := (.leaf [3,5,13,2,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l401 : Cert := (.leaf [3,5,16,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l402 : Cert := (.leaf [3,5,17,18,0] [21,1,14,15,4,6,7] 0 1)
noncomputable def l403 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6] 0 1)
noncomputable def l404 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,9] 0 1)
noncomputable def l405 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,10,11] 0 1)
noncomputable def l406 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,11] 0 1)
noncomputable def l407 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,12,13] 0 1)
noncomputable def l408 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,13] 0 1)
noncomputable def l409 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,16,17] 0 1)
noncomputable def l410 : Cert := (.leaf [3,5,7,8,2,0] [21,1,14,15,4,6,17] 0 1)
noncomputable def l411 : Cert := (.leaf [3,5,7,2,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l412 : Cert := (.leaf [3,5,7,10,2,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l413 : Cert := (.leaf [3,5,7,11,12,2,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l414 : Cert := (.leaf [3,5,7,12,2,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l415 : Cert := (.leaf [3,5,7,13,2,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l416 : Cert := (.leaf [3,5,7,16,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l417 : Cert := (.leaf [3,5,7,17,18,0] [21,1,14,15,4,6,8,9] 0 1)
noncomputable def l418 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8] 0 1)
noncomputable def l419 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8,11] 0 1)
noncomputable def l420 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8,12,13] 0 1)
noncomputable def l421 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8,13] 0 1)
noncomputable def l422 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8,16,17] 0 1)
noncomputable def l423 : Cert := (.leaf [3,5,7,9,10,2,0] [21,1,14,15,4,6,8,17] 0 1)
noncomputable def l424 : Cert := (.leaf [3,5,7,9,2,0] [21,1,14,15,4,6,8,10,11] 0 1)
noncomputable def l425 : Cert := (.leaf [3,5,7,9,12,2,0] [21,1,14,15,4,6,8,10,11] 0 1)
noncomputable def l426 : Cert := (.leaf [3,5,7,9,13,2,0] [21,1,14,15,4,6,8,10,11] 0 1)
noncomputable def l427 : Cert := (.leaf [3,5,7,9,16,0] [21,1,14,15,4,6,8,10,11] 0 1)
noncomputable def l428 : Cert := (.leaf [3,5,7,9,17,18,0] [21,1,14,15,4,6,8,10,11] 0 1)
noncomputable def l429 : Cert := (.leaf [3,5,7,9,11,12,2,0] [21,1,14,15,4,6,8,10] 0 1)
noncomputable def l430 : Cert := (.leaf [3,5,7,9,11,12,2,0] [21,1,14,15,4,6,8,10,13] 0 1)
noncomputable def l431 : Cert := (.leaf [3,5,7,9,11,12,2,0] [21,1,14,15,4,6,8,10,16,17] 0 1)
noncomputable def l432 : Cert := (.leaf [3,5,7,9,11,12,2,0] [21,1,14,15,4,6,8,10,17] 0 1)
noncomputable def l433 : Cert := (.leaf [3,5,7,9,11,2,0] [21,1,14,15,4,6,8,10,12,13] 0 1)
noncomputable def l434 : Cert := (.leaf [3,5,7,9,11,16,0] [21,1,14,15,4,6,8,10,12,13] 0 1)
noncomputable def l435 : Cert := (.leaf [3,5,7,9,11,17,18,0] [21,1,14,15,4,6,8,10,12,13] 0 1)
noncomputable def l436 : Cert := (.leaf [3,5,7,9,11,13,2,0] [21,1,14,15,4,6,8,10,12] 0 1)
noncomputable def l437 : Cert := (.leaf [3,5,7,9,11,13,2,0] [21,1,14,15,4,6,8,10,12,16,17] 0 1)
noncomputable def l438 : Cert := (.leaf [3,5,7,9,11,13,2,0] [21,1,14,15,4,6,8,10,12,17] 0 1)
noncomputable def l445 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,16,0] [21,1,2,20] 0 0)
noncomputable def l446 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,16,0] [21,1,2] 0 0)
noncomputable def l477 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,0] [21,1,2,16,20] 0 0)
noncomputable def l478 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,0] [21,1,2,16] 0 0)
noncomputable def l481 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,14,15] [21,1,2,0] 1 1)
noncomputable def l482 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,15] [21,1,2,0] 1 1)
noncomputable def l483 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,14,15] [21,1,2,0] 1 1)
noncomputable def l484 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,15] [21,1,2,0] 1 1)
noncomputable def l485 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,19,14,15] [21,1,2,0] 1 1)
noncomputable def l486 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,19,15] [21,1,2,0] 1 1)
noncomputable def l487 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,19,20,14,15] [21,1,2,0] 1 1)
noncomputable def l488 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,19,20,15] [21,1,2,0] 1 1)
noncomputable def l501 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,19,20,0] [21,1,2,16,18] 0 0)
noncomputable def l504 : Cert := (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,19,0] [21,1,2,16,18,20] 0 0)
noncomputable def l513 : Cert := (.leaf [3,1,14,15,4] [21,22,0,5,6,2] 1 2)
noncomputable def l514 : Cert := (.leaf [3,1,14,15,4,7] [21,22,0,5,6,2] 1 2)
noncomputable def l515 : Cert := (.leaf [3,1,14,15,4,8,9] [21,22,0,5,6,2] 1 2)
noncomputable def l516 : Cert := (.leaf [3,1,14,15,4,9] [21,22,0,5,6,2] 1 2)
noncomputable def l517 : Cert := (.leaf [3,1,14,15,4,10,11] [21,22,0,5,6,2] 1 2)
noncomputable def l518 : Cert := (.leaf [3,1,14,15,4,11] [21,22,0,5,6,2] 1 2)
noncomputable def l519 : Cert := (.leaf [3,1,14,15,4,12,13] [21,22,0,5,6,2] 1 2)
noncomputable def l520 : Cert := (.leaf [3,1,14,15,4,13] [21,22,0,5,6,2] 1 2)
noncomputable def l521 : Cert := (.leaf [3,1,14,15,4,16,17] [21,22,0,5,6,2] 1 2)
noncomputable def l522 : Cert := (.leaf [3,1,14,15,4,17] [21,22,0,5,6,2] 1 2)
noncomputable def l523 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5] 1 0)
noncomputable def l524 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6] 1 0)
noncomputable def l525 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7] 1 0)
noncomputable def l526 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8] 1 0)
noncomputable def l527 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8,9] 1 0)
noncomputable def l528 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8,9,10] 1 0)
noncomputable def l529 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8,9,10,11] 1 0)
noncomputable def l530 : Cert := (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8,9,10,11,12] 1 0)
noncomputable def d22 : Cert := (.split 0 2 (.leaf [3,1,14,15] [21,22,0,2] 0 2) (.split 0 4 (.leaf [3,1,14,15] [21,22,0,4,2] 0 2) (.split 0 5 (.leaf [3,1,14,15] [21,22,0,5,6,2] 0 2) (.split 0 6 (.leaf [3,1,14,15] [21,22,0,6,2] 0 2) (.split 0 7 (.leaf [3,1,14,15] [21,22,0,7,8,2] 0 2) (.split 0 8 (.leaf [3,1,14,15] [21,22,0,8,2] 0 2) (.split 0 9 (.leaf [3,1,14,15] [21,22,0,9,10,2] 0 2) (.split 0 10 (.leaf [3,1,14,15] [21,22,0,10,2] 0 2) (.split 0 11 (.leaf [3,1,14,15] [21,22,0,11,12,2] 0 2) (.split 0 12 (.leaf [3,1,14,15] [21,22,0,12,2] 0 2) (.split 0 13 (.leaf [3,1,14,15] [21,22,0,13,2] 0 2) (.split 0 14 l0 (.split 0 15 l1 (.split 0 16 (.leaf [3,1,14,15] [21,22,0,16] 0 2) (.split 0 17 (.leaf [3,1,14,15] [21,22,0,17,18] 0 2) (.split 0 18 l2 (.split 0 19 l3 (.split 0 20 l4 (.split 0 21 l5 (.split 0 22 l6 (.split 0 23 l7 (.dead 0))))))))))))))))))))))
noncomputable def d99 : Cert := (.split 12 0 l144 (.split 12 1 l436 (.split 12 3 l145 (.split 12 4 l146 (.split 12 5 l147 (.split 12 6 l148 (.split 12 7 l149 (.split 12 8 l150 (.split 12 9 l151 (.split 12 10 l152 (.split 12 11 l153 (.split 12 14 l154 (.split 12 15 l155 (.split 12 16 l437 (.split 12 17 l438 (.split 12 18 l156 (.split 12 19 l157 (.split 12 20 l158 (.split 12 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8,9,10,11,12] 1 0) (.split 12 22 l159 (.split 12 23 l160 (.dead 12))))))))))))))))))))))
noncomputable def d110 : Cert := (.split 11 0 l128 (.split 11 2 l433 (.split 11 3 l129 (.split 11 4 l130 (.split 11 5 l131 (.split 11 6 l132 (.split 11 7 l133 (.split 11 8 l134 (.split 11 9 l135 (.split 11 10 l136 (.split 11 13 d99 (.split 11 14 l137 (.split 11 15 l138 (.split 11 16 l434 (.split 11 17 l435 (.split 11 18 l139 (.split 11 19 l140 (.split 11 20 l141 (.split 11 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8,9,10,11] 1 0) (.split 11 22 l142 (.split 11 23 l143 (.dead 11))))))))))))))))))))))
noncomputable def d122 : Cert := (.split 10 0 l113 (.split 10 1 l429 (.split 10 3 l114 (.split 10 4 l115 (.split 10 5 l116 (.split 10 6 l117 (.split 10 7 l118 (.split 10 8 l119 (.split 10 9 l120 (.split 10 12 d110 (.split 10 13 l430 (.split 10 14 l121 (.split 10 15 l122 (.split 10 16 l431 (.split 10 17 l432 (.split 10 18 l123 (.split 10 19 l124 (.split 10 20 l125 (.split 10 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8,9,10] 1 0) (.split 10 22 l126 (.split 10 23 l127 (.dead 10))))))))))))))))))))))
noncomputable def d135 : Cert := (.split 9 0 l99 (.split 9 2 l424 (.split 9 3 l100 (.split 9 4 l101 (.split 9 5 l102 (.split 9 6 l103 (.split 9 7 l104 (.split 9 8 l105 (.split 9 11 d122 (.split 9 12 l425 (.split 9 13 l426 (.split 9 14 l106 (.split 9 15 l107 (.split 9 16 l427 (.split 9 17 l428 (.split 9 18 l108 (.split 9 19 l109 (.split 9 20 l110 (.split 9 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8,9] 1 0) (.split 9 22 l111 (.split 9 23 l112 (.dead 9))))))))))))))))))))))
noncomputable def d149 : Cert := (.split 8 0 l86 (.split 8 1 l418 (.split 8 3 l87 (.split 8 4 l88 (.split 8 5 l89 (.split 8 6 l90 (.split 8 7 l91 (.split 8 10 d135 (.split 8 11 l419 (.split 8 12 l420 (.split 8 13 l421 (.split 8 14 l92 (.split 8 15 l93 (.split 8 16 l422 (.split 8 17 l423 (.split 8 18 l94 (.split 8 19 l95 (.split 8 20 l96 (.split 8 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8] 1 0) (.split 8 22 l97 (.split 8 23 l98 (.dead 8))))))))))))))))))))))
noncomputable def d164 : Cert := (.split 7 0 l74 (.split 7 2 l411 (.split 7 3 l75 (.split 7 4 l76 (.split 7 5 l77 (.split 7 6 l78 (.split 7 9 d149 (.split 7 10 l412 (.split 7 11 l413 (.split 7 12 l414 (.split 7 13 l415 (.split 7 14 l79 (.split 7 15 l80 (.split 7 16 l416 (.split 7 17 l417 (.split 7 18 l81 (.split 7 19 l82 (.split 7 20 l83 (.split 7 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7] 1 0) (.split 7 22 l84 (.split 7 23 l85 (.dead 7))))))))))))))))))))))
noncomputable def d180 : Cert := (.split 6 0 l63 (.split 6 1 l403 (.split 6 3 l64 (.split 6 4 l65 (.split 6 5 l66 (.split 6 8 d164 (.split 6 9 l404 (.split 6 10 l405 (.split 6 11 l406 (.split 6 12 l407 (.split 6 13 l408 (.split 6 14 l67 (.split 6 15 l68 (.split 6 16 l409 (.split 6 17 l410 (.split 6 18 l69 (.split 6 19 l70 (.split 6 20 l71 (.split 6 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6] 1 0) (.split 6 22 l72 (.split 6 23 l73 (.dead 6))))))))))))))))))))))
noncomputable def d197 : Cert := (.split 5 0 l53 (.split 5 2 l394 (.split 5 3 l54 (.split 5 4 l55 (.split 5 7 d180 (.split 5 8 l395 (.split 5 9 l396 (.split 5 10 l397 (.split 5 11 l398 (.split 5 12 l399 (.split 5 13 l400 (.split 5 14 l56 (.split 5 15 l57 (.split 5 16 l401 (.split 5 17 l402 (.split 5 18 l58 (.split 5 19 l59 (.split 5 20 l60 (.split 5 21 (.leaf [3,1,2,16,17] [21,22,0,4,5] 1 0) (.split 5 22 l61 (.split 5 23 l62 (.dead 5))))))))))))))))))))))
noncomputable def d215 : Cert := (.split 4 0 l44 (.split 4 1 (.leaf [3,5,6,2,0] [21,1,14,15,4] 0 1) (.split 4 3 l45 (.split 4 6 d197 (.split 4 7 (.leaf [3,5,6,2,0] [21,1,14,15,4,7] 0 1) (.split 4 8 (.leaf [3,5,6,2,0] [21,1,14,15,4,8,9] 0 1) (.split 4 9 (.leaf [3,5,6,2,0] [21,1,14,15,4,9] 0 1) (.split 4 10 (.leaf [3,5,6,2,0] [21,1,14,15,4,10,11] 0 1) (.split 4 11 (.leaf [3,5,6,2,0] [21,1,14,15,4,11] 0 1) (.split 4 12 (.leaf [3,5,6,2,0] [21,1,14,15,4,12,13] 0 1) (.split 4 13 (.leaf [3,5,6,2,0] [21,1,14,15,4,13] 0 1) (.split 4 14 l46 (.split 4 15 l47 (.split 4 16 (.leaf [3,5,6,2,0] [21,1,14,15,4,16,17] 0 1) (.split 4 17 (.leaf [3,5,6,2,0] [21,1,14,15,4,17] 0 1) (.split 4 18 l48 (.split 4 19 l49 (.split 4 20 l50 (.split 4 21 (.leaf [3,1,2,16,17] [21,22,0,4] 1 0) (.split 4 22 l51 (.split 4 23 l52 (.dead 4))))))))))))))))))))))
noncomputable def d265 : Cert := (.split 2 1 (.leaf [3,1,2] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 3 l25 (.split 2 4 l26 (.split 2 5 l27 (.split 2 6 l28 (.split 2 7 l29 (.split 2 8 l30 (.split 2 9 l31 (.split 2 10 l32 (.split 2 11 l33 (.split 2 12 l34 (.split 2 13 l35 (.split 2 14 (.leaf [3,1,2,14] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 2 2) (.split 2 15 (.leaf [3,1,2,15] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 2 2) (.split 2 17 (.leaf [3,1,2,17] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 18 (.leaf [3,1,2,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 19 (.leaf [3,1,2,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 20 l445 (.split 2 21 l446 (.split 2 22 (.leaf [3,4,5,6,7,8,9,10,11,12,13,16,0] [21,1,2,22,23] 0 1) (.split 2 23 (.leaf [3,1,2,23] [21,22,0,4,5,6,7,8,9,10,11,12,13,16] 1 2) (.dead 2))))))))))))))))))))))
noncomputable def d372 : Cert := (.split 23 2 l319 (.split 23 3 (.leaf [3,4,2,16,18,20,22,23] [21,1,14,15,0] 0 1) (.split 23 4 l320 (.split 23 5 l321 (.split 23 6 l322 (.split 23 7 l323 (.split 23 8 l324 (.split 23 9 l325 (.split 23 10 l326 (.split 23 11 l327 (.split 23 12 l328 (.split 23 13 l329 (.split 23 14 (.leaf [3,1,2,0] [21,22,23,14,15,4,5,6,7,8,9,10,11,12,13,17,18,19,20] 1 0) (.split 23 15 (.leaf [3,1,2,0] [21,22,23,15,4,5,6,7,8,9,10,11,12,13,17,18,19,20] 1 0) (.split 23 16 l330 (.split 23 17 l331 (.split 23 18 l332 (.split 23 19 l333 (.split 23 20 l334 (.split 23 21 l335 (.split 23 22 l336 (.dead 23))))))))))))))))))))))
noncomputable def d374 : Cert := (.split 20 1 (.leaf [3,1,2,16,18,20] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,19] 1 0) (.split 20 2 l270 (.split 20 3 l271 (.split 20 4 l272 (.split 20 5 l273 (.split 20 6 l274 (.split 20 7 l275 (.split 20 8 l276 (.split 20 9 l277 (.split 20 10 l278 (.split 20 11 l279 (.split 20 12 l280 (.split 20 13 l281 (.split 20 14 l487 (.split 20 15 l488 (.split 20 16 l282 (.split 20 17 l283 (.split 20 18 l284 (.split 20 19 l285 (.split 20 22 d372 (.split 20 23 (.leaf [3,1,2,16,18,20,23] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,19] 1 0) (.dead 20))))))))))))))))))))))
noncomputable def d377 : Cert := (.split 19 0 l504 (.split 19 2 l255 (.split 19 3 l256 (.split 19 4 l257 (.split 19 5 l258 (.split 19 6 l259 (.split 19 7 l260 (.split 19 8 l261 (.split 19 9 l262 (.split 19 10 l263 (.split 19 11 l264 (.split 19 12 l265 (.split 19 13 l266 (.split 19 14 l485 (.split 19 15 l486 (.split 19 16 l267 (.split 19 17 l268 (.split 19 18 l269 (.split 19 21 d374 (.split 19 22 (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,19,22,0] [21,1,2,16,18,20] 0 0) (.split 19 23 (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,19,23,0] [21,1,2,16,18,20] 0 0) (.dead 19))))))))))))))))))))))
noncomputable def d381 : Cert := (.split 18 1 (.leaf [3,1,2,16,18] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,19,20] 1 2) (.split 18 2 l241 (.split 18 3 l242 (.split 18 4 l243 (.split 18 5 l244 (.split 18 6 l245 (.split 18 7 l246 (.split 18 8 l247 (.split 18 9 l248 (.split 18 10 l249 (.split 18 11 l250 (.split 18 12 l251 (.split 18 13 l252 (.split 18 14 l483 (.split 18 15 l484 (.split 18 16 l253 (.split 18 17 l254 (.split 18 20 d377 (.split 18 21 l501 (.split 18 22 (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,19,20,0] [21,1,2,16,18,22,23] 0 1) (.split 18 23 (.leaf [3,1,2,16,18,23] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,19,20] 1 2) (.dead 18))))))))))))))))))))))
noncomputable def d386 : Cert := (.split 17 0 (.leaf [3,1,2,16,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17] 1 2) (.split 17 2 l228 (.split 17 3 l229 (.split 17 4 l230 (.split 17 5 l231 (.split 17 6 l232 (.split 17 7 l233 (.split 17 8 l234 (.split 17 9 l235 (.split 17 10 l236 (.split 17 11 l237 (.split 17 12 l238 (.split 17 13 l239 (.split 17 14 l481 (.split 17 15 l482 (.split 17 16 l240 (.split 17 19 d381 (.split 17 20 (.leaf [3,1,2,16,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,20] 1 2) (.split 17 21 (.leaf [3,1,2,16,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17] 1 0) (.split 17 22 (.leaf [3,1,2,16,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17] 1 1) (.split 17 23 (.leaf [3,1,2,16,18,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,23] 1 2) (.dead 17))))))))))))))))))))))
noncomputable def d392 : Cert := (.split 16 1 (.leaf [3,1,2,16] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,18] 1 2) (.split 16 2 l216 (.split 16 3 l217 (.split 16 4 l218 (.split 16 5 l219 (.split 16 6 l220 (.split 16 7 l221 (.split 16 8 l222 (.split 16 9 l223 (.split 16 10 l224 (.split 16 11 l225 (.split 16 12 l226 (.split 16 13 l227 (.split 16 14 (.leaf [3,1,2,16,14] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,18] 2 2) (.split 16 15 (.leaf [3,1,2,16,15] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,18] 2 2) (.split 16 18 d386 (.split 16 19 (.leaf [3,1,2,16,19] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,18] 1 2) (.split 16 20 l477 (.split 16 21 l478 (.split 16 22 (.leaf [3,4,5,6,7,8,9,10,11,12,13,17,18,0] [21,1,2,16,22,23] 0 1) (.split 16 23 (.leaf [3,1,2,16,23] [21,22,0,4,5,6,7,8,9,10,11,12,13,17,18] 1 2) (.dead 16))))))))))))))))))))))
noncomputable def d399 : Cert := (.split 13 0 l161 (.split 13 3 l162 (.split 13 4 l163 (.split 13 5 l164 (.split 13 6 l165 (.split 13 7 l166 (.split 13 8 l167 (.split 13 9 l168 (.split 13 10 l169 (.split 13 11 l170 (.split 13 12 l171 (.split 13 14 l172 (.split 13 15 l173 (.split 13 16 d265 (.split 13 17 d392 (.split 13 18 l174 (.split 13 19 l175 (.split 13 20 l176 (.split 13 21 (.leaf [3,1,2,16,17] [21,22,0,4,5,6,7,8,9,10,11,12,13] 1 0) (.split 13 22 l177 (.split 13 23 l178 (.dead 13))))))))))))))))))))))
noncomputable def d402 : Cert := (.split 3 0 l36 (.split 3 2 l361 (.split 3 5 d215 (.split 3 6 l362 (.split 3 7 l363 (.split 3 8 l364 (.split 3 9 l365 (.split 3 10 l366 (.split 3 11 l367 (.split 3 12 l368 (.split 3 13 l369 (.split 3 14 l37 (.split 3 15 l38 (.split 3 16 l370 (.split 3 17 l371 (.split 3 18 l39 (.split 3 19 l40 (.split 3 20 l41 (.split 3 21 d399 (.split 3 22 l42 (.split 3 23 l43 (.dead 3))))))))))))))))))))))
noncomputable def d478 : Cert := (.split 12 0 l144 (.split 12 1 l436 (.split 12 3 l145 (.split 12 4 l146 (.split 12 5 l147 (.split 12 6 l148 (.split 12 7 l149 (.split 12 8 l150 (.split 12 9 l151 (.split 12 10 l152 (.split 12 11 l153 (.split 12 14 l154 (.split 12 15 l155 (.split 12 16 l437 (.split 12 17 l438 (.split 12 18 l156 (.split 12 19 l157 (.split 12 20 l158 (.split 12 21 l530 (.split 12 22 l159 (.split 12 23 l160 (.dead 12))))))))))))))))))))))
noncomputable def d489 : Cert := (.split 11 0 l128 (.split 11 2 l433 (.split 11 3 l129 (.split 11 4 l130 (.split 11 5 l131 (.split 11 6 l132 (.split 11 7 l133 (.split 11 8 l134 (.split 11 9 l135 (.split 11 10 l136 (.split 11 13 d478 (.split 11 14 l137 (.split 11 15 l138 (.split 11 16 l434 (.split 11 17 l435 (.split 11 18 l139 (.split 11 19 l140 (.split 11 20 l141 (.split 11 21 l529 (.split 11 22 l142 (.split 11 23 l143 (.dead 11))))))))))))))))))))))
noncomputable def d501 : Cert := (.split 10 0 l113 (.split 10 1 l429 (.split 10 3 l114 (.split 10 4 l115 (.split 10 5 l116 (.split 10 6 l117 (.split 10 7 l118 (.split 10 8 l119 (.split 10 9 l120 (.split 10 12 d489 (.split 10 13 l430 (.split 10 14 l121 (.split 10 15 l122 (.split 10 16 l431 (.split 10 17 l432 (.split 10 18 l123 (.split 10 19 l124 (.split 10 20 l125 (.split 10 21 l528 (.split 10 22 l126 (.split 10 23 l127 (.dead 10))))))))))))))))))))))
noncomputable def d514 : Cert := (.split 9 0 l99 (.split 9 2 l424 (.split 9 3 l100 (.split 9 4 l101 (.split 9 5 l102 (.split 9 6 l103 (.split 9 7 l104 (.split 9 8 l105 (.split 9 11 d501 (.split 9 12 l425 (.split 9 13 l426 (.split 9 14 l106 (.split 9 15 l107 (.split 9 16 l427 (.split 9 17 l428 (.split 9 18 l108 (.split 9 19 l109 (.split 9 20 l110 (.split 9 21 l527 (.split 9 22 l111 (.split 9 23 l112 (.dead 9))))))))))))))))))))))
noncomputable def d528 : Cert := (.split 8 0 l86 (.split 8 1 l418 (.split 8 3 l87 (.split 8 4 l88 (.split 8 5 l89 (.split 8 6 l90 (.split 8 7 l91 (.split 8 10 d514 (.split 8 11 l419 (.split 8 12 l420 (.split 8 13 l421 (.split 8 14 l92 (.split 8 15 l93 (.split 8 16 l422 (.split 8 17 l423 (.split 8 18 l94 (.split 8 19 l95 (.split 8 20 l96 (.split 8 21 l526 (.split 8 22 l97 (.split 8 23 l98 (.dead 8))))))))))))))))))))))
noncomputable def d543 : Cert := (.split 7 0 l74 (.split 7 2 l411 (.split 7 3 l75 (.split 7 4 l76 (.split 7 5 l77 (.split 7 6 l78 (.split 7 9 d528 (.split 7 10 l412 (.split 7 11 l413 (.split 7 12 l414 (.split 7 13 l415 (.split 7 14 l79 (.split 7 15 l80 (.split 7 16 l416 (.split 7 17 l417 (.split 7 18 l81 (.split 7 19 l82 (.split 7 20 l83 (.split 7 21 l525 (.split 7 22 l84 (.split 7 23 l85 (.dead 7))))))))))))))))))))))
noncomputable def d559 : Cert := (.split 6 0 l63 (.split 6 1 l403 (.split 6 3 l64 (.split 6 4 l65 (.split 6 5 l66 (.split 6 8 d543 (.split 6 9 l404 (.split 6 10 l405 (.split 6 11 l406 (.split 6 12 l407 (.split 6 13 l408 (.split 6 14 l67 (.split 6 15 l68 (.split 6 16 l409 (.split 6 17 l410 (.split 6 18 l69 (.split 6 19 l70 (.split 6 20 l71 (.split 6 21 l524 (.split 6 22 l72 (.split 6 23 l73 (.dead 6))))))))))))))))))))))
noncomputable def d576 : Cert := (.split 5 0 l53 (.split 5 2 l394 (.split 5 3 l54 (.split 5 4 l55 (.split 5 7 d559 (.split 5 8 l395 (.split 5 9 l396 (.split 5 10 l397 (.split 5 11 l398 (.split 5 12 l399 (.split 5 13 l400 (.split 5 14 l56 (.split 5 15 l57 (.split 5 16 l401 (.split 5 17 l402 (.split 5 18 l58 (.split 5 19 l59 (.split 5 20 l60 (.split 5 21 l523 (.split 5 22 l61 (.split 5 23 l62 (.dead 5))))))))))))))))))))))
noncomputable def d594 : Cert := (.split 4 0 l44 (.split 4 1 l513 (.split 4 3 l45 (.split 4 6 d576 (.split 4 7 l514 (.split 4 8 l515 (.split 4 9 l516 (.split 4 10 l517 (.split 4 11 l518 (.split 4 12 l519 (.split 4 13 l520 (.split 4 14 l46 (.split 4 15 l47 (.split 4 16 l521 (.split 4 17 l522 (.split 4 18 l48 (.split 4 19 l49 (.split 4 20 l50 (.split 4 21 (.leaf [3,5,6,2,0] [21,1,14,15,4] 0 0) (.split 4 22 l51 (.split 4 23 l52 (.dead 4))))))))))))))))))))))
noncomputable def d683 : Cert := (.split 12 0 l144 (.split 12 1 (.leaf [3,1,14,15,4,6,8,10,12] [21,22,0,5,7,9,11,13,2] 1 2) (.split 12 3 l145 (.split 12 4 l146 (.split 12 5 l147 (.split 12 6 l148 (.split 12 7 l149 (.split 12 8 l150 (.split 12 9 l151 (.split 12 10 l152 (.split 12 11 l153 (.split 12 14 l154 (.split 12 15 l155 (.split 12 16 (.leaf [3,1,14,15,4,6,8,10,12,16,17] [21,22,0,5,7,9,11,13,2] 1 2) (.split 12 17 (.leaf [3,1,14,15,4,6,8,10,12,17] [21,22,0,5,7,9,11,13,2] 1 2) (.split 12 18 l156 (.split 12 19 l157 (.split 12 20 l158 (.split 12 21 l530 (.split 12 22 l159 (.split 12 23 l160 (.dead 12))))))))))))))))))))))
noncomputable def d694 : Cert := (.split 11 0 l128 (.split 11 2 (.leaf [3,1,14,15,4,6,8,10,12,13] [21,22,0,5,7,9,11,2] 1 2) (.split 11 3 l129 (.split 11 4 l130 (.split 11 5 l131 (.split 11 6 l132 (.split 11 7 l133 (.split 11 8 l134 (.split 11 9 l135 (.split 11 10 l136 (.split 11 13 d683 (.split 11 14 l137 (.split 11 15 l138 (.split 11 16 (.leaf [3,1,14,15,4,6,8,10,12,13] [21,22,0,5,7,9,11,16] 1 2) (.split 11 17 (.leaf [3,1,14,15,4,6,8,10,12,13] [21,22,0,5,7,9,11,17,18] 1 2) (.split 11 18 l139 (.split 11 19 l140 (.split 11 20 l141 (.split 11 21 l529 (.split 11 22 l142 (.split 11 23 l143 (.dead 11))))))))))))))))))))))
noncomputable def d706 : Cert := (.split 10 0 l113 (.split 10 1 (.leaf [3,1,14,15,4,6,8,10] [21,22,0,5,7,9,11,12,2] 1 2) (.split 10 3 l114 (.split 10 4 l115 (.split 10 5 l116 (.split 10 6 l117 (.split 10 7 l118 (.split 10 8 l119 (.split 10 9 l120 (.split 10 12 d694 (.split 10 13 (.leaf [3,1,14,15,4,6,8,10,13] [21,22,0,5,7,9,11,12,2] 1 2) (.split 10 14 l121 (.split 10 15 l122 (.split 10 16 (.leaf [3,1,14,15,4,6,8,10,16,17] [21,22,0,5,7,9,11,12,2] 1 2) (.split 10 17 (.leaf [3,1,14,15,4,6,8,10,17] [21,22,0,5,7,9,11,12,2] 1 2) (.split 10 18 l123 (.split 10 19 l124 (.split 10 20 l125 (.split 10 21 l528 (.split 10 22 l126 (.split 10 23 l127 (.dead 10))))))))))))))))))))))
noncomputable def d719 : Cert := (.split 9 0 l99 (.split 9 2 (.leaf [3,1,14,15,4,6,8,10,11] [21,22,0,5,7,9,2] 1 2) (.split 9 3 l100 (.split 9 4 l101 (.split 9 5 l102 (.split 9 6 l103 (.split 9 7 l104 (.split 9 8 l105 (.split 9 11 d706 (.split 9 12 (.leaf [3,1,14,15,4,6,8,10,11] [21,22,0,5,7,9,12,2] 1 2) (.split 9 13 (.leaf [3,1,14,15,4,6,8,10,11] [21,22,0,5,7,9,13,2] 1 2) (.split 9 14 l106 (.split 9 15 l107 (.split 9 16 (.leaf [3,1,14,15,4,6,8,10,11] [21,22,0,5,7,9,16] 1 2) (.split 9 17 (.leaf [3,1,14,15,4,6,8,10,11] [21,22,0,5,7,9,17,18] 1 2) (.split 9 18 l108 (.split 9 19 l109 (.split 9 20 l110 (.split 9 21 l527 (.split 9 22 l111 (.split 9 23 l112 (.dead 9))))))))))))))))))))))
noncomputable def d733 : Cert := (.split 8 0 l86 (.split 8 1 (.leaf [3,1,14,15,4,6,8] [21,22,0,5,7,9,10,2] 1 2) (.split 8 3 l87 (.split 8 4 l88 (.split 8 5 l89 (.split 8 6 l90 (.split 8 7 l91 (.split 8 10 d719 (.split 8 11 (.leaf [3,1,14,15,4,6,8,11] [21,22,0,5,7,9,10,2] 1 2) (.split 8 12 (.leaf [3,1,14,15,4,6,8,12,13] [21,22,0,5,7,9,10,2] 1 2) (.split 8 13 (.leaf [3,1,14,15,4,6,8,13] [21,22,0,5,7,9,10,2] 1 2) (.split 8 14 l92 (.split 8 15 l93 (.split 8 16 (.leaf [3,1,14,15,4,6,8,16,17] [21,22,0,5,7,9,10,2] 1 2) (.split 8 17 (.leaf [3,1,14,15,4,6,8,17] [21,22,0,5,7,9,10,2] 1 2) (.split 8 18 l94 (.split 8 19 l95 (.split 8 20 l96 (.split 8 21 l526 (.split 8 22 l97 (.split 8 23 l98 (.dead 8))))))))))))))))))))))
noncomputable def d748 : Cert := (.split 7 0 l74 (.split 7 2 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,2] 1 2) (.split 7 3 l75 (.split 7 4 l76 (.split 7 5 l77 (.split 7 6 l78 (.split 7 9 d733 (.split 7 10 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,10,2] 1 2) (.split 7 11 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,11,12,2] 1 2) (.split 7 12 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,12,2] 1 2) (.split 7 13 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,13,2] 1 2) (.split 7 14 l79 (.split 7 15 l80 (.split 7 16 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,16] 1 2) (.split 7 17 (.leaf [3,1,14,15,4,6,8,9] [21,22,0,5,7,17,18] 1 2) (.split 7 18 l81 (.split 7 19 l82 (.split 7 20 l83 (.split 7 21 l525 (.split 7 22 l84 (.split 7 23 l85 (.dead 7))))))))))))))))))))))
noncomputable def d764 : Cert := (.split 6 0 l63 (.split 6 1 (.leaf [3,1,14,15,4,6] [21,22,0,5,7,8,2] 1 2) (.split 6 3 l64 (.split 6 4 l65 (.split 6 5 l66 (.split 6 8 d748 (.split 6 9 (.leaf [3,1,14,15,4,6,9] [21,22,0,5,7,8,2] 1 2) (.split 6 10 (.leaf [3,1,14,15,4,6,10,11] [21,22,0,5,7,8,2] 1 2) (.split 6 11 (.leaf [3,1,14,15,4,6,11] [21,22,0,5,7,8,2] 1 2) (.split 6 12 (.leaf [3,1,14,15,4,6,12,13] [21,22,0,5,7,8,2] 1 2) (.split 6 13 (.leaf [3,1,14,15,4,6,13] [21,22,0,5,7,8,2] 1 2) (.split 6 14 l67 (.split 6 15 l68 (.split 6 16 (.leaf [3,1,14,15,4,6,16,17] [21,22,0,5,7,8,2] 1 2) (.split 6 17 (.leaf [3,1,14,15,4,6,17] [21,22,0,5,7,8,2] 1 2) (.split 6 18 l69 (.split 6 19 l70 (.split 6 20 l71 (.split 6 21 l524 (.split 6 22 l72 (.split 6 23 l73 (.dead 6))))))))))))))))))))))
noncomputable def d781 : Cert := (.split 5 0 l53 (.split 5 2 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,2] 1 2) (.split 5 3 l54 (.split 5 4 l55 (.split 5 7 d764 (.split 5 8 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,8,2] 1 2) (.split 5 9 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,9,10,2] 1 2) (.split 5 10 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,10,2] 1 2) (.split 5 11 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,11,12,2] 1 2) (.split 5 12 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,12,2] 1 2) (.split 5 13 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,13,2] 1 2) (.split 5 14 l56 (.split 5 15 l57 (.split 5 16 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,16] 1 2) (.split 5 17 (.leaf [3,1,14,15,4,6,7] [21,22,0,5,17,18] 1 2) (.split 5 18 l58 (.split 5 19 l59 (.split 5 20 l60 (.split 5 21 l523 (.split 5 22 l61 (.split 5 23 l62 (.dead 5))))))))))))))))))))))
noncomputable def d831 : Cert := (.split 2 1 (.leaf [3,1,2] [21,22,0,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 3 l25 (.split 2 4 l26 (.split 2 5 l27 (.split 2 6 l28 (.split 2 7 l29 (.split 2 8 l30 (.split 2 9 l31 (.split 2 10 l32 (.split 2 11 l33 (.split 2 12 l34 (.split 2 13 l35 (.split 2 14 (.leaf [3,1,2,14] [21,22,0,5,6,7,8,9,10,11,12,13,16] 2 2) (.split 2 15 (.leaf [3,1,2,15] [21,22,0,5,6,7,8,9,10,11,12,13,16] 2 2) (.split 2 17 (.leaf [3,1,2,17] [21,22,0,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 18 (.leaf [3,1,2,18,19] [21,22,0,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 19 (.leaf [3,1,2,19] [21,22,0,5,6,7,8,9,10,11,12,13,16] 1 2) (.split 2 20 l445 (.split 2 21 l446 (.split 2 22 (.leaf [3,4,2,22,23] [21,1,14,15,0] 0 1) (.split 2 23 (.leaf [3,4,2,23] [21,1,14,15,0] 0 1) (.dead 2))))))))))))))))))))))
noncomputable def d919 : Cert := (.split 20 1 (.leaf [3,1,2,16,18,20] [21,22,0,5,6,7,8,9,10,11,12,13,17,19] 1 0) (.split 20 2 l270 (.split 20 3 l271 (.split 20 4 l272 (.split 20 5 l273 (.split 20 6 l274 (.split 20 7 l275 (.split 20 8 l276 (.split 20 9 l277 (.split 20 10 l278 (.split 20 11 l279 (.split 20 12 l280 (.split 20 13 l281 (.split 20 14 l487 (.split 20 15 l488 (.split 20 16 l282 (.split 20 17 l283 (.split 20 18 l284 (.split 20 19 l285 (.split 20 22 (.leaf [3,4,2,16,17,18,19,20,22,23] [21,1,14,15,0] 0 1) (.split 20 23 (.leaf [3,4,2,16,17,18,19,20,23] [21,1,14,15,0] 0 1) (.dead 20))))))))))))))))))))))
noncomputable def d922 : Cert := (.split 19 0 l504 (.split 19 2 l255 (.split 19 3 l256 (.split 19 4 l257 (.split 19 5 l258 (.split 19 6 l259 (.split 19 7 l260 (.split 19 8 l261 (.split 19 9 l262 (.split 19 10 l263 (.split 19 11 l264 (.split 19 12 l265 (.split 19 13 l266 (.split 19 14 l485 (.split 19 15 l486 (.split 19 16 l267 (.split 19 17 l268 (.split 19 18 l269 (.split 19 21 d919 (.split 19 22 (.leaf [3,4,2,16,17,18,19,22,23] [21,1,14,15,0] 0 1) (.split 19 23 (.leaf [3,4,2,16,17,18,19,23] [21,1,14,15,0] 0 1) (.dead 19))))))))))))))))))))))
noncomputable def d926 : Cert := (.split 18 1 (.leaf [3,1,2,16,18] [21,22,0,5,6,7,8,9,10,11,12,13,17,19,20] 1 2) (.split 18 2 l241 (.split 18 3 l242 (.split 18 4 l243 (.split 18 5 l244 (.split 18 6 l245 (.split 18 7 l246 (.split 18 8 l247 (.split 18 9 l248 (.split 18 10 l249 (.split 18 11 l250 (.split 18 12 l251 (.split 18 13 l252 (.split 18 14 l483 (.split 18 15 l484 (.split 18 16 l253 (.split 18 17 l254 (.split 18 20 d922 (.split 18 21 l501 (.split 18 22 (.leaf [3,4,2,16,17,18,22,23] [21,1,14,15,0] 0 1) (.split 18 23 (.leaf [3,4,2,16,17,18,23] [21,1,14,15,0] 0 1) (.dead 18))))))))))))))))))))))
noncomputable def d931 : Cert := (.split 17 0 (.leaf [3,1,2,16,18,19] [21,22,0,5,6,7,8,9,10,11,12,13,17] 1 2) (.split 17 2 l228 (.split 17 3 l229 (.split 17 4 l230 (.split 17 5 l231 (.split 17 6 l232 (.split 17 7 l233 (.split 17 8 l234 (.split 17 9 l235 (.split 17 10 l236 (.split 17 11 l237 (.split 17 12 l238 (.split 17 13 l239 (.split 17 14 l481 (.split 17 15 l482 (.split 17 16 l240 (.split 17 19 d926 (.split 17 20 (.leaf [3,1,2,16,18,19] [21,22,0,5,6,7,8,9,10,11,12,13,17,20] 1 2) (.split 17 21 (.leaf [3,1,2,16,18,19] [21,22,0,5,6,7,8,9,10,11,12,13,17] 1 0) (.split 17 22 (.leaf [3,4,2,16,17,22,23] [21,1,14,15,0] 0 1) (.split 17 23 (.leaf [3,4,2,16,17,23] [21,1,14,15,0] 0 1) (.dead 17))))))))))))))))))))))
noncomputable def d937 : Cert := (.split 16 1 (.leaf [3,1,2,16] [21,22,0,5,6,7,8,9,10,11,12,13,17,18] 1 2) (.split 16 2 l216 (.split 16 3 l217 (.split 16 4 l218 (.split 16 5 l219 (.split 16 6 l220 (.split 16 7 l221 (.split 16 8 l222 (.split 16 9 l223 (.split 16 10 l224 (.split 16 11 l225 (.split 16 12 l226 (.split 16 13 l227 (.split 16 14 (.leaf [3,1,2,16,14] [21,22,0,5,6,7,8,9,10,11,12,13,17,18] 2 2) (.split 16 15 (.leaf [3,1,2,16,15] [21,22,0,5,6,7,8,9,10,11,12,13,17,18] 2 2) (.split 16 18 d931 (.split 16 19 (.leaf [3,1,2,16,19] [21,22,0,5,6,7,8,9,10,11,12,13,17,18] 1 2) (.split 16 20 l477 (.split 16 21 l478 (.split 16 22 (.leaf [3,4,2,16,22,23] [21,1,14,15,0] 0 1) (.split 16 23 (.leaf [3,4,2,16,23] [21,1,14,15,0] 0 1) (.dead 16))))))))))))))))))))))
noncomputable def d944 : Cert := (.split 13 0 l161 (.split 13 3 l162 (.split 13 4 l163 (.split 13 5 l164 (.split 13 6 l165 (.split 13 7 l166 (.split 13 8 l167 (.split 13 9 l168 (.split 13 10 l169 (.split 13 11 l170 (.split 13 12 l171 (.split 13 14 l172 (.split 13 15 l173 (.split 13 16 d831 (.split 13 17 d937 (.split 13 18 l174 (.split 13 19 l175 (.split 13 20 l176 (.split 13 21 (.leaf [3,1,2,16,17] [21,22,0,5,6,7,8,9,10,11,12,13] 1 0) (.split 13 22 l177 (.split 13 23 l178 (.dead 13))))))))))))))))))))))
noncomputable def d964 : Cert := (.split 23 2 l319 (.split 23 3 d944 (.split 23 4 l320 (.split 23 5 l321 (.split 23 6 l322 (.split 23 7 l323 (.split 23 8 l324 (.split 23 9 l325 (.split 23 10 l326 (.split 23 11 l327 (.split 23 12 l328 (.split 23 13 l329 (.split 23 14 (.leaf [3,1,2,0] [21,22,23,14,15,4] 1 0) (.split 23 15 (.leaf [3,1,2,0] [21,22,23,15,4] 1 0) (.split 23 16 l330 (.split 23 17 l331 (.split 23 18 l332 (.split 23 19 l333 (.split 23 20 l334 (.split 23 21 l335 (.split 23 22 l336 (.dead 23))))))))))))))))))))))
noncomputable def d967 : Cert := (.split 4 0 l44 (.split 4 1 l513 (.split 4 3 l45 (.split 4 6 d781 (.split 4 7 l514 (.split 4 8 l515 (.split 4 9 l516 (.split 4 10 l517 (.split 4 11 l518 (.split 4 12 l519 (.split 4 13 l520 (.split 4 14 l46 (.split 4 15 l47 (.split 4 16 l521 (.split 4 17 l522 (.split 4 18 l48 (.split 4 19 l49 (.split 4 20 l50 (.split 4 21 d964 (.split 4 22 l51 (.split 4 23 l52 (.dead 4))))))))))))))))))))))
noncomputable def d970 : Cert := (.split 3 0 l36 (.split 3 2 l361 (.split 3 5 d594 (.split 3 6 l362 (.split 3 7 l363 (.split 3 8 l364 (.split 3 9 l365 (.split 3 10 l366 (.split 3 11 l367 (.split 3 12 l368 (.split 3 13 l369 (.split 3 14 l37 (.split 3 15 l38 (.split 3 16 l370 (.split 3 17 l371 (.split 3 18 l39 (.split 3 19 l40 (.split 3 20 l41 (.split 3 21 d967 (.split 3 22 l42 (.split 3 23 l43 (.dead 3))))))))))))))))))))))
noncomputable def d989 : Cert := (.split 0 2 (.leaf [3,1,14,15,4,5] [21,22,0,2] 1 2) (.split 0 4 d402 (.split 0 5 d970 (.split 0 6 (.leaf [3,1,14,15,4,5] [21,22,0,6,2] 1 2) (.split 0 7 (.leaf [3,1,14,15,4,5] [21,22,0,7,8,2] 1 2) (.split 0 8 (.leaf [3,1,14,15,4,5] [21,22,0,8,2] 1 2) (.split 0 9 (.leaf [3,1,14,15,4,5] [21,22,0,9,10,2] 1 2) (.split 0 10 (.leaf [3,1,14,15,4,5] [21,22,0,10,2] 1 2) (.split 0 11 (.leaf [3,1,14,15,4,5] [21,22,0,11,12,2] 1 2) (.split 0 12 (.leaf [3,1,14,15,4,5] [21,22,0,12,2] 1 2) (.split 0 13 (.leaf [3,1,14,15,4,5] [21,22,0,13,2] 1 2) (.split 0 14 l0 (.split 0 15 l1 (.split 0 16 (.leaf [3,1,14,15,4,5] [21,22,0,16] 1 2) (.split 0 17 (.leaf [3,1,14,15,4,5] [21,22,0,17,18] 1 2) (.split 0 18 l2 (.split 0 19 l3 (.split 0 20 l4 (.split 0 21 l5 (.split 0 22 l6 (.split 0 23 l7 (.dead 0))))))))))))))))))))))
noncomputable def d1008 : Cert := (.split 15 1 (.leaf [3,4,2,0] [21,1,14,15] 0 1) (.split 15 3 d22 (.split 15 4 d989 (.split 15 5 (.leaf [3,4,2,0] [21,1,14,15,5] 0 1) (.split 15 6 (.leaf [3,4,2,0] [21,1,14,15,6,7] 0 1) (.split 15 7 (.leaf [3,4,2,0] [21,1,14,15,7] 0 1) (.split 15 8 (.leaf [3,4,2,0] [21,1,14,15,8,9] 0 1) (.split 15 9 (.leaf [3,4,2,0] [21,1,14,15,9] 0 1) (.split 15 10 (.leaf [3,4,2,0] [21,1,14,15,10,11] 0 1) (.split 15 11 (.leaf [3,4,2,0] [21,1,14,15,11] 0 1) (.split 15 12 (.leaf [3,4,2,0] [21,1,14,15,12,13] 0 1) (.split 15 13 (.leaf [3,4,2,0] [21,1,14,15,13] 0 1) (.split 15 14 (.leaf [3,4,2,0] [21,1,14,15] 0 2) (.split 15 16 (.leaf [3,4,2,0] [21,1,14,15,16,17] 0 1) (.split 15 17 (.leaf [3,4,2,0] [21,1,14,15,17] 0 1) (.split 15 18 (.leaf [3,4,2,0] [21,1,14,15,18,19] 0 1) (.split 15 19 (.leaf [3,4,2,0] [21,1,14,15,19] 0 1) (.split 15 20 (.leaf [3,4,2,0] [21,1,14,15,20] 0 0) (.split 15 21 (.leaf [3,4,2,0] [21,1,14,15] 0 0) (.split 15 22 (.leaf [3,4,2,0] [21,1,14,15,22,23] 0 1) (.split 15 23 (.leaf [3,4,2,0] [21,1,14,15,23] 0 1) (.dead 15))))))))))))))))))))))
noncomputable def cert : Cert := d1008

set_option maxRecDepth 100000 in
theorem ok : chkTop 24 NN 3 21 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30932_aux

theorem PEqualNP.Outside.L_lib_30932 : let N : List (List ℕ) := [[1, 3], [2, 14], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30932_aux.sound 24 PEqualNP.Outside.L_lib_30932_aux.NN 3 21 PEqualNP.Outside.L_lib_30932_aux.arcs PEqualNP.Outside.L_lib_30932_aux.cert (by decide) PEqualNP.Outside.L_lib_30932_aux.ok
