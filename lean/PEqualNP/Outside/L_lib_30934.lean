import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30934_aux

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

def NN : List (List ℕ) := [[1, 3], [2, 7], [0, 13], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 1]]

def arcs : List ℕ := [1,3,34,39,64,77,97,100,130,133,161,166,193,194,226,232,256,265,290,298,320,331,354,364,384,386,416,430,449,463,480,496,513,529,544,562,577,595,608,628,641,661,672,673]

noncomputable def l0 : Cert := (.leaf [4,2,13,14,1] [15,0,7,8] 1 1)
noncomputable def l1 : Cert := (.leaf [4,2,13,14,1] [15,0,8] 1 1)
noncomputable def l2 : Cert := (.leaf [4,2,13,14,1] [15,0,9,10] 1 1)
noncomputable def l3 : Cert := (.leaf [4,2,13,14,1] [15,0,10] 1 1)
noncomputable def l4 : Cert := (.leaf [4,2,13,14,1] [15,0,11,12] 1 1)
noncomputable def l5 : Cert := (.leaf [4,2,13,14,1] [15,0,12] 1 1)
noncomputable def l6 : Cert := (.leaf [4,2,13,14,1] [15,0] 1 0)
noncomputable def l7 : Cert := (.leaf [4,2,13,14,1] [15,0,16,17] 1 1)
noncomputable def l8 : Cert := (.leaf [4,2,13,14,1] [15,0,17] 1 1)
noncomputable def l9 : Cert := (.leaf [4,2,13,14,1] [15,0,18,19] 1 1)
noncomputable def l10 : Cert := (.leaf [4,2,13,14,1] [15,0,19] 1 1)
noncomputable def l11 : Cert := (.leaf [4,2,13,14,1] [15,0,20,21] 1 1)
noncomputable def l12 : Cert := (.leaf [4,2,13,14,1] [15,0,21] 1 1)
noncomputable def l24 : Cert := (.leaf [4,2,3] [15,0,1,7,8] 0 1)
noncomputable def l25 : Cert := (.leaf [4,2] [15,0,1,7,8] 0 1)
noncomputable def l26 : Cert := (.leaf [4,2,5,6] [15,0,1,7,8] 1 1)
noncomputable def l27 : Cert := (.leaf [4,2,6] [15,0,1,7,8] 1 1)
noncomputable def l28 : Cert := (.leaf [4,2,9] [15,0,1,7,8] 1 1)
noncomputable def l29 : Cert := (.leaf [4,2,10,11] [15,0,1,7,8] 1 1)
noncomputable def l30 : Cert := (.leaf [4,2,11] [15,0,1,7,8] 1 1)
noncomputable def l31 : Cert := (.leaf [4,2,12] [15,0,1,7,8] 1 1)
noncomputable def l46 : Cert := (.leaf [4,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l47 : Cert := (.leaf [4,3] [15,0,1,2] 0 1)
noncomputable def l48 : Cert := (.leaf [4,7,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l49 : Cert := (.leaf [4,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l50 : Cert := (.leaf [4,9,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l51 : Cert := (.leaf [4,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l52 : Cert := (.leaf [4,11,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l53 : Cert := (.leaf [4,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l54 : Cert := (.leaf [4,17,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l55 : Cert := (.leaf [4,18,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l56 : Cert := (.leaf [4,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l57 : Cert := (.leaf [4,20,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l58 : Cert := (.leaf [4,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l59 : Cert := (.leaf [4,5,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l60 : Cert := (.leaf [4,5,3] [15,0,1,2] 0 1)
noncomputable def l61 : Cert := (.leaf [4,5] [15,0,1,2] 0 1)
noncomputable def l62 : Cert := (.leaf [4,5,7,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l63 : Cert := (.leaf [4,5,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l64 : Cert := (.leaf [4,5,9,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l65 : Cert := (.leaf [4,5,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l66 : Cert := (.leaf [4,5,11,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l67 : Cert := (.leaf [4,5,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l68 : Cert := (.leaf [4,5,17,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l69 : Cert := (.leaf [4,5,18,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l70 : Cert := (.leaf [4,5,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l71 : Cert := (.leaf [4,5,20,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l72 : Cert := (.leaf [4,5,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l73 : Cert := (.leaf [4,5,6,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l74 : Cert := (.leaf [4,5,6,3] [15,0,1,2] 0 1)
noncomputable def l75 : Cert := (.leaf [4,5,6] [15,0,1,2] 0 1)
noncomputable def l76 : Cert := (.leaf [4,5,6] [15,0,1,2] 1 1)
noncomputable def l77 : Cert := (.leaf [4,5,6,7,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l78 : Cert := (.leaf [4,5,6,8,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l79 : Cert := (.leaf [4,5,6,9,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l80 : Cert := (.leaf [4,5,6,10,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l81 : Cert := (.leaf [4,5,6,11,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l82 : Cert := (.leaf [4,5,6,12,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l83 : Cert := (.leaf [4,5,6,17,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l84 : Cert := (.leaf [4,5,6,18,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l85 : Cert := (.leaf [4,5,6,19,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l86 : Cert := (.leaf [4,5,6,20,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l87 : Cert := (.leaf [4,5,6,21,0,3] [15,16,1,2,13,14] 0 2)
noncomputable def l175 : Cert := (.leaf [4,2,13] [15,0,1,7,8] 1 1)
noncomputable def l176 : Cert := (.leaf [4,2,13,3] [15,0,1,7,8] 0 1)
noncomputable def l177 : Cert := (.leaf [4,2,13] [15,0,1,7,8] 0 1)
noncomputable def l178 : Cert := (.leaf [4,2,13,5,6] [15,0,1,7,8] 1 1)
noncomputable def l179 : Cert := (.leaf [4,2,13,6] [15,0,1,7,8] 1 1)
noncomputable def l180 : Cert := (.leaf [4,2,13,9] [15,0,1,7,8] 1 1)
noncomputable def l181 : Cert := (.leaf [4,2,13,10,11] [15,0,1,7,8] 1 1)
noncomputable def l182 : Cert := (.leaf [4,2,13,11] [15,0,1,7,8] 1 1)
noncomputable def l183 : Cert := (.leaf [4,2,13,12] [15,0,1,7,8] 1 1)
noncomputable def l184 : Cert := (.leaf [4,2,13,14] [15,0,1,7,8] 1 1)
noncomputable def l185 : Cert := (.leaf [4,2,13,14,3] [15,0,1,7,8] 0 1)
noncomputable def l186 : Cert := (.leaf [4,2,13,14] [15,0,1,7,8] 0 1)
noncomputable def l187 : Cert := (.leaf [4,2,13,14,5,6] [15,0,1,7,8] 1 1)
noncomputable def l188 : Cert := (.leaf [4,2,13,14,6] [15,0,1,7,8] 1 1)
noncomputable def l189 : Cert := (.leaf [4,2,13,14,9] [15,0,1,7,8] 1 1)
noncomputable def l190 : Cert := (.leaf [4,2,13,14,10,11] [15,0,1,7,8] 1 1)
noncomputable def l191 : Cert := (.leaf [4,2,13,14,11] [15,0,1,7,8] 1 1)
noncomputable def l192 : Cert := (.leaf [4,2,13,14,12] [15,0,1,7,8] 1 1)
noncomputable def l193 : Cert := (.leaf [4,2,13,14] [15,0,1,7,8] 2 1)
noncomputable def l257 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,2,13,14] 2 0)
noncomputable def l258 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,6,2,13,14] 2 0)
noncomputable def l259 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,9,2,13,14] 2 0)
noncomputable def l260 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,10,11,2,13,14] 2 0)
noncomputable def l261 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,11,2,13,14] 2 0)
noncomputable def l262 : Cert := (.leaf [4,5,1,7,8,0] [15,16,17,18,19,20,21,12,2,13,14] 2 0)
noncomputable def l263 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21,13,14] 1 0)
noncomputable def l264 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21,14] 1 0)
noncomputable def l265 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 0)
noncomputable def l266 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 1)
noncomputable def l267 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 2)
noncomputable def l268 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 3)
noncomputable def l269 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 4)
noncomputable def l270 : Cert := (.leaf [4,2,0,1] [15,16,17,18,19,20,21] 1 5)
noncomputable def l285 : Cert := (.leaf [4,1,7,8,9,10,11,12] [15,0,3,5,6,2] 0 1)
noncomputable def l286 : Cert := (.leaf [4,13,14,1,7,8,9,10,11,12] [15,0,3,5,6,2] 0 1)
noncomputable def l287 : Cert := (.leaf [4,14,1,7,8,9,10,11,12] [15,0,3,5,6,2] 0 1)
noncomputable def l288 : Cert := (.leaf [4,16,1,7,8,9,10,11,12] [15,0,3,5,6,2] 0 1)
noncomputable def l289 : Cert := (.leaf [4,2,13,14,1] [15,0,3,5] 1 0)
noncomputable def l290 : Cert := (.leaf [4,2,13,14,1] [15,0,3,5,16,17] 1 1)
noncomputable def l291 : Cert := (.leaf [4,2,13,14,1] [15,0,3,5,6] 1 0)
noncomputable def l292 : Cert := (.leaf [4,2,13,14,1] [15,0,3,5,6,16,17] 1 1)
noncomputable def l299 : Cert := (.leaf [4,6,1,7,8,9,10,11,12] [15,0,3,5,2] 0 1)
noncomputable def l300 : Cert := (.leaf [4,6,1,7,8,9,10,11,12] [15,0,3,5,13] 0 1)
noncomputable def l301 : Cert := (.leaf [4,6,1,7,8,9,10,11,12] [15,0,3,5,14] 0 0)
noncomputable def l302 : Cert := (.leaf [4,2,1] [15,0,3,5,6,13] 1 1)
noncomputable def l303 : Cert := (.leaf [4,2,7] [15,0,3,5,6,13] 1 1)
noncomputable def l304 : Cert := (.leaf [4,2,8,9] [15,0,3,5,6,13] 1 1)
noncomputable def l305 : Cert := (.leaf [4,2,14,1] [15,0,3,5,6,13] 1 1)
noncomputable def l307 : Cert := (.leaf [4,2,16,1] [15,0,3,5,6,13] 1 1)
noncomputable def l308 : Cert := (.leaf [4,2,17,18,1] [15,0,3,5,6,13] 1 1)
noncomputable def l309 : Cert := (.leaf [4,2,18,1] [15,0,3,5,6,13] 1 1)
noncomputable def l310 : Cert := (.leaf [4,2,19,20,1] [15,0,3,5,6,13] 1 1)
noncomputable def l311 : Cert := (.leaf [4,2,20,1] [15,0,3,5,6,13] 1 1)
noncomputable def l312 : Cert := (.leaf [4,2,21,1] [15,0,3,5,6,13] 1 1)
noncomputable def l340 : Cert := (.leaf [4,2,13,1] [15,0,3,5,6,14] 1 0)
noncomputable def l341 : Cert := (.leaf [4,2,13,7] [15,0,3,5,6,14] 1 0)
noncomputable def l342 : Cert := (.leaf [4,2,13,8,9] [15,0,3,5,6,14] 1 0)
noncomputable def l343 : Cert := (.leaf [4,2,13,16,1] [15,0,3,5,6,14] 1 0)
noncomputable def l344 : Cert := (.leaf [4,2,13,17,18,1] [15,0,3,5,6,14] 1 0)
noncomputable def l345 : Cert := (.leaf [4,2,13,18,1] [15,0,3,5,6,14] 1 0)
noncomputable def l346 : Cert := (.leaf [4,2,13,19,20,1] [15,0,3,5,6,14] 1 0)
noncomputable def l347 : Cert := (.leaf [4,2,13,20,1] [15,0,3,5,6,14] 1 0)
noncomputable def l348 : Cert := (.leaf [4,2,13,21,1] [15,0,3,5,6,14] 1 0)
noncomputable def l349 : Cert := (.leaf [4,5,6,14,7,8,9,10,11,12] [15,0,1,2] 0 1)
noncomputable def l350 : Cert := (.leaf [4,5,6,14,8,9,10,11,12] [15,0,1,2] 0 1)
noncomputable def l393 : Cert := (.leaf [4,2,13,14,16,17,18,19,20,21] [15,0,1,7,8] 0 1)
noncomputable def l394 : Cert := (.leaf [4,5,6,14,16,17,18,19,20,21,7,8,9,10,11,12] [15,0,1,2] 0 1)
noncomputable def l395 : Cert := (.leaf [4,5,6,14,16,17,18,19,20,21,8,9,10,11,12] [15,0,1,2] 0 1)
noncomputable def d20 : Cert := (.split 0 2 (.leaf [4,2,0] [15,16,1,7,8,9,10,11,12,3] 1 2) (.split 0 4 (.leaf [4,2,0] [15,16,1,7,8,9,10,11,12,3] 0 2) (.split 0 5 (.leaf [4,2,0,5,6] [15,16,1,7,8,9,10,11,12,3] 1 2) (.split 0 6 (.leaf [4,2,0,6] [15,16,1,7,8,9,10,11,12,3] 1 2) (.split 0 7 l0 (.split 0 8 l1 (.split 0 9 l2 (.split 0 10 l3 (.split 0 11 l4 (.split 0 12 l5 (.split 0 13 (.leaf [4,2,0,13] [15,16,1,7,8,9,10,11,12,3] 2 2) (.split 0 14 (.leaf [4,5,1,7,8,9,10,11,12,3] [15,0,14] 2 0) (.split 0 15 l6 (.split 0 16 l7 (.split 0 17 l8 (.split 0 18 l9 (.split 0 19 l10 (.split 0 20 l11 (.split 0 21 l12 (.dead 0))))))))))))))))))))
noncomputable def d46 : Cert := (.split 5 0 l59 (.split 5 2 l299 (.split 5 3 l60 (.split 5 4 l61 (.split 5 7 l62 (.split 5 8 l63 (.split 5 9 l64 (.split 5 10 l65 (.split 5 11 l66 (.split 5 12 l67 (.split 5 13 l300 (.split 5 14 l301 (.split 5 15 l289 (.split 5 16 l290 (.split 5 17 l68 (.split 5 18 l69 (.split 5 19 l70 (.split 5 20 l71 (.split 5 21 l72 (.dead 5))))))))))))))))))))
noncomputable def d84 : Cert := (.split 2 1 l302 (.split 2 3 l24 (.split 2 4 l25 (.split 2 5 l26 (.split 2 6 l27 (.split 2 7 l303 (.split 2 8 l304 (.split 2 9 l28 (.split 2 10 l29 (.split 2 11 l30 (.split 2 12 l31 (.split 2 14 l305 (.split 2 15 (.leaf [4,5,6,13,0] [15,16,1,2] 0 0) (.split 2 16 l307 (.split 2 17 l308 (.split 2 18 l309 (.split 2 19 l310 (.split 2 20 l311 (.split 2 21 l312 (.dead 2))))))))))))))))))))
noncomputable def d129 : Cert := (.split 21 2 l257 (.split 21 3 (.leaf [4,2,0] [15,16,17,18,19,20,21,3,5,6,14] 0 0) (.split 21 4 l393 (.split 21 5 (.leaf [4,2,0] [15,16,17,18,19,20,21,5,6,14] 0 0) (.split 21 6 l258 (.split 21 7 l394 (.split 21 8 l395 (.split 21 9 l259 (.split 21 10 l260 (.split 21 11 l261 (.split 21 12 l262 (.split 21 13 l263 (.split 21 14 l264 (.split 21 15 l265 (.split 21 16 l266 (.split 21 17 l267 (.split 21 18 l268 (.split 21 19 l269 (.split 21 20 l270 (.dead 21))))))))))))))))))))
noncomputable def d135 : Cert := (.split 14 0 (.leaf [4,5,6,14,0] [15,16,1,2,13] 0 0) (.split 14 2 l184 (.split 14 3 l185 (.split 14 4 l186 (.split 14 5 l187 (.split 14 6 l188 (.split 14 7 l349 (.split 14 8 l350 (.split 14 9 l189 (.split 14 10 l190 (.split 14 11 l191 (.split 14 12 l192 (.split 14 13 l193 (.split 14 16 d129 (.split 14 17 (.leaf [4,5,6,14,17,0] [15,16,1,2,13] 0 0) (.split 14 18 (.leaf [4,5,6,14,18,19,0] [15,16,1,2,13] 0 0) (.split 14 19 (.leaf [4,5,6,14,19,0] [15,16,1,2,13] 0 0) (.split 14 20 (.leaf [4,5,6,14,20,21,0] [15,16,1,2,13] 0 0) (.split 14 21 (.leaf [4,5,6,14,21,0] [15,16,1,2,13] 0 0) (.dead 14))))))))))))))))))))
noncomputable def d142 : Cert := (.split 13 1 l340 (.split 13 2 l175 (.split 13 3 l176 (.split 13 4 l177 (.split 13 5 l178 (.split 13 6 l179 (.split 13 7 l341 (.split 13 8 l342 (.split 13 9 l180 (.split 13 10 l181 (.split 13 11 l182 (.split 13 12 l183 (.split 13 15 d135 (.split 13 16 l343 (.split 13 17 l344 (.split 13 18 l345 (.split 13 19 l346 (.split 13 20 l347 (.split 13 21 l348 (.dead 13))))))))))))))))))))
noncomputable def d150 : Cert := (.split 6 0 l73 (.split 6 3 l74 (.split 6 4 l75 (.split 6 5 l76 (.split 6 7 l77 (.split 6 8 l78 (.split 6 9 l79 (.split 6 10 l80 (.split 6 11 l81 (.split 6 12 l82 (.split 6 13 d84 (.split 6 14 d142 (.split 6 15 l291 (.split 6 16 l292 (.split 6 17 l83 (.split 6 18 l84 (.split 6 19 l85 (.split 6 20 l86 (.split 6 21 l87 (.dead 6))))))))))))))))))))
noncomputable def d157 : Cert := (.split 4 0 l46 (.split 4 1 l285 (.split 4 3 l47 (.split 4 6 d46 (.split 4 7 l48 (.split 4 8 l49 (.split 4 9 l50 (.split 4 10 l51 (.split 4 11 l52 (.split 4 12 l53 (.split 4 13 l286 (.split 4 14 l287 (.split 4 15 d150 (.split 4 16 l288 (.split 4 17 l54 (.split 4 18 l55 (.split 4 19 l56 (.split 4 20 l57 (.split 4 21 l58 (.dead 4))))))))))))))))))))
noncomputable def d180 : Cert := (.split 5 0 l59 (.split 5 2 l299 (.split 5 3 l60 (.split 5 4 l61 (.split 5 7 l62 (.split 5 8 l63 (.split 5 9 l64 (.split 5 10 l65 (.split 5 11 l66 (.split 5 12 l67 (.split 5 13 l300 (.split 5 14 l301 (.split 5 15 l289 (.split 5 16 l290 (.split 5 17 l68 (.split 5 18 l69 (.split 5 19 l70 (.split 5 20 l71 (.split 5 21 l72 (.dead 5))))))))))))))))))))
noncomputable def d218 : Cert := (.split 2 1 l302 (.split 2 3 l24 (.split 2 4 l25 (.split 2 5 l26 (.split 2 6 l27 (.split 2 7 l303 (.split 2 8 l304 (.split 2 9 l28 (.split 2 10 l29 (.split 2 11 l30 (.split 2 12 l31 (.split 2 14 l305 (.split 2 15 (.leaf [4,5,6,13,0] [15,16,1,2] 1 0) (.split 2 16 l307 (.split 2 17 l308 (.split 2 18 l309 (.split 2 19 l310 (.split 2 20 l311 (.split 2 21 l312 (.dead 2))))))))))))))))))))
noncomputable def d263 : Cert := (.split 21 2 l257 (.split 21 3 (.leaf [4,2,0,1] [15,16,17,18,19,20,21,3,5,6,14] 1 0) (.split 21 4 l393 (.split 21 5 (.leaf [4,2,0,1] [15,16,17,18,19,20,21,5,6,14] 1 0) (.split 21 6 l258 (.split 21 7 l394 (.split 21 8 l395 (.split 21 9 l259 (.split 21 10 l260 (.split 21 11 l261 (.split 21 12 l262 (.split 21 13 l263 (.split 21 14 l264 (.split 21 15 l265 (.split 21 16 l266 (.split 21 17 l267 (.split 21 18 l268 (.split 21 19 l269 (.split 21 20 l270 (.dead 21))))))))))))))))))))
noncomputable def d269 : Cert := (.split 14 0 (.leaf [4,5,6,14,0] [15,16,1,2,13] 1 0) (.split 14 2 l184 (.split 14 3 l185 (.split 14 4 l186 (.split 14 5 l187 (.split 14 6 l188 (.split 14 7 l349 (.split 14 8 l350 (.split 14 9 l189 (.split 14 10 l190 (.split 14 11 l191 (.split 14 12 l192 (.split 14 13 l193 (.split 14 16 d263 (.split 14 17 (.leaf [4,5,6,14,17,0] [15,16,1,2,13] 1 0) (.split 14 18 (.leaf [4,5,6,14,18,19,0] [15,16,1,2,13] 1 0) (.split 14 19 (.leaf [4,5,6,14,19,0] [15,16,1,2,13] 1 0) (.split 14 20 (.leaf [4,5,6,14,20,21,0] [15,16,1,2,13] 1 0) (.split 14 21 (.leaf [4,5,6,14,21,0] [15,16,1,2,13] 1 0) (.dead 14))))))))))))))))))))
noncomputable def d276 : Cert := (.split 13 1 l340 (.split 13 2 l175 (.split 13 3 l176 (.split 13 4 l177 (.split 13 5 l178 (.split 13 6 l179 (.split 13 7 l341 (.split 13 8 l342 (.split 13 9 l180 (.split 13 10 l181 (.split 13 11 l182 (.split 13 12 l183 (.split 13 15 d269 (.split 13 16 l343 (.split 13 17 l344 (.split 13 18 l345 (.split 13 19 l346 (.split 13 20 l347 (.split 13 21 l348 (.dead 13))))))))))))))))))))
noncomputable def d284 : Cert := (.split 6 0 l73 (.split 6 3 l74 (.split 6 4 l75 (.split 6 5 l76 (.split 6 7 l77 (.split 6 8 l78 (.split 6 9 l79 (.split 6 10 l80 (.split 6 11 l81 (.split 6 12 l82 (.split 6 13 d218 (.split 6 14 d276 (.split 6 15 l291 (.split 6 16 l292 (.split 6 17 l83 (.split 6 18 l84 (.split 6 19 l85 (.split 6 20 l86 (.split 6 21 l87 (.dead 6))))))))))))))))))))
noncomputable def d291 : Cert := (.split 4 0 l46 (.split 4 1 l285 (.split 4 3 l47 (.split 4 6 d180 (.split 4 7 l48 (.split 4 8 l49 (.split 4 9 l50 (.split 4 10 l51 (.split 4 11 l52 (.split 4 12 l53 (.split 4 13 l286 (.split 4 14 l287 (.split 4 15 d284 (.split 4 16 l288 (.split 4 17 l54 (.split 4 18 l55 (.split 4 19 l56 (.split 4 20 l57 (.split 4 21 l58 (.dead 4))))))))))))))))))))
noncomputable def d308 : Cert := (.split 0 2 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,2] 0 1) (.split 0 4 d157 (.split 0 5 d291 (.split 0 6 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,6,2] 0 1) (.split 0 7 l0 (.split 0 8 l1 (.split 0 9 l2 (.split 0 10 l3 (.split 0 11 l4 (.split 0 12 l5 (.split 0 13 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,13] 0 1) (.split 0 14 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,14] 0 0) (.split 0 15 l6 (.split 0 16 l7 (.split 0 17 l8 (.split 0 18 l9 (.split 0 19 l10 (.split 0 20 l11 (.split 0 21 l12 (.dead 0))))))))))))))))))))
noncomputable def d325 : Cert := (.split 3 0 (.leaf [4,2,13,14,1] [15,0,3] 1 1) (.split 3 2 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,3,2] 0 1) (.split 3 5 d308 (.split 3 6 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,3,6,2] 0 1) (.split 3 7 (.leaf [4,2,13,14,1] [15,0,3,7,8] 1 1) (.split 3 8 (.leaf [4,2,13,14,1] [15,0,3,8] 1 1) (.split 3 9 (.leaf [4,2,13,14,1] [15,0,3,9,10] 1 1) (.split 3 10 (.leaf [4,2,13,14,1] [15,0,3,10] 1 1) (.split 3 11 (.leaf [4,2,13,14,1] [15,0,3,11,12] 1 1) (.split 3 12 (.leaf [4,2,13,14,1] [15,0,3,12] 1 1) (.split 3 13 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,3,13] 0 1) (.split 3 14 (.leaf [4,5,1,7,8,9,10,11,12] [15,0,3,14] 0 0) (.split 3 15 (.leaf [4,2,13,14,1] [15,0,3] 1 0) (.split 3 16 (.leaf [4,2,13,14,1] [15,0,3,16,17] 1 1) (.split 3 17 (.leaf [4,2,13,14,1] [15,0,3,17] 1 1) (.split 3 18 (.leaf [4,2,13,14,1] [15,0,3,18,19] 1 1) (.split 3 19 (.leaf [4,2,13,14,1] [15,0,3,19] 1 1) (.split 3 20 (.leaf [4,2,13,14,1] [15,0,3,20,21] 1 1) (.split 3 21 (.leaf [4,2,13,14,1] [15,0,3,21] 1 1) (.dead 3))))))))))))))))))))
noncomputable def d342 : Cert := (.split 12 1 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 2) (.split 12 3 d20 (.split 12 4 d325 (.split 12 5 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,5] 0 2) (.split 12 6 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,6] 0 2) (.split 12 7 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 3) (.split 12 8 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 4) (.split 12 9 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 5) (.split 12 10 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 6) (.split 12 11 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 7) (.split 12 13 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,13,14] 0 2) (.split 12 14 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,14] 0 2) (.split 12 15 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 0) (.split 12 16 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12] 0 1) (.split 12 17 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,17,18] 0 2) (.split 12 18 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,18] 0 2) (.split 12 19 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,19,20] 0 2) (.split 12 20 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,20] 0 2) (.split 12 21 (.leaf [4,2,0,3] [15,16,1,7,8,9,10,11,12,21] 0 2) (.dead 12))))))))))))))))))))
noncomputable def cert : Cert := d342

set_option maxRecDepth 100000 in
theorem ok : chkTop 22 NN 4 15 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30934_aux

theorem PEqualNP.Outside.L_lib_30934 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 13], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30934_aux.sound 22 PEqualNP.Outside.L_lib_30934_aux.NN 4 15 PEqualNP.Outside.L_lib_30934_aux.arcs PEqualNP.Outside.L_lib_30934_aux.cert (by decide) PEqualNP.Outside.L_lib_30934_aux.ok
