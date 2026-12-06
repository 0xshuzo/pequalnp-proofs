import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30065_aux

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

def NN : List (List ℕ) := [[5, 6], [2, 3], [3, 9], [10, 12], [0, 6], [6, 7], [1, 2], [1, 8], [1, 6], [3, 11], [4, 14], [3, 10], [10, 13], [4, 10], [0, 4]]

def arcs : List ℕ := [5,6,34,35,67,73,106,108,128,134,166,167,193,194,225,232,257,262,291,299,324,334,355,362,394,397,420,426,448,452]

noncomputable def l0 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,2,9,11] 0 0)
noncomputable def l1 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,9,11] 0 0)
noncomputable def l2 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0] 0 0)
noncomputable def l3 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,11] 0 0)
noncomputable def l4 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0] 0 1)
noncomputable def l18 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5] 0 2)
noncomputable def l19 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,2,9,11] 0 0)
noncomputable def l20 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,9,11] 0 0)
noncomputable def l21 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5] 0 0)
noncomputable def l22 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,11] 0 0)
noncomputable def l23 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5] 0 1)
noncomputable def l29 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7] 0 2)
noncomputable def l30 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,2,9,11] 0 0)
noncomputable def l31 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7] 0 3)
noncomputable def l32 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,9,11] 0 0)
noncomputable def l33 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7] 0 0)
noncomputable def l34 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,11] 0 0)
noncomputable def l35 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7] 0 1)
noncomputable def l36 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8] 0 2)
noncomputable def l37 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8,2,9,11] 0 0)
noncomputable def l38 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8] 0 3)
noncomputable def l39 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8] 0 4)
noncomputable def l40 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8,9,11] 0 0)
noncomputable def l41 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8] 0 0)
noncomputable def l42 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8,11] 0 0)
noncomputable def l43 : Cert := (.leaf [6,1,3,12,13,4] [10,14,0,5,7,8] 0 1)
noncomputable def l44 : Cert := (.leaf [6,2,9] [10,4,0,5,7,1,3] 1 0)
noncomputable def l45 : Cert := (.leaf [6,2,9,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l46 : Cert := (.leaf [6,2,9] [10,4,0,5,7,1,3] 0 0)
noncomputable def l47 : Cert := (.leaf [6,2,9,8] [10,4,0,5,7,1,3] 0 0)
noncomputable def l48 : Cert := (.leaf [6,2,9,12,13,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l49 : Cert := (.leaf [6,2,9,13,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l50 : Cert := (.leaf [6,1,3,12,13,4] [10,2,9,11] 0 0)
noncomputable def l51 : Cert := (.leaf [6,1,3,12,13,4] [10,9,11] 0 0)
noncomputable def l52 : Cert := (.leaf [6,1,3,12,13,4] [10,11] 0 0)
noncomputable def l53 : Cert := (.leaf [6,2,9,11] [10,4,0,5,7,1,3] 1 0)
noncomputable def l54 : Cert := (.leaf [6,2,9,11,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l55 : Cert := (.leaf [6,2,9,11] [10,4,0,5,7,1,3] 0 0)
noncomputable def l56 : Cert := (.leaf [6,2,9,11,8] [10,4,0,5,7,1,3] 0 0)
noncomputable def l57 : Cert := (.leaf [6,2,9,11] [10,4,0,5,7,1,3] 2 0)
noncomputable def l58 : Cert := (.leaf [6,2,9,11,12,13,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l59 : Cert := (.leaf [6,2,9,11,13,4] [10,14,0,5,7,1,3] 0 0)
noncomputable def l60 : Cert := (.leaf [6,1,3,12,13,4] [10,14,2,9,11] 0 0)
noncomputable def l61 : Cert := (.leaf [6,1,3,12,13,4] [10,14,9,11] 0 0)
noncomputable def l62 : Cert := (.leaf [6,1,3,12,13,4] [10,14] 0 0)
noncomputable def l63 : Cert := (.leaf [6,1,3,12,13,4] [10,14,11] 0 0)
noncomputable def l64 : Cert := (.leaf [6,1,4] [10,14,0,3] 0 0)
noncomputable def l65 : Cert := (.leaf [6,1,4] [10,14,0,12] 0 0)
noncomputable def l66 : Cert := (.leaf [6,1,4] [10,14,0,13] 0 0)
noncomputable def l72 : Cert := (.leaf [6,1,4] [10,14,0,5,3] 0 0)
noncomputable def l73 : Cert := (.leaf [6,1,4] [10,14,0,5,12] 0 0)
noncomputable def l74 : Cert := (.leaf [6,1,4] [10,14,0,5,13] 0 0)
noncomputable def l81 : Cert := (.leaf [6,1,4] [10,3] 0 0)
noncomputable def l82 : Cert := (.leaf [6,1,4] [10,12] 0 0)
noncomputable def l83 : Cert := (.leaf [6,1,4] [10,13] 0 0)
noncomputable def l90 : Cert := (.leaf [6,2,3,12,13] [10,4,0,5,7,1] 1 1)
noncomputable def l91 : Cert := (.leaf [6,2,3,12,13] [10,4,0,5,7,1] 2 1)
noncomputable def l92 : Cert := (.leaf [6,2,3,12,13] [10,4,0,5,7,1] 0 1)
noncomputable def l93 : Cert := (.leaf [6,2,3,12,13,8] [10,4,0,5,7,1] 0 1)
noncomputable def l94 : Cert := (.leaf [6,2,3,12,13,9] [10,4,0,5,7,1] 2 1)
noncomputable def l95 : Cert := (.leaf [6,2,3,12,13,11] [10,4,0,5,7,1] 2 1)
noncomputable def l96 : Cert := (.leaf [6,2,3,12,13] [10,4,0,5,7,1] 3 1)
noncomputable def l97 : Cert := (.leaf [6,1,4] [10,14,3] 0 0)
noncomputable def l98 : Cert := (.leaf [6,1,4] [10,14,12] 0 0)
noncomputable def l99 : Cert := (.leaf [6,1,4] [10,14,13] 0 0)
noncomputable def l103 : Cert := (.leaf [6,1,2,9,11] [10,4,0,5,7,8] 1 1)
noncomputable def l104 : Cert := (.leaf [6,1,3,12] [10,4,0,5,7,8] 1 1)
noncomputable def l105 : Cert := (.leaf [6,1,3,12,13] [10,4,0,5,7,8] 1 1)
noncomputable def l110 : Cert := (.leaf [6,2,9,11,7,4] [10,14,0,5,1,3] 0 0)
noncomputable def l112 : Cert := (.leaf [6,2,3,12,13,7,8] [10,4,0,5,1] 0 1)
noncomputable def l113 : Cert := (.leaf [6,2,9,11,0] [10,4,1] 0 1)
noncomputable def l114 : Cert := (.leaf [6,2,9,11,0] [10,4,3] 0 0)
noncomputable def l115 : Cert := (.leaf [6,2,9,11,0] [10,4,5,1] 0 1)
noncomputable def l116 : Cert := (.leaf [6,2,9,11,0] [10,4,7] 0 1)
noncomputable def l117 : Cert := (.leaf [6,2,9,11,0] [10,4,8] 0 1)
noncomputable def l118 : Cert := (.leaf [6,2,9,11,0] [10,4] 0 0)
noncomputable def l119 : Cert := (.leaf [6,2,9,11,0] [10,4,12] 0 0)
noncomputable def l120 : Cert := (.leaf [6,2,9,11,0] [10,4,13] 0 1)
noncomputable def l121 : Cert := (.leaf [6,2,9,11,0] [10,4,14] 0 1)
noncomputable def l122 : Cert := (.leaf [6,2,9,11,0] [10,1,3] 0 0)
noncomputable def l124 : Cert := (.leaf [6,2,9,11,0] [10,7,1,3] 0 0)
noncomputable def l125 : Cert := (.leaf [6,2,9,11,0] [10,8,1,3] 0 0)
noncomputable def l126 : Cert := (.leaf [6,2,9,11,0] [10,14,1,3] 0 0)
noncomputable def l128 : Cert := (.leaf [6,2,9,11,0] [10,14,7,1,3] 0 0)
noncomputable def l129 : Cert := (.leaf [6,2,9,11,0] [10,14,8,1,3] 0 0)
noncomputable def l134 : Cert := (.leaf [6,1,3,12,14] [10,4,0,5,7] 0 1)
noncomputable def l135 : Cert := (.leaf [6,1,3,12,13,14] [10,4,0,5,7] 0 1)
noncomputable def l136 : Cert := (.leaf [6,1,3,12,13,0] [10,4,2,9,11] 0 0)
noncomputable def l137 : Cert := (.leaf [6,1,3,12,13,0] [10,4,9,11] 0 0)
noncomputable def l138 : Cert := (.leaf [6,1,3,12,13,0] [10,4,11] 0 0)
noncomputable def l146 : Cert := (.leaf [6,2,3,12,13,5] [10,4,0,1] 0 1)
noncomputable def l150 : Cert := (.leaf [6,2,9,11,5] [10,4,0,1] 0 1)
noncomputable def l151 : Cert := (.leaf [6,2,9,11,5] [10,4,0] 0 1)
noncomputable def l152 : Cert := (.leaf [6,2,9,11,5] [10,4,0,7] 0 1)
noncomputable def l153 : Cert := (.leaf [6,2,9,11,5] [10,4,0,8] 0 1)
noncomputable def l155 : Cert := (.leaf [6,2,9,11,5] [10,4,3] 0 0)
noncomputable def l161 : Cert := (.leaf [6,2,9,11,5] [10,4,14] 0 1)
noncomputable def l169 : Cert := (.leaf [6,2,9,11,14,0] [10,4,3] 0 0)
noncomputable def l171 : Cert := (.leaf [6,2,9,11,14,0] [10,4,7] 0 1)
noncomputable def l172 : Cert := (.leaf [6,2,9,11,14,0] [10,4,8] 0 1)
noncomputable def l173 : Cert := (.leaf [6,2,9,11,14,0] [10,4] 0 0)
noncomputable def l174 : Cert := (.leaf [6,2,9,11,14,0] [10,4,12] 0 0)
noncomputable def l175 : Cert := (.leaf [6,2,9,11,14,0] [10,4,13] 0 1)
noncomputable def l177 : Cert := (.leaf [6,2,9,11,14,0] [10,1,3] 0 0)
noncomputable def l179 : Cert := (.leaf [6,2,9,11,14,0] [10,7,1,3] 0 0)
noncomputable def l180 : Cert := (.leaf [6,2,9,11,14,0] [10,8,1,3] 0 0)
noncomputable def l181 : Cert := (.leaf [6,1,2,9,11,14] [10,4,0,5,7] 1 1)
noncomputable def l182 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,1] 0 1)
noncomputable def l183 : Cert := (.leaf [6,2,9,11,14,7,8] [10,4,0,5,1] 0 1)
noncomputable def l184 : Cert := (.leaf [6,2,9,11,14,8] [10,4,0,5,1] 0 1)
noncomputable def l185 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,1] 0 1)
noncomputable def l186 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0] 0 1)
noncomputable def l187 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,7] 0 1)
noncomputable def l188 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,8] 0 1)
noncomputable def l193 : Cert := (.leaf [6,1,3,7] [10,4,0,5] 1 1)
noncomputable def l196 : Cert := (.leaf [6,1,2,9,11,7] [10,4,0,5] 1 1)
noncomputable def l197 : Cert := (.leaf [6,1,3,12,7] [10,4,0,5] 1 1)
noncomputable def l198 : Cert := (.leaf [6,1,3,12,13,7] [10,4,0,5] 1 1)
noncomputable def l199 : Cert := (.leaf [6,2,9,11,0] [10,4,5] 0 1)
noncomputable def l200 : Cert := (.leaf [6,2,9,11,0] [10,5,7,1,3] 0 0)
noncomputable def l201 : Cert := (.leaf [6,2,9,11,0] [10,14,5,7,1,3] 0 0)
noncomputable def l211 : Cert := (.leaf [6,1,3,12,13,5] [10,4,0] 0 1)
noncomputable def l212 : Cert := (.leaf [6,1,3,12,13,5] [10,4,0,7] 0 1)
noncomputable def l213 : Cert := (.leaf [6,1,3,12,13,5] [10,4,0,8] 0 1)
noncomputable def l214 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5] 0 1)
noncomputable def l215 : Cert := (.leaf [6,2,9,11,14,4] [10,0,5,7,1,3] 0 0)
noncomputable def l216 : Cert := (.leaf [6,2,9,11,14,0] [10,5,7,1,3] 0 0)
noncomputable def l217 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5] 0 1)
noncomputable def l218 : Cert := (.leaf [6,1,2,9,11,14,7] [10,4,0,5] 1 1)
noncomputable def l219 : Cert := (.leaf [6,2,9,11,14,8] [10,4,0,5] 0 1)
noncomputable def l227 : Cert := (.leaf [6,1,2,9,11,7] [10,4,0,5,8] 1 1)
noncomputable def l228 : Cert := (.leaf [6,1,3,12,7] [10,4,0,5,8] 1 1)
noncomputable def l229 : Cert := (.leaf [6,1,3,12,13,7] [10,4,0,5,8] 1 1)
noncomputable def l230 : Cert := (.leaf [6,2,9,11,0] [10,4,5,7] 0 1)
noncomputable def l234 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5,7] 0 1)
noncomputable def l235 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,7] 0 1)
noncomputable def l236 : Cert := (.leaf [6,1,2,9,11,14,7] [10,4,0,5,8] 1 1)
noncomputable def l237 : Cert := (.leaf [6,2,9,11,14,8] [10,4,0,5,7] 0 1)
noncomputable def l242 : Cert := (.leaf [6,2,9,11,0] [10,4,7,1] 0 1)
noncomputable def l244 : Cert := (.leaf [6,1,3,12,14] [10,4,0,5,7,8] 0 1)
noncomputable def l245 : Cert := (.leaf [6,1,3,12,13,14] [10,4,0,5,7,8] 0 1)
noncomputable def l248 : Cert := (.leaf [6,2,9,11,5] [10,4,0,7,1] 0 1)
noncomputable def l251 : Cert := (.leaf [6,1,2,9,11,14] [10,4,0,5,7,8] 1 1)
noncomputable def l252 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,7,1] 0 1)
noncomputable def l254 : Cert := (.leaf [6,1,3,12,13,5] [10,4,0,7,8] 0 1)
noncomputable def l256 : Cert := (.leaf [6,2,9,11,0] [10,4,5,8] 0 1)
noncomputable def l260 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5,8] 0 1)
noncomputable def l261 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,8] 0 1)
noncomputable def l293 : Cert := (.leaf [6,1,12,13,4] [10,14,0,3] 0 0)
noncomputable def l294 : Cert := (.leaf [6,2,3] [10,4,0,5,7,1,12] 1 0)
noncomputable def l295 : Cert := (.leaf [6,2,3,4] [10,14,0,5,7,1,12] 0 0)
noncomputable def l296 : Cert := (.leaf [6,2,3] [10,4,0,5,7,1,12] 0 0)
noncomputable def l297 : Cert := (.leaf [6,2,3,8] [10,4,0,5,7,1,12] 0 0)
noncomputable def l298 : Cert := (.leaf [6,2,3,9] [10,4,0,5,7,1,12] 2 0)
noncomputable def l299 : Cert := (.leaf [6,2,3,11] [10,4,0,5,7,1,12] 2 0)
noncomputable def l300 : Cert := (.leaf [6,2,3,13,4] [10,14,0,5,7,1,12] 0 0)
noncomputable def l301 : Cert := (.leaf [6,1,12,13,4] [10,14,0,5,3] 0 0)
noncomputable def l304 : Cert := (.leaf [6,1,12,13,4] [10,3] 0 0)
noncomputable def l305 : Cert := (.leaf [6,1,12,13,4] [10,14,3] 0 0)
noncomputable def l306 : Cert := (.leaf [6,2,3,12] [10,4,0,5,7,8] 1 1)
noncomputable def l307 : Cert := (.leaf [6,1,3,12] [10,4,0,5,7,8] 2 1)
noncomputable def l308 : Cert := (.leaf [6,1,12] [10,4,0,5,7,8] 0 1)
noncomputable def l309 : Cert := (.leaf [6,1,3,12,9] [10,4,0,5,7,8] 2 1)
noncomputable def l310 : Cert := (.leaf [6,1,3,12,11] [10,4,0,5,7,8] 2 1)
noncomputable def l317 : Cert := (.leaf [6,2,3,0] [10,4,1,12] 0 0)
noncomputable def l318 : Cert := (.leaf [6,1,3,0] [10,4,2,9,11] 0 0)
noncomputable def l322 : Cert := (.leaf [6,1,3,0] [10,4,9,11] 0 0)
noncomputable def l323 : Cert := (.leaf [6,1,3,0] [10,4] 0 0)
noncomputable def l324 : Cert := (.leaf [6,1,3,0] [10,4,11] 0 0)
noncomputable def l325 : Cert := (.leaf [6,1,3,0] [10,4,12] 0 0)
noncomputable def l326 : Cert := (.leaf [6,1,3,0] [10,4,13] 0 1)
noncomputable def l327 : Cert := (.leaf [6,1,3,0] [10,4,14] 0 1)
noncomputable def l352 : Cert := (.leaf [6,1,2,9,11,7] [10,4,3] 1 0)
noncomputable def l363 : Cert := (.leaf [6,2,3,5] [10,4,0,1,12] 0 0)
noncomputable def l364 : Cert := (.leaf [6,1,3,5] [10,4,0] 0 1)
noncomputable def l367 : Cert := (.leaf [6,1,3,5] [10,4,0,12] 0 0)
noncomputable def l368 : Cert := (.leaf [6,1,3,5] [10,4,0,13] 0 1)
noncomputable def l403 : Cert := (.leaf [6,2,3,7,8] [10,4,0,5,1,12] 0 0)
noncomputable def l404 : Cert := (.leaf [6,1,3,7] [10,4,0,5,12] 1 0)
noncomputable def l405 : Cert := (.leaf [6,1,3,7] [10,4,0,5,13] 1 1)
noncomputable def l412 : Cert := (.leaf [6,2,3,14,0] [10,4,1,12] 0 0)
noncomputable def l413 : Cert := (.leaf [6,1,3,14,0] [10,4,2,9,11] 0 0)
noncomputable def l417 : Cert := (.leaf [6,1,3,14,0] [10,4,9,11] 0 0)
noncomputable def l418 : Cert := (.leaf [6,1,3,14,0] [10,4] 0 0)
noncomputable def l419 : Cert := (.leaf [6,1,3,14,0] [10,4,11] 0 0)
noncomputable def l420 : Cert := (.leaf [6,1,3,14,0] [10,4,12] 0 0)
noncomputable def l421 : Cert := (.leaf [6,1,3,14,0] [10,4,13] 0 1)
noncomputable def l422 : Cert := (.leaf [6,2,3,14,4] [10,0,5,7,1,12] 0 0)
noncomputable def l423 : Cert := (.leaf [6,2,3,14,0] [10,1,12] 0 0)
noncomputable def l424 : Cert := (.leaf [6,2,3,14,0] [10,5,7,1,12] 0 0)
noncomputable def l425 : Cert := (.leaf [6,2,3,14,0] [10,7,1,12] 0 0)
noncomputable def l426 : Cert := (.leaf [6,2,3,14,0] [10,8,1,12] 0 0)
noncomputable def l427 : Cert := (.leaf [6,1,3,14,0] [10,12] 0 0)
noncomputable def l428 : Cert := (.leaf [6,1,3,14,0] [10,13] 0 0)
noncomputable def l429 : Cert := (.leaf [6,1,3,14] [10,4,0,5,7,8] 1 1)
noncomputable def l430 : Cert := (.leaf [6,2,3,14,8] [10,4,0,5,7,1,12] 0 0)
noncomputable def l437 : Cert := (.leaf [6,2,9,0] [10,4,14] 0 1)
noncomputable def l438 : Cert := (.leaf [6,2,9,5] [10,4,14] 0 1)
noncomputable def l439 : Cert := (.leaf [6,1,2,9,7] [10,4,14] 1 1)
noncomputable def l440 : Cert := (.leaf [6,1,2,9,11,7] [10,4,14] 1 1)
noncomputable def l441 : Cert := (.leaf [6,1,12,0] [10,4,14] 0 1)
noncomputable def l442 : Cert := (.leaf [6,1,12,5] [10,4,14] 0 1)
noncomputable def l443 : Cert := (.leaf [6,1,12,7] [10,4,14] 1 1)
noncomputable def l444 : Cert := (.leaf [6,1,12,8] [10,4,14] 1 1)
noncomputable def l445 : Cert := (.leaf [6,1,12,13,0] [10,4,14] 0 1)
noncomputable def l446 : Cert := (.leaf [6,1,12,13,5] [10,4,14] 0 1)
noncomputable def l447 : Cert := (.leaf [6,1,12,13,7] [10,4,14] 1 1)
noncomputable def l448 : Cert := (.leaf [6,1,12,13,8] [10,4,14] 1 1)
noncomputable def l449 : Cert := (.leaf [6,1,12,13,14] [10,4,0,5,7,8] 2 1)
noncomputable def l450 : Cert := (.leaf [6,1,3,14,13] [10,4,0,5,7,8] 3 1)
noncomputable def l456 : Cert := (.leaf [6,1,3,14,5] [10,4,0,7,8] 0 1)
noncomputable def l464 : Cert := (.leaf [6,2,3,14,5] [10,4,0,1,12] 0 0)
noncomputable def l465 : Cert := (.leaf [6,1,3,14,5] [10,4,0,12] 0 0)
noncomputable def l466 : Cert := (.leaf [6,1,3,14,5] [10,4,0,13] 0 1)
noncomputable def l470 : Cert := (.leaf [6,2,3,14,7,8] [10,4,0,5,1,12] 0 0)
noncomputable def l471 : Cert := (.leaf [6,1,3,14,7] [10,4,0,5,12] 1 0)
noncomputable def l472 : Cert := (.leaf [6,1,3,14,7] [10,4,0,5,13] 1 1)
noncomputable def l477 : Cert := (.leaf [6,1,2,9,11] [10,4,0,5,7,8,12] 1 0)
noncomputable def l498 : Cert := (.leaf [6,1,3,14] [10,4,0,5,7,8,12] 1 0)
noncomputable def l499 : Cert := (.leaf [6,1,3,14] [10,4,0,5,7,8,12] 0 0)
noncomputable def l500 : Cert := (.leaf [6,1,12] [10,4,14] 1 1)
noncomputable def l501 : Cert := (.leaf [6,2,3,12] [10,4,14] 1 1)
noncomputable def l502 : Cert := (.leaf [6,1,3,12] [10,4,14] 2 1)
noncomputable def l503 : Cert := (.leaf [6,1,12] [10,4,14] 0 1)
noncomputable def l504 : Cert := (.leaf [6,1,3,12,9] [10,4,14] 2 1)
noncomputable def l505 : Cert := (.leaf [6,1,3,12,11] [10,4,14] 2 1)
noncomputable def l506 : Cert := (.leaf [6,1,12,13] [10,4,14] 1 1)
noncomputable def l507 : Cert := (.leaf [6,2,3,12,13] [10,4,14] 1 1)
noncomputable def l508 : Cert := (.leaf [6,1,3,12,13] [10,4,14] 2 1)
noncomputable def l509 : Cert := (.leaf [6,1,12,13] [10,4,14] 0 1)
noncomputable def l510 : Cert := (.leaf [6,1,3,12,13,9] [10,4,14] 2 1)
noncomputable def l511 : Cert := (.leaf [6,1,3,12,13,11] [10,4,14] 2 1)
noncomputable def l512 : Cert := (.leaf [6,1,12,13] [10,4,14] 2 1)
noncomputable def l513 : Cert := (.leaf [6,2,9,11,14,12,13] [10,4,0,5,7,1,3] 4 0)
noncomputable def l514 : Cert := (.leaf [6,1,3,14,13] [10,4,0,5,7,8,12] 3 0)
noncomputable def l519 : Cert := (.leaf [6,1,3,14,5] [10,4,0,7,8,12] 0 0)
noncomputable def l520 : Cert := (.leaf [6,1,3,14,5] [10,4,0,8,12] 0 0)
noncomputable def l522 : Cert := (.leaf [6,1,3,14,7] [10,4,0,5,8,12] 1 0)
noncomputable def l526 : Cert := (.leaf [6,1,2,9,11] [10,4,0,5,7,8,13] 1 1)
noncomputable def l549 : Cert := (.leaf [6,1,3,14] [10,4,0,5,7,8,13] 1 1)
noncomputable def l550 : Cert := (.leaf [6,1,3,14] [10,4,0,5,7,8,13] 0 1)
noncomputable def l551 : Cert := (.leaf [6,1,12,14] [10,4,0,5,7,8,13] 2 1)
noncomputable def l552 : Cert := (.leaf [6,2,3,14,13] [10,4,0,5,7,1,12] 3 0)
noncomputable def l553 : Cert := (.leaf [6,1,3,14,5] [10,4,0,7,8,13] 0 1)
noncomputable def l554 : Cert := (.leaf [6,1,3,14,5] [10,4,0,8,13] 0 1)
noncomputable def l556 : Cert := (.leaf [6,1,3,14,7] [10,4,0,5,8,13] 1 1)
noncomputable def l557 : Cert := (.leaf [6,1,13,4] [10,14,0,3] 0 0)
noncomputable def l558 : Cert := (.leaf [6,1,13,4] [10,14,0,12] 0 0)
noncomputable def l565 : Cert := (.leaf [6,1,13,4] [10,14,0,5,3] 0 0)
noncomputable def l566 : Cert := (.leaf [6,1,13,4] [10,14,0,5,12] 0 0)
noncomputable def l567 : Cert := (.leaf [6,1,13,4] [10,14,0,5,7,3] 0 0)
noncomputable def l568 : Cert := (.leaf [6,1,13,4] [10,14,0,5,7,12] 0 0)
noncomputable def l571 : Cert := (.leaf [6,1,13,4] [10,3] 0 0)
noncomputable def l572 : Cert := (.leaf [6,1,13,4] [10,12] 0 0)
noncomputable def l573 : Cert := (.leaf [6,2,3,12] [10,4,0,5,7,1,13] 1 1)
noncomputable def l574 : Cert := (.leaf [6,2,3,12] [10,4,0,5,7,1,13] 2 1)
noncomputable def l575 : Cert := (.leaf [6,2,3,12,4] [10,14,0,5,7,1,13] 0 0)
noncomputable def l576 : Cert := (.leaf [6,2,3,12] [10,4,0,5,7,1,13] 0 1)
noncomputable def l577 : Cert := (.leaf [6,2,3,12,8] [10,4,0,5,7,1,13] 0 1)
noncomputable def l578 : Cert := (.leaf [6,2,3,12,9] [10,4,0,5,7,1,13] 2 1)
noncomputable def l579 : Cert := (.leaf [6,2,3,12,11] [10,4,0,5,7,1,13] 2 1)
noncomputable def l580 : Cert := (.leaf [6,1,13,4] [10,14,3] 0 0)
noncomputable def l581 : Cert := (.leaf [6,1,13,4] [10,14,12] 0 0)
noncomputable def l582 : Cert := (.leaf [6,1,13] [10,4,0,5,7,8] 0 1)
noncomputable def l583 : Cert := (.leaf [6,1,13,12] [10,4,0,5,7,8] 2 1)
noncomputable def l584 : Cert := (.leaf [6,1,13,8] [10,4,0,5,7] 1 1)
noncomputable def l586 : Cert := (.leaf [6,2,3,12,7,4] [10,14,0,5,1,13] 0 0)
noncomputable def l587 : Cert := (.leaf [6,2,9,11,0] [10,4,1,3] 0 0)
noncomputable def l588 : Cert := (.leaf [6,2,9,11,0] [10,13] 0 0)
noncomputable def l589 : Cert := (.leaf [6,2,9,11,0] [10,14,13] 0 0)
noncomputable def l590 : Cert := (.leaf [6,1,3,12,0] [10,4,2,9,11] 0 0)
noncomputable def l591 : Cert := (.leaf [6,1,3,12,0] [10,4,9,11] 0 0)
noncomputable def l592 : Cert := (.leaf [6,1,3,12,0] [10,4,11] 0 0)
noncomputable def l601 : Cert := (.leaf [6,2,3,12,5] [10,4,0,1,13] 0 1)
noncomputable def l606 : Cert := (.leaf [6,2,9,11,5] [10,4,0,1,3] 0 0)
noncomputable def l607 : Cert := (.leaf [6,2,9,11,5] [10,4,0,13] 0 1)
noncomputable def l611 : Cert := (.leaf [6,2,9,11,14,0] [10,4,1,3] 0 0)
noncomputable def l612 : Cert := (.leaf [6,2,9,11,14,0] [10,13] 0 0)
noncomputable def l613 : Cert := (.leaf [6,2,9,11,14,7,8] [10,4,0,5,1,3] 0 0)
noncomputable def l614 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,1,3] 0 0)
noncomputable def l615 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,13] 0 1)
noncomputable def l624 : Cert := (.leaf [6,1,3,12,0] [10,14,13] 0 0)
noncomputable def l627 : Cert := (.leaf [6,1,13,14] [10,4,0,5,7] 2 1)
noncomputable def l628 : Cert := (.leaf [6,1,3,12,14,0] [10,4,2,9,11] 0 0)
noncomputable def l629 : Cert := (.leaf [6,1,3,12,14,0] [10,4,9,11] 0 0)
noncomputable def l630 : Cert := (.leaf [6,1,3,12,14,0] [10,4,11] 0 0)
noncomputable def l631 : Cert := (.leaf [6,1,13,0] [10,4,14] 0 1)
noncomputable def l640 : Cert := (.leaf [6,1,3,12,5] [10,4,0] 0 1)
noncomputable def l641 : Cert := (.leaf [6,1,3,12,5] [10,4,0,7] 0 1)
noncomputable def l642 : Cert := (.leaf [6,1,3,12,5] [10,4,0,8] 0 1)
noncomputable def l643 : Cert := (.leaf [6,1,3,12,5] [10,4,0,13] 0 1)
noncomputable def l646 : Cert := (.leaf [6,1,3,12,5] [10,14,13] 0 0)
noncomputable def l647 : Cert := (.leaf [6,1,13,5] [10,4,14] 0 1)
noncomputable def l651 : Cert := (.leaf [6,1,2,9,11,7] [10,4,0,5,13] 1 1)
noncomputable def l652 : Cert := (.leaf [6,1,3,12,7] [10,4,0,5,13] 1 1)
noncomputable def l653 : Cert := (.leaf [6,1,2,9,11,14,7] [10,4,0,5,13] 1 1)
noncomputable def l654 : Cert := (.leaf [6,1,13,7] [10,4,14] 1 1)
noncomputable def l660 : Cert := (.leaf [6,2,3,12,7] [10,4,0,5,1,13] 0 1)
noncomputable def l661 : Cert := (.leaf [6,2,9,11,0] [10,4,5,1,3] 0 0)
noncomputable def l662 : Cert := (.leaf [6,2,9,11,0] [10,4,7,8] 0 1)
noncomputable def l668 : Cert := (.leaf [6,2,9,11,5] [10,4,0,7,8] 0 1)
noncomputable def l670 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5,1,3] 0 0)
noncomputable def l671 : Cert := (.leaf [6,2,9,11,14,0] [10,4,7,8] 0 1)
noncomputable def l672 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,1,3] 0 0)
noncomputable def l674 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,7,8] 0 1)
noncomputable def l676 : Cert := (.leaf [6,1,13,14] [10,4,0,5,7,8] 2 1)
noncomputable def l679 : Cert := (.leaf [6,1,3,12,5] [10,4,0,7,8] 0 1)
noncomputable def l680 : Cert := (.leaf [6,2,9,11,14,8] [10,4,0,5,7,1,3] 0 0)
noncomputable def l681 : Cert := (.leaf [6,2,9,11,14,13,8] [10,4,0,5,7,1,3] 0 0)
noncomputable def l683 : Cert := (.leaf [6,2,9,11,0] [10,4,5,13] 0 1)
noncomputable def l687 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5,13] 0 1)
noncomputable def l688 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,13] 0 1)
noncomputable def l693 : Cert := (.leaf [6,2,9,11,7,8] [10,4,0,5,1,3] 0 0)
noncomputable def l694 : Cert := (.leaf [6,2,3,12,7,8] [10,4,0,5,1,13] 0 1)
noncomputable def l697 : Cert := (.leaf [6,1,3,12] [10,4,0,5,7,8,13] 1 1)
noncomputable def l698 : Cert := (.leaf [6,1,13] [10,4,0,5,7] 1 1)
noncomputable def l699 : Cert := (.leaf [6,2,3,12,13] [10,4,0,5,7] 1 1)
noncomputable def l700 : Cert := (.leaf [6,1,3,12,13] [10,4,0,5,7] 2 1)
noncomputable def l701 : Cert := (.leaf [6,1,13] [10,4,0,5,7] 0 1)
noncomputable def l702 : Cert := (.leaf [6,1,3,12,13,9] [10,4,0,5,7] 2 1)
noncomputable def l703 : Cert := (.leaf [6,1,3,12,13,11] [10,4,0,5,7] 2 1)
noncomputable def l704 : Cert := (.leaf [6,1,13,12] [10,4,0,5,7] 2 1)
noncomputable def l705 : Cert := (.leaf [6,2,9,11,0] [10,4,8,13] 0 1)
noncomputable def l708 : Cert := (.leaf [6,2,9,11,5] [10,4,0,8,13] 0 1)
noncomputable def l710 : Cert := (.leaf [6,2,9,11,14,0] [10,4,8,13] 0 1)
noncomputable def l711 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,8,13] 0 1)
noncomputable def l713 : Cert := (.leaf [6,1,3,12,5] [10,4,0,8,13] 0 1)
noncomputable def l716 : Cert := (.leaf [6,1,2,9,11,7] [10,4,0,5,8,13] 1 1)
noncomputable def l717 : Cert := (.leaf [6,1,3,12,7] [10,4,0,5,8,13] 1 1)
noncomputable def l718 : Cert := (.leaf [6,1,2,9,11,14,7] [10,4,0,5,8,13] 1 1)
noncomputable def l719 : Cert := (.leaf [6,2,9,11,0] [10,4,7,1,3] 0 0)
noncomputable def l720 : Cert := (.leaf [6,1,3,12,14] [10,4,0,5,7,8,13] 0 1)
noncomputable def l723 : Cert := (.leaf [6,2,9,11,5] [10,4,0,7,1,3] 0 0)
noncomputable def l725 : Cert := (.leaf [6,2,9,11,14,0] [10,4,7,1,3] 0 0)
noncomputable def l726 : Cert := (.leaf [6,1,2,9,11,14] [10,4,0,5,7,8,13] 1 1)
noncomputable def l727 : Cert := (.leaf [6,2,9,11,14,5] [10,4,0,7,1,3] 0 0)
noncomputable def l734 : Cert := (.leaf [6,1,13] [10,4,14] 1 1)
noncomputable def l735 : Cert := (.leaf [6,1,13] [10,4,0,5] 1 1)
noncomputable def l737 : Cert := (.leaf [6,1,3,12,13] [10,4,0,5] 2 1)
noncomputable def l744 : Cert := (.leaf [6,1,3,12,5] [10,4,0,7,8,13] 0 1)
noncomputable def l747 : Cert := (.leaf [6,2,9,11,0] [10,4,5,8,13] 0 1)
noncomputable def l751 : Cert := (.leaf [6,2,9,11,14,0] [10,4,5,8,13] 0 1)
noncomputable def l752 : Cert := (.leaf [6,2,9,11,14] [10,4,0,5,8,13] 0 1)
noncomputable def l753 : Cert := (.leaf [6,2,9,11,14,13] [10,4,0,5,7,1,3] 1 0)
noncomputable def l754 : Cert := (.leaf [6,2,9,11,14,13] [10,4,0,5,7,1,3] 0 0)
noncomputable def l756 : Cert := (.leaf [6,2,9,11,14,13] [10,4,0,5,7,1,3] 2 0)
noncomputable def l757 : Cert := (.leaf [6,2,9,11,14,13] [10,4,0,5,7,1,3] 3 0)
noncomputable def l758 : Cert := (.leaf [6,2,9,11,14,13,12] [10,4,0,5,7,1,3] 5 0)
noncomputable def l759 : Cert := (.leaf [6,2,9,11,14,13] [10,4,0,5,7,1,3] 4 0)
noncomputable def d24 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l115 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d40 : Cert := (.split 0 1 (.leaf [6,2,3,12,13,5] [10,0,1,4] 0 1) (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 (.leaf [6,1,3,12,13,5] [10,0,4] 1 1) (.split 0 7 (.leaf [6,1,3,12,13,5] [10,0,7,4] 1 1) (.split 0 8 (.leaf [6,1,3,12,13,5] [10,0,8,4] 1 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d48 : Cert := (.split 13 0 d24 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d40 (.split 13 6 l92 (.split 13 7 l112 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d65 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l115 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d81 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 (.leaf [6,1,3,12,13,5] [10,4,0] 1 1) (.split 0 7 (.leaf [6,1,3,12,13,5] [10,4,0,7] 1 1) (.split 0 8 (.leaf [6,1,3,12,13,5] [10,4,0,8] 1 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d89 : Cert := (.split 13 0 d65 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d81 (.split 13 6 l92 (.split 13 7 l112 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d96 : Cert := (.split 10 0 d48 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 (.leaf [6,2,9,11,0] [10,5,1,3] 0 0) (.split 10 6 d89 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d104 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 (.leaf [6,2,9,11,0] [10,14,5,1,3] 0 0) (.split 14 6 d96 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d120 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d147 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d156 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d147 (.split 14 6 l182 (.split 14 7 l183 (.split 14 8 l184 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d163 : Cert := (.split 10 0 (.leaf [6,2,9,11,14,4] [10,0,5,1,3] 0 0) (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 (.leaf [6,2,9,11,14,0] [10,5,1,3] 0 0) (.split 10 6 d156 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d164 : Cert := (.split 11 0 d104 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d120 (.split 11 6 l55 (.split 11 7 l110 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d163 (.dead 11)))))))))))))
noncomputable def d183 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d199 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 (.leaf [6,1,3,12,13,5] [10,0,4] 0 1) (.split 0 7 (.leaf [6,1,3,12,13,5] [10,0,7,4] 0 1) (.split 0 8 (.leaf [6,1,3,12,13,5] [10,0,8,4] 0 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d207 : Cert := (.split 13 0 d183 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d199 (.split 13 6 l92 (.split 13 7 l198 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d224 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d240 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l212 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d248 : Cert := (.split 13 0 d224 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d240 (.split 13 6 l92 (.split 13 7 l198 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d255 : Cert := (.split 10 0 d207 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l200 (.split 10 6 d248 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d263 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 l201 (.split 14 6 d255 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d279 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d306 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d315 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d306 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l219 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d322 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l216 (.split 10 6 d315 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d323 : Cert := (.split 11 0 d263 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d279 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d322 (.dead 11)))))))))))))
noncomputable def d340 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d356 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l212 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d364 : Cert := (.split 13 0 d340 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d356 (.split 13 6 l92 (.split 13 7 l229 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d381 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d397 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l212 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d405 : Cert := (.split 13 0 d381 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d397 (.split 13 6 l92 (.split 13 7 l229 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l135 (.dead 13)))))))))))))
noncomputable def d412 : Cert := (.split 10 0 d364 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l200 (.split 10 6 d405 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d420 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 l201 (.split 14 6 d412 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d436 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d463 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d472 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d463 (.split 14 6 l235 (.split 14 7 l236 (.split 14 8 l237 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d479 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l216 (.split 10 6 d472 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d480 : Cert := (.split 11 0 d420 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d436 (.split 11 6 l55 (.split 11 7 l227 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d479 (.dead 11)))))))))))))
noncomputable def d487 : Cert := (.split 5 0 l18 (.split 5 1 d164 (.split 5 2 l19 (.split 5 3 l72 (.split 5 4 d323 (.split 5 8 d480 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l73 (.split 5 13 l74 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d506 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l115 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d522 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 (.leaf [6,1,3,12,13,5] [10,0,7,8,4] 1 1) (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d530 : Cert := (.split 13 0 d506 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d522 (.split 13 6 l92 (.split 13 7 l112 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d547 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l115 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d563 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 (.leaf [6,1,3,12,13,5] [10,4,0,7,8] 1 1) (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d571 : Cert := (.split 13 0 d547 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d563 (.split 13 6 l92 (.split 13 7 l112 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d578 : Cert := (.split 10 0 d530 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l200 (.split 10 6 d571 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d586 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 l201 (.split 14 6 d578 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d602 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l248 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d629 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l252 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d638 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d629 (.split 14 6 l182 (.split 14 7 l183 (.split 14 8 l184 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d645 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l216 (.split 10 6 d638 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d646 : Cert := (.split 11 0 d586 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d602 (.split 11 6 l55 (.split 11 7 (.leaf [6,2,9,11,7] [10,4,0,5,1] 0 1) (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d645 (.dead 11)))))))))))))
noncomputable def d665 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d681 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 (.leaf [6,1,3,12,13,5] [10,0,7,8,4] 0 1) (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d689 : Cert := (.split 13 0 d665 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d681 (.split 13 6 l92 (.split 13 7 l198 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d706 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d722 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l254 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d730 : Cert := (.split 13 0 d706 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d722 (.split 13 6 l92 (.split 13 7 l198 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d737 : Cert := (.split 10 0 d689 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l200 (.split 10 6 d730 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d745 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 l201 (.split 14 6 d737 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d761 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l248 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d788 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l252 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d797 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d788 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l219 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d804 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l216 (.split 10 6 d797 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d805 : Cert := (.split 11 0 d745 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d761 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d804 (.dead 11)))))))))))))
noncomputable def d822 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d838 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l254 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d846 : Cert := (.split 13 0 d822 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d838 (.split 13 6 l92 (.split 13 7 l229 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d863 : Cert := (.split 4 1 l113 (.split 4 2 l136 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l242 (.split 4 8 l117 (.split 4 9 l137 (.split 4 10 l118 (.split 4 11 l138 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d879 : Cert := (.split 0 1 l146 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l211 (.split 0 7 l254 (.split 0 8 l213 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d887 : Cert := (.split 13 0 d863 (.split 13 1 l105 (.split 13 2 l90 (.split 13 3 l91 (.split 13 5 d879 (.split 13 6 l92 (.split 13 7 l229 (.split 13 8 l93 (.split 13 9 l94 (.split 13 11 l95 (.split 13 12 l96 (.split 13 14 l245 (.dead 13)))))))))))))
noncomputable def d894 : Cert := (.split 10 0 d846 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l200 (.split 10 6 d887 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d902 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 l201 (.split 14 6 d894 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d918 : Cert := (.split 0 1 l150 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l151 (.split 0 7 l248 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d945 : Cert := (.split 0 1 l185 (.split 0 2 l0 (.split 0 3 l64 (.split 0 4 l186 (.split 0 7 l252 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l65 (.split 0 13 l66 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d954 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l97 (.split 14 5 d945 (.split 14 6 l261 (.split 14 7 l236 (.split 14 8 (.leaf [6,2,9,11,14,8] [10,4,0,5,7,1] 0 1) (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l98 (.split 14 13 l99 (.dead 14)))))))))))))
noncomputable def d961 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l81 (.split 10 5 l216 (.split 10 6 d954 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l82 (.split 10 13 l83 (.dead 10)))))))))))))
noncomputable def d962 : Cert := (.split 11 0 d902 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d918 (.split 11 6 l55 (.split 11 7 l227 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d961 (.dead 11)))))))))))))
noncomputable def d969 : Cert := (.split 5 0 l18 (.split 5 1 d646 (.split 5 2 l19 (.split 5 3 l72 (.split 5 4 d805 (.split 5 8 d962 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l73 (.split 5 13 l74 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d976 : Cert := (.split 7 0 l29 (.split 7 2 l30 (.split 7 3 (.leaf [6,1,4] [10,14,0,5,7,3] 0 0) (.split 7 4 d487 (.split 7 5 l31 (.split 7 6 d969 (.split 7 9 l32 (.split 7 10 l33 (.split 7 11 l34 (.split 7 12 (.leaf [6,1,4] [10,14,0,5,7,12] 0 0) (.split 7 13 (.leaf [6,1,4] [10,14,0,5,7,13] 0 0) (.split 7 14 l35 (.dead 7)))))))))))))
noncomputable def d985 : Cert := (.split 8 0 l36 (.split 8 2 l37 (.split 8 3 (.leaf [6,1,4] [10,14,0,5,7,8,3] 0 0) (.split 8 4 d976 (.split 8 5 l38 (.split 8 7 l39 (.split 8 9 l40 (.split 8 10 l41 (.split 8 11 l42 (.split 8 12 (.leaf [6,1,4] [10,14,0,5,7,8,12] 0 0) (.split 8 13 (.leaf [6,1,4] [10,14,0,5,7,8,13] 0 0) (.split 8 14 l43 (.dead 8)))))))))))))
noncomputable def d999 : Cert := (.split 8 0 l36 (.split 8 2 l37 (.split 8 3 (.leaf [6,1] [10,4,0,5,7,8,3] 0 0) (.split 8 4 (.leaf [6,1] [10,4,0,5,7,8] 0 1) (.split 8 5 l38 (.split 8 7 l39 (.split 8 9 l40 (.split 8 10 l41 (.split 8 11 l42 (.split 8 12 (.leaf [6,1] [10,4,0,5,7,8,12] 0 0) (.split 8 13 (.leaf [6,1] [10,4,0,5,7,8,13] 0 1) (.split 8 14 l43 (.dead 8)))))))))))))
noncomputable def d1022 : Cert := (.split 11 0 l114 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1032 : Cert := (.split 4 1 l317 (.split 4 2 l318 (.split 4 3 d1022 (.split 4 5 (.leaf [6,1,3,0] [10,4,5,7,8] 0 1) (.split 4 7 (.leaf [6,1,3,0] [10,4,7,8] 0 1) (.split 4 8 (.leaf [6,1,3,0] [10,4,8] 0 1) (.split 4 9 l322 (.split 4 10 l323 (.split 4 11 l324 (.split 4 12 l325 (.split 4 13 l326 (.split 4 14 l327 (.dead 4)))))))))))))
noncomputable def d1048 : Cert := (.split 0 1 l363 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l364 (.split 0 7 (.leaf [6,1,3,5] [10,4,0,7,8] 0 1) (.split 0 8 (.leaf [6,1,3,5] [10,4,0,8] 0 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l367 (.split 0 13 l368 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1062 : Cert := (.split 5 0 l18 (.split 5 1 l403 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l193 (.split 5 8 (.leaf [6,1,3,7] [10,4,0,5,8] 1 1) (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l404 (.split 5 13 l405 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1086 : Cert := (.split 11 0 l114 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1144 : Cert := (.split 0 1 (.leaf [6,2,3,14,5] [10,4,0,1,12] 0 1) (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l456 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 (.leaf [6,1,3,14,5] [10,4,0,12] 0 1) (.split 0 13 (.leaf [6,1,12,4] [10,14,0,13] 0 0) (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1158 : Cert := (.split 5 0 l18 (.split 5 1 (.leaf [6,2,3,14,7,8] [10,4,0,5,1,12] 0 1) (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l236 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 (.leaf [6,1,3,14,7] [10,4,0,5,12] 1 1) (.split 5 13 (.leaf [6,1,12,4] [10,14,0,5,13] 0 0) (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1165 : Cert := (.split 14 1 l429 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1144 (.split 14 6 l245 (.split 14 7 d1158 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l449 (.split 14 13 l450 (.dead 14)))))))))))))
noncomputable def d1187 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l456 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1201 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l236 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1208 : Cert := (.split 14 1 l429 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1187 (.split 14 6 l245 (.split 14 7 d1201 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l449 (.split 14 13 l450 (.dead 14)))))))))))))
noncomputable def d1209 : Cert := (.split 12 0 l441 (.split 12 1 l104 (.split 12 2 l306 (.split 12 3 l307 (.split 12 4 d1165 (.split 12 5 l442 (.split 12 6 l308 (.split 12 7 l443 (.split 12 8 l444 (.split 12 9 l309 (.split 12 11 l310 (.split 12 14 d1208 (.dead 12)))))))))))))
noncomputable def d1231 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l456 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1245 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l236 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1252 : Cert := (.split 14 1 l429 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1231 (.split 14 6 l245 (.split 14 7 d1245 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l449 (.split 14 13 l450 (.dead 14)))))))))))))
noncomputable def d1274 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l456 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1288 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l236 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1295 : Cert := (.split 14 1 l429 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1274 (.split 14 6 l245 (.split 14 7 d1288 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l449 (.split 14 13 l450 (.dead 14)))))))))))))
noncomputable def d1296 : Cert := (.split 12 0 l441 (.split 12 1 l104 (.split 12 2 l306 (.split 12 3 l307 (.split 12 4 d1252 (.split 12 5 l442 (.split 12 6 l308 (.split 12 7 l443 (.split 12 8 l444 (.split 12 9 l309 (.split 12 11 l310 (.split 12 14 d1295 (.dead 12)))))))))))))
noncomputable def d1297 : Cert := (.split 9 0 l437 (.split 9 1 (.leaf [6,1,2,9] [10,4,0,5,7,8] 1 1) (.split 9 2 l44 (.split 9 4 l45 (.split 9 5 l438 (.split 9 6 l46 (.split 9 7 l439 (.split 9 8 l47 (.split 9 10 d1209 (.split 9 12 l48 (.split 9 13 l49 (.split 9 14 d1296 (.dead 9)))))))))))))
noncomputable def d1298 : Cert := (.split 13 0 l445 (.split 13 1 l105 (.split 13 2 (.leaf [6,2,3,12,13] [10,4,0,5,7,8] 1 1) (.split 13 3 (.leaf [6,1,3,12,13] [10,4,0,5,7,8] 2 1) (.split 13 5 l446 (.split 13 6 (.leaf [6,1,12,13] [10,4,0,5,7,8] 0 1) (.split 13 7 l447 (.split 13 8 l448 (.split 13 9 (.leaf [6,1,3,12,13,9] [10,4,0,5,7,8] 2 1) (.split 13 11 (.leaf [6,1,3,12,13,11] [10,4,0,5,7,8] 2 1) (.split 13 12 (.leaf [6,1,12,13] [10,4,0,5,7,8] 2 1) (.split 13 14 d1297 (.dead 13)))))))))))))
noncomputable def d1299 : Cert := (.split 11 0 l121 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l161 (.split 11 6 l55 (.split 11 7 l440 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d1298 (.dead 11)))))))))))))
noncomputable def d1300 : Cert := (.split 4 1 l412 (.split 4 2 l413 (.split 4 3 d1086 (.split 4 5 (.leaf [6,1,3,14,0] [10,4,5,7,8] 0 1) (.split 4 7 (.leaf [6,1,3,14,0] [10,4,7,8] 0 1) (.split 4 8 (.leaf [6,1,3,14,0] [10,4,8] 0 1) (.split 4 9 l417 (.split 4 10 l418 (.split 4 11 l419 (.split 4 12 l420 (.split 4 13 l421 (.split 4 14 d1299 (.dead 4)))))))))))))
noncomputable def d1307 : Cert := (.split 10 0 l422 (.split 10 1 l423 (.split 10 2 l50 (.split 10 3 l304 (.split 10 5 l424 (.split 10 6 d1300 (.split 10 7 l425 (.split 10 8 l426 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l427 (.split 10 13 l428 (.dead 10)))))))))))))
noncomputable def d1308 : Cert := (.split 3 0 d1032 (.split 3 1 (.leaf [6,1,3] [10,4,0,5,7,8] 1 1) (.split 3 2 l294 (.split 3 4 l295 (.split 3 5 d1048 (.split 3 6 l296 (.split 3 7 d1062 (.split 3 8 l297 (.split 3 9 l298 (.split 3 11 l299 (.split 3 13 l300 (.split 3 14 d1307 (.dead 3)))))))))))))
noncomputable def d1328 : Cert := (.split 11 0 l114 (.split 11 1 l477 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1338 : Cert := (.split 4 1 l317 (.split 4 2 l318 (.split 4 3 d1328 (.split 4 5 (.leaf [6,1,3,0] [10,4,5,7,8,12] 0 0) (.split 4 7 (.leaf [6,1,3,0] [10,4,7,8,12] 0 0) (.split 4 8 (.leaf [6,1,3,0] [10,4,8,12] 0 0) (.split 4 9 l322 (.split 4 10 l323 (.split 4 11 l324 (.split 4 12 l325 (.split 4 13 l326 (.split 4 14 l327 (.dead 4)))))))))))))
noncomputable def d1354 : Cert := (.split 0 1 l363 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l364 (.split 0 7 (.leaf [6,1,3,5] [10,4,0,7,8,12] 0 0) (.split 0 8 (.leaf [6,1,3,5] [10,4,0,8,12] 0 0) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l367 (.split 0 13 l368 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1368 : Cert := (.split 5 0 l18 (.split 5 1 l403 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l193 (.split 5 8 (.leaf [6,1,3,7] [10,4,0,5,8,12] 1 0) (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l404 (.split 5 13 l405 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1392 : Cert := (.split 11 0 l114 (.split 11 1 l477 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1450 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 (.leaf [6,1,3,14,5] [10,4,0,7,8,12] 0 1) (.split 0 8 (.leaf [6,1,3,14,5] [10,4,0,8,12] 0 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1464 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 (.leaf [6,1,3,14,7] [10,4,0,5,8,12] 1 1) (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1471 : Cert := (.split 14 1 l498 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1450 (.split 14 6 l499 (.split 14 7 d1464 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l513 (.split 14 13 l514 (.dead 14)))))))))))))
noncomputable def d1493 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l519 (.split 0 8 l520 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1507 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l522 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1514 : Cert := (.split 14 1 l498 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1493 (.split 14 6 l499 (.split 14 7 d1507 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l513 (.split 14 13 l514 (.dead 14)))))))))))))
noncomputable def d1515 : Cert := (.split 12 0 l441 (.split 12 1 l500 (.split 12 2 l501 (.split 12 3 l502 (.split 12 4 d1471 (.split 12 5 l442 (.split 12 6 l503 (.split 12 7 l443 (.split 12 8 l444 (.split 12 9 l504 (.split 12 11 l505 (.split 12 14 d1514 (.dead 12)))))))))))))
noncomputable def d1537 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l519 (.split 0 8 l520 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1551 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l522 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1558 : Cert := (.split 14 1 l498 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1537 (.split 14 6 l499 (.split 14 7 d1551 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l513 (.split 14 13 l514 (.dead 14)))))))))))))
noncomputable def d1580 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l519 (.split 0 8 l520 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1594 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l522 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1601 : Cert := (.split 14 1 l498 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1580 (.split 14 6 l499 (.split 14 7 d1594 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l513 (.split 14 13 l514 (.dead 14)))))))))))))
noncomputable def d1602 : Cert := (.split 12 0 l441 (.split 12 1 l500 (.split 12 2 l501 (.split 12 3 l502 (.split 12 4 d1558 (.split 12 5 l442 (.split 12 6 l503 (.split 12 7 l443 (.split 12 8 l444 (.split 12 9 l504 (.split 12 11 l505 (.split 12 14 d1601 (.dead 12)))))))))))))
noncomputable def d1603 : Cert := (.split 9 0 l437 (.split 9 1 (.leaf [6,1,2,9] [10,4,0,5,7,8,12] 1 0) (.split 9 2 l44 (.split 9 4 l45 (.split 9 5 l438 (.split 9 6 l46 (.split 9 7 l439 (.split 9 8 l47 (.split 9 10 d1515 (.split 9 12 l48 (.split 9 13 l49 (.split 9 14 d1602 (.dead 9)))))))))))))
noncomputable def d1604 : Cert := (.split 13 0 l445 (.split 13 1 l506 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l446 (.split 13 6 l509 (.split 13 7 l447 (.split 13 8 l448 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l512 (.split 13 14 d1603 (.dead 13)))))))))))))
noncomputable def d1605 : Cert := (.split 11 0 l121 (.split 11 1 l477 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l161 (.split 11 6 l55 (.split 11 7 l440 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d1604 (.dead 11)))))))))))))
noncomputable def d1606 : Cert := (.split 4 1 l412 (.split 4 2 l413 (.split 4 3 d1392 (.split 4 5 (.leaf [6,1,3,14,0] [10,4,5,7,8,12] 0 0) (.split 4 7 (.leaf [6,1,3,14,0] [10,4,7,8,12] 0 0) (.split 4 8 (.leaf [6,1,3,14,0] [10,4,8,12] 0 0) (.split 4 9 l417 (.split 4 10 l418 (.split 4 11 l419 (.split 4 12 l420 (.split 4 13 l421 (.split 4 14 d1605 (.dead 4)))))))))))))
noncomputable def d1613 : Cert := (.split 10 0 l422 (.split 10 1 l423 (.split 10 2 l50 (.split 10 3 l304 (.split 10 5 l424 (.split 10 6 d1606 (.split 10 7 l425 (.split 10 8 l426 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l427 (.split 10 13 l428 (.dead 10)))))))))))))
noncomputable def d1614 : Cert := (.split 3 0 d1338 (.split 3 1 (.leaf [6,1,3] [10,4,0,5,7,8,12] 1 0) (.split 3 2 l294 (.split 3 4 l295 (.split 3 5 d1354 (.split 3 6 l296 (.split 3 7 d1368 (.split 3 8 l297 (.split 3 9 l298 (.split 3 11 l299 (.split 3 13 l300 (.split 3 14 d1613 (.dead 3)))))))))))))
noncomputable def d1629 : Cert := (.split 11 0 l114 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1639 : Cert := (.split 4 1 l317 (.split 4 2 l318 (.split 4 3 d1629 (.split 4 5 (.leaf [6,1,3,0] [10,4,5,7,8,13] 0 1) (.split 4 7 (.leaf [6,1,3,0] [10,4,7,8,13] 0 1) (.split 4 8 (.leaf [6,1,3,0] [10,4,8,13] 0 1) (.split 4 9 l322 (.split 4 10 l323 (.split 4 11 l324 (.split 4 12 l325 (.split 4 13 l326 (.split 4 14 l327 (.dead 4)))))))))))))
noncomputable def d1655 : Cert := (.split 0 1 l363 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l364 (.split 0 7 (.leaf [6,1,3,5] [10,4,0,7,8,13] 0 1) (.split 0 8 (.leaf [6,1,3,5] [10,4,0,8,13] 0 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l367 (.split 0 13 l368 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1669 : Cert := (.split 5 0 l18 (.split 5 1 l403 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l193 (.split 5 8 (.leaf [6,1,3,7] [10,4,0,5,8,13] 1 1) (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l404 (.split 5 13 l405 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1693 : Cert := (.split 11 0 l114 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l155 (.split 11 6 l55 (.split 11 7 l352 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 l169 (.dead 11)))))))))))))
noncomputable def d1758 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l553 (.split 0 8 l554 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1772 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l556 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1779 : Cert := (.split 14 1 l549 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1758 (.split 14 6 l550 (.split 14 7 d1772 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l551 (.split 14 13 l552 (.dead 14)))))))))))))
noncomputable def d1797 : Cert := (.split 0 1 l464 (.split 0 2 l0 (.split 0 3 l293 (.split 0 4 l186 (.split 0 7 l553 (.split 0 8 l554 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l465 (.split 0 13 l466 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1811 : Cert := (.split 5 0 l18 (.split 5 1 l470 (.split 5 2 l19 (.split 5 3 l301 (.split 5 4 l218 (.split 5 8 l556 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l471 (.split 5 13 l472 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d1818 : Cert := (.split 14 1 l549 (.split 14 2 l60 (.split 14 3 l305 (.split 14 5 d1797 (.split 14 6 l550 (.split 14 7 d1811 (.split 14 8 l430 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l551 (.split 14 13 l552 (.dead 14)))))))))))))
noncomputable def d1819 : Cert := (.split 9 0 l437 (.split 9 1 (.leaf [6,1,2,9] [10,4,0,5,7,8,13] 1 1) (.split 9 2 l44 (.split 9 4 l45 (.split 9 5 l438 (.split 9 6 l46 (.split 9 7 l439 (.split 9 8 l47 (.split 9 10 d1779 (.split 9 12 l48 (.split 9 13 l49 (.split 9 14 d1818 (.dead 9)))))))))))))
noncomputable def d1820 : Cert := (.split 13 0 l445 (.split 13 1 l506 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l446 (.split 13 6 l509 (.split 13 7 l447 (.split 13 8 l448 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l512 (.split 13 14 d1819 (.dead 13)))))))))))))
noncomputable def d1821 : Cert := (.split 12 0 l441 (.split 12 1 (.leaf [6,1,12] [10,4,0,5,7,8,13] 1 1) (.split 12 2 (.leaf [6,2,3,12] [10,4,0,5,7,8,13] 1 1) (.split 12 3 (.leaf [6,1,3,12] [10,4,0,5,7,8,13] 2 1) (.split 12 4 (.leaf [6,1,12,4] [10,14,0,5,7,8,13] 0 0) (.split 12 5 l442 (.split 12 6 (.leaf [6,1,12] [10,4,0,5,7,8,13] 0 1) (.split 12 7 l443 (.split 12 8 l444 (.split 12 9 (.leaf [6,1,3,12,9] [10,4,0,5,7,8,13] 2 1) (.split 12 11 (.leaf [6,1,3,12,11] [10,4,0,5,7,8,13] 2 1) (.split 12 14 d1820 (.dead 12)))))))))))))
noncomputable def d1822 : Cert := (.split 11 0 l121 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 l161 (.split 11 6 l55 (.split 11 7 l440 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d1821 (.dead 11)))))))))))))
noncomputable def d1823 : Cert := (.split 4 1 l412 (.split 4 2 l413 (.split 4 3 d1693 (.split 4 5 (.leaf [6,1,3,14,0] [10,4,5,7,8,13] 0 1) (.split 4 7 (.leaf [6,1,3,14,0] [10,4,7,8,13] 0 1) (.split 4 8 (.leaf [6,1,3,14,0] [10,4,8,13] 0 1) (.split 4 9 l417 (.split 4 10 l418 (.split 4 11 l419 (.split 4 12 l420 (.split 4 13 l421 (.split 4 14 d1822 (.dead 4)))))))))))))
noncomputable def d1830 : Cert := (.split 10 0 l422 (.split 10 1 l423 (.split 10 2 l50 (.split 10 3 l304 (.split 10 5 l424 (.split 10 6 d1823 (.split 10 7 l425 (.split 10 8 l426 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l427 (.split 10 13 l428 (.dead 10)))))))))))))
noncomputable def d1831 : Cert := (.split 3 0 d1639 (.split 3 1 (.leaf [6,1,3] [10,4,0,5,7,8,13] 1 1) (.split 3 2 l294 (.split 3 4 l295 (.split 3 5 d1655 (.split 3 6 l296 (.split 3 7 d1669 (.split 3 8 l297 (.split 3 9 l298 (.split 3 11 l299 (.split 3 13 l300 (.split 3 14 d1830 (.dead 3)))))))))))))
noncomputable def d1833 : Cert := (.split 8 0 l36 (.split 8 2 l37 (.split 8 3 (.leaf [6,1,12,13,4] [10,14,0,5,7,8,3] 0 0) (.split 8 4 d1308 (.split 8 5 l38 (.split 8 7 l39 (.split 8 9 l40 (.split 8 10 l41 (.split 8 11 l42 (.split 8 12 d1614 (.split 8 13 d1831 (.split 8 14 l43 (.dead 8)))))))))))))
noncomputable def d1857 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d1874 : Cert := (.split 0 1 (.leaf [6,2,3,12,5] [10,0,1,13] 0 0) (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 (.leaf [6,1,3,12,5] [10,0,4] 1 1) (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,4] 1 1) (.split 0 8 (.leaf [6,1,3,12,5] [10,0,8,4] 1 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 (.leaf [6,1,3,12,5] [10,0,13] 1 0) (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1881 : Cert := (.split 12 0 d1857 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d1874 (.split 12 6 l576 (.split 12 7 l586 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d1898 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d1915 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 (.leaf [6,1,3,12,5] [10,4,0] 1 1) (.split 0 7 (.leaf [6,1,3,12,5] [10,4,0,7] 1 1) (.split 0 8 (.leaf [6,1,3,12,5] [10,4,0,8] 1 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 (.leaf [6,1,3,12,5] [10,4,0,13] 1 1) (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1922 : Cert := (.split 12 0 d1898 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d1915 (.split 12 6 l576 (.split 12 7 l586 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d1929 : Cert := (.split 10 0 d1881 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d1922 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d1937 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d1929 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d1953 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d1980 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2022 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 (.leaf [6,1,13,5] [10,4,14] 1 1) (.split 13 6 l582 (.split 13 7 (.leaf [6,2,9,11,14,13,7,8] [10,4,0,5,1,3] 0 0) (.split 13 8 l584 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d2023 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l234 (.split 4 7 l171 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2022 (.dead 4)))))))))))))
noncomputable def d2024 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 (.leaf [6,1,3,12,5] [10,14,13] 1 0) (.split 12 6 l576 (.split 12 7 l586 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d2023 (.dead 12)))))))))))))
noncomputable def d2025 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d1980 (.split 14 6 l235 (.split 14 7 l613 (.split 14 8 l237 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d2024 (.dead 14)))))))))))))
noncomputable def d2032 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d2025 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d2033 : Cert := (.split 11 0 d1937 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d1953 (.split 11 6 l55 (.split 11 7 l110 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d2032 (.dead 11)))))))))))))
noncomputable def d2052 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2069 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 (.leaf [6,1,3,12,5] [10,0,4] 0 1) (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,4] 0 1) (.split 0 8 (.leaf [6,1,3,12,5] [10,0,8,4] 0 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 (.leaf [6,1,3,12,5] [10,0,13] 0 0) (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2076 : Cert := (.split 12 0 d2052 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2069 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2093 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2110 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2117 : Cert := (.split 12 0 d2093 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2110 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2124 : Cert := (.split 10 0 d2076 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d2117 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d2132 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d2124 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d2148 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2175 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2217 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l198 (.split 13 8 l584 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d2218 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l234 (.split 4 7 l171 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2217 (.dead 4)))))))))))))
noncomputable def d2219 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d2218 (.dead 12)))))))))))))
noncomputable def d2220 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d2175 (.split 14 6 l235 (.split 14 7 l218 (.split 14 8 l237 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d2219 (.dead 14)))))))))))))
noncomputable def d2227 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d2220 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d2228 : Cert := (.split 11 0 d2132 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d2148 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d2227 (.dead 11)))))))))))))
noncomputable def d2245 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2262 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2269 : Cert := (.split 12 0 d2245 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2262 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2286 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2303 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2310 : Cert := (.split 12 0 d2286 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2303 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2317 : Cert := (.split 10 0 d2269 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d2310 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d2325 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d2317 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d2341 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2368 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2410 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l229 (.split 13 8 l584 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d2411 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l260 (.split 4 7 l171 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2410 (.dead 4)))))))))))))
noncomputable def d2412 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d2411 (.dead 12)))))))))))))
noncomputable def d2413 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d2368 (.split 14 6 l261 (.split 14 7 l236 (.split 14 8 l237 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d2412 (.dead 14)))))))))))))
noncomputable def d2420 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d2413 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d2421 : Cert := (.split 11 0 d2325 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d2341 (.split 11 6 l55 (.split 11 7 l227 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d2420 (.dead 11)))))))))))))
noncomputable def d2442 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2459 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2466 : Cert := (.split 12 0 d2442 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2459 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2483 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2500 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2507 : Cert := (.split 12 0 d2483 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2500 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2514 : Cert := (.split 10 0 d2466 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d2507 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d2522 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d2514 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d2538 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2565 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2607 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l584 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d2608 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l234 (.split 4 7 l171 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2607 (.dead 4)))))))))))))
noncomputable def d2609 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d2608 (.dead 12)))))))))))))
noncomputable def d2610 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d2565 (.split 14 6 l235 (.split 14 7 l653 (.split 14 8 l237 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d2609 (.dead 14)))))))))))))
noncomputable def d2617 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d2610 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d2618 : Cert := (.split 11 0 d2522 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d2538 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d2617 (.dead 11)))))))))))))
noncomputable def d2620 : Cert := (.split 5 0 l18 (.split 5 1 d2033 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d2228 (.split 5 8 d2421 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d2618 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d2639 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2656 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,8,4] 1 1) (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2663 : Cert := (.split 12 0 d2639 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2656 (.split 12 6 l576 (.split 12 7 l660 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2680 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2697 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,4,0,7,8] 1 1) (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2704 : Cert := (.split 12 0 d2680 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2697 (.split 12 6 l576 (.split 12 7 l660 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2711 : Cert := (.split 10 0 d2663 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d2704 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d2719 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d2711 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d2735 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2762 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2804 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 (.leaf [6,2,9,11,14,13,8] [10,4,0,5,1,3] 0 0) (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d2805 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l670 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2804 (.dead 4)))))))))))))
noncomputable def d2806 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l660 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d2805 (.dead 12)))))))))))))
noncomputable def d2807 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d2762 (.split 14 6 l672 (.split 14 7 l613 (.split 14 8 (.leaf [6,2,9,11,14,8] [10,4,0,5,1,3] 0 0) (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d2806 (.dead 14)))))))))))))
noncomputable def d2814 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d2807 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d2815 : Cert := (.split 11 0 d2719 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d2735 (.split 11 6 l55 (.split 11 7 (.leaf [6,2,9,11,7] [10,4,0,5,1,3] 0 0) (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d2814 (.dead 11)))))))))))))
noncomputable def d2834 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2851 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,8,4] 0 1) (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2858 : Cert := (.split 12 0 d2834 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2851 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2875 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d2892 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2899 : Cert := (.split 12 0 d2875 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d2892 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d2906 : Cert := (.split 10 0 d2858 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d2899 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d2914 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d2906 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d2930 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2957 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d2999 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 (.leaf [6,1,13,8] [10,4,0,5] 1 1) (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3000 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l214 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d2999 (.dead 4)))))))))))))
noncomputable def d3001 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3000 (.dead 12)))))))))))))
noncomputable def d3002 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d2957 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l219 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3001 (.dead 14)))))))))))))
noncomputable def d3009 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3002 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3010 : Cert := (.split 11 0 d2914 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d2930 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3009 (.dead 11)))))))))))))
noncomputable def d3027 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3044 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3051 : Cert := (.split 12 0 d3027 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3044 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3068 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3085 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3092 : Cert := (.split 12 0 d3068 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3085 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3099 : Cert := (.split 10 0 d3051 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d3092 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d3107 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d3099 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d3123 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3150 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3192 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3193 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l260 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d3192 (.dead 4)))))))))))))
noncomputable def d3194 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3193 (.dead 12)))))))))))))
noncomputable def d3195 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d3150 (.split 14 6 l261 (.split 14 7 l236 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3194 (.dead 14)))))))))))))
noncomputable def d3202 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3195 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3203 : Cert := (.split 11 0 d3107 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d3123 (.split 11 6 l55 (.split 11 7 l227 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3202 (.dead 11)))))))))))))
noncomputable def d3224 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3241 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3248 : Cert := (.split 12 0 d3224 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3241 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3265 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3282 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3289 : Cert := (.split 12 0 d3265 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3282 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3296 : Cert := (.split 10 0 d3248 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d3289 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d3304 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d3296 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d3320 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3347 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3389 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3390 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l687 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d3389 (.dead 4)))))))))))))
noncomputable def d3391 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3390 (.dead 12)))))))))))))
noncomputable def d3392 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d3347 (.split 14 6 l688 (.split 14 7 l653 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3391 (.dead 14)))))))))))))
noncomputable def d3399 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3392 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3400 : Cert := (.split 11 0 d3304 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d3320 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3399 (.dead 11)))))))))))))
noncomputable def d3402 : Cert := (.split 5 0 l18 (.split 5 1 d2815 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d3010 (.split 5 8 d3203 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d3400 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d3424 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3441 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3448 : Cert := (.split 12 0 d3424 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3441 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3465 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3482 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3489 : Cert := (.split 12 0 d3465 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3482 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3496 : Cert := (.split 10 0 d3448 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d3489 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d3504 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d3496 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d3520 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3547 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3589 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3590 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l670 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d3589 (.dead 4)))))))))))))
noncomputable def d3591 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3590 (.dead 12)))))))))))))
noncomputable def d3592 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d3547 (.split 14 6 l672 (.split 14 7 l613 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3591 (.dead 14)))))))))))))
noncomputable def d3599 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3592 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3600 : Cert := (.split 11 0 d3504 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d3520 (.split 11 6 l55 (.split 11 7 l693 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3599 (.dead 11)))))))))))))
noncomputable def d3619 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3636 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3643 : Cert := (.split 12 0 d3619 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3636 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3660 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3677 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3684 : Cert := (.split 12 0 d3660 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3677 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3691 : Cert := (.split 10 0 d3643 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d3684 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d3699 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d3691 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d3715 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3742 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3784 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3785 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l214 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d3784 (.dead 4)))))))))))))
noncomputable def d3786 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3785 (.dead 12)))))))))))))
noncomputable def d3787 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d3742 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3786 (.dead 14)))))))))))))
noncomputable def d3794 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3787 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3795 : Cert := (.split 11 0 d3699 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d3715 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3794 (.dead 11)))))))))))))
noncomputable def d3812 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3829 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3836 : Cert := (.split 12 0 d3812 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3829 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3853 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l256 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d3870 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3877 : Cert := (.split 12 0 d3853 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d3870 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d3884 : Cert := (.split 10 0 d3836 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d3877 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d3892 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d3884 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d3908 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3935 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d3977 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d3978 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l260 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d3977 (.dead 4)))))))))))))
noncomputable def d3979 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l228 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d3978 (.dead 12)))))))))))))
noncomputable def d3980 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d3935 (.split 14 6 l261 (.split 14 7 l236 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d3979 (.dead 14)))))))))))))
noncomputable def d3987 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d3980 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d3988 : Cert := (.split 11 0 d3892 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d3908 (.split 11 6 l55 (.split 11 7 l227 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d3987 (.dead 11)))))))))))))
noncomputable def d4009 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4026 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4033 : Cert := (.split 12 0 d4009 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4026 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d4050 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l662 (.split 4 8 l117 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4067 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l679 (.split 0 8 l642 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4074 : Cert := (.split 12 0 d4050 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4067 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l244 (.dead 12)))))))))))))
noncomputable def d4081 : Cert := (.split 10 0 d4033 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d4074 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d4089 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d4081 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d4105 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l668 (.split 0 8 l153 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4132 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l674 (.split 0 8 l188 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4174 : Cert := (.split 13 0 l631 (.split 13 1 l105 (.split 13 2 l507 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l582 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l510 (.split 13 11 l511 (.split 13 12 l583 (.split 13 14 l676 (.dead 13)))))))))))))
noncomputable def d4175 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l687 (.split 4 7 l671 (.split 4 8 l172 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d4174 (.dead 4)))))))))))))
noncomputable def d4176 : Cert := (.split 12 0 l624 (.split 12 1 l104 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d4175 (.dead 12)))))))))))))
noncomputable def d4177 : Cert := (.split 14 1 l251 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d4132 (.split 14 6 l688 (.split 14 7 l653 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d4176 (.dead 14)))))))))))))
noncomputable def d4184 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d4177 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d4185 : Cert := (.split 11 0 d4089 (.split 11 1 l103 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d4105 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d4184 (.dead 11)))))))))))))
noncomputable def d4187 : Cert := (.split 5 0 l18 (.split 5 1 d3600 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d3795 (.split 5 8 d3988 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d4185 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d4189 : Cert := (.split 7 0 l29 (.split 7 2 l30 (.split 7 3 l567 (.split 7 4 d2620 (.split 7 5 l31 (.split 7 6 d3402 (.split 7 9 l32 (.split 7 10 l33 (.split 7 11 l34 (.split 7 12 l568 (.split 7 13 d4187 (.split 7 14 l35 (.dead 7)))))))))))))
noncomputable def d4216 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4233 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 (.leaf [6,1,3,12,5] [10,0,8,13] 1 0) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4240 : Cert := (.split 12 0 d4216 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4233 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4257 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4274 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 (.leaf [6,1,3,12,5] [10,4,0,8,13] 1 1) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4281 : Cert := (.split 12 0 d4257 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4274 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4288 : Cert := (.split 10 0 d4240 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d4281 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d4296 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d4288 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d4312 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4339 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4381 : Cert := (.split 13 0 l631 (.split 13 1 l698 (.split 13 2 l699 (.split 13 3 l700 (.split 13 5 l647 (.split 13 6 l701 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l702 (.split 13 11 l703 (.split 13 12 l704 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d4382 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l670 (.split 4 7 l171 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d4381 (.dead 4)))))))))))))
noncomputable def d4383 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d4382 (.dead 12)))))))))))))
noncomputable def d4384 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d4339 (.split 14 6 l672 (.split 14 7 l613 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d4383 (.dead 14)))))))))))))
noncomputable def d4391 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d4384 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d4392 : Cert := (.split 11 0 d4296 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d4312 (.split 11 6 l55 (.split 11 7 l693 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d4391 (.dead 11)))))))))))))
noncomputable def d4411 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4428 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 (.leaf [6,1,3,12,5] [10,0,8,13] 0 0) (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4435 : Cert := (.split 12 0 d4411 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4428 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4452 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4469 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4476 : Cert := (.split 12 0 d4452 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4469 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4483 : Cert := (.split 10 0 d4435 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d4476 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d4491 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d4483 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d4507 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4534 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4576 : Cert := (.split 13 0 l631 (.split 13 1 l698 (.split 13 2 l699 (.split 13 3 l700 (.split 13 5 l647 (.split 13 6 l701 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l702 (.split 13 11 l703 (.split 13 12 l704 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d4577 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l234 (.split 4 7 l171 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d4576 (.dead 4)))))))))))))
noncomputable def d4578 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d4577 (.dead 12)))))))))))))
noncomputable def d4579 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d4534 (.split 14 6 l235 (.split 14 7 l218 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d4578 (.dead 14)))))))))))))
noncomputable def d4586 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d4579 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d4587 : Cert := (.split 11 0 d4491 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d4507 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d4586 (.dead 11)))))))))))))
noncomputable def d4604 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4621 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4628 : Cert := (.split 12 0 d4604 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4621 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4645 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l230 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4662 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4669 : Cert := (.split 12 0 d4645 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4662 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4676 : Cert := (.split 10 0 d4628 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d4669 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d4684 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d4676 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d4700 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4727 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4769 : Cert := (.split 13 0 l631 (.split 13 1 l698 (.split 13 2 l699 (.split 13 3 l700 (.split 13 5 l647 (.split 13 6 l701 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l702 (.split 13 11 l703 (.split 13 12 l704 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d4770 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l234 (.split 4 7 l171 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d4769 (.dead 4)))))))))))))
noncomputable def d4771 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d4770 (.dead 12)))))))))))))
noncomputable def d4772 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d4727 (.split 14 6 l235 (.split 14 7 l718 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d4771 (.dead 14)))))))))))))
noncomputable def d4779 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d4772 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d4780 : Cert := (.split 11 0 d4684 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d4700 (.split 11 6 l55 (.split 11 7 l716 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d4779 (.dead 11)))))))))))))
noncomputable def d4801 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4818 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4825 : Cert := (.split 12 0 d4801 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4818 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4842 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l116 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d4859 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l641 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4866 : Cert := (.split 12 0 d4842 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d4859 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l134 (.dead 12)))))))))))))
noncomputable def d4873 : Cert := (.split 10 0 d4825 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d4866 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d4881 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d4873 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d4897 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l152 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4924 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l187 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d4966 : Cert := (.split 13 0 l631 (.split 13 1 l698 (.split 13 2 l699 (.split 13 3 l700 (.split 13 5 l647 (.split 13 6 l701 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l702 (.split 13 11 l703 (.split 13 12 l704 (.split 13 14 l627 (.dead 13)))))))))))))
noncomputable def d4967 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l687 (.split 4 7 l171 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d4966 (.dead 4)))))))))))))
noncomputable def d4968 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d4967 (.dead 12)))))))))))))
noncomputable def d4969 : Cert := (.split 14 1 l181 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d4924 (.split 14 6 l688 (.split 14 7 l653 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d4968 (.dead 14)))))))))))))
noncomputable def d4976 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d4969 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d4977 : Cert := (.split 11 0 d4881 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d4897 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d4976 (.dead 11)))))))))))))
noncomputable def d4979 : Cert := (.split 5 0 l18 (.split 5 1 d4392 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d4587 (.split 5 8 d4780 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d4977 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d4998 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5015 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,8,13] 1 0) (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5022 : Cert := (.split 12 0 d4998 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5015 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5039 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5056 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,4,0,7,8,13] 1 1) (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5063 : Cert := (.split 12 0 d5039 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5056 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5070 : Cert := (.split 10 0 d5022 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d5063 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d5078 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d5070 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d5094 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5121 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5163 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 (.leaf [6,2,9,11,14,13] [10,4,0,5,1,3] 1 0) (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 (.leaf [6,2,9,11,14,13] [10,4,0,5,1,3] 0 0) (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 (.leaf [6,2,9,11,14,13] [10,4,0,5,1,3] 2 0) (.split 13 11 (.leaf [6,2,9,11,14,13] [10,4,0,5,1,3] 3 0) (.split 13 12 (.leaf [6,2,9,11,14,13,12] [10,4,0,5,1,3] 5 0) (.split 13 14 (.leaf [6,2,9,11,14,13] [10,4,0,5,1,3] 4 0) (.dead 13)))))))))))))
noncomputable def d5164 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l670 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d5163 (.dead 4)))))))))))))
noncomputable def d5165 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d5164 (.dead 12)))))))))))))
noncomputable def d5166 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d5121 (.split 14 6 l672 (.split 14 7 l613 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d5165 (.dead 14)))))))))))))
noncomputable def d5173 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d5166 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d5174 : Cert := (.split 11 0 d5078 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d5094 (.split 11 6 l55 (.split 11 7 l693 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d5173 (.dead 11)))))))))))))
noncomputable def d5193 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5210 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 (.leaf [6,1,3,12,5] [10,0,7,8,13] 0 0) (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5217 : Cert := (.split 12 0 d5193 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5210 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5234 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5251 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5258 : Cert := (.split 12 0 d5234 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5251 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5265 : Cert := (.split 10 0 d5217 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d5258 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d5273 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d5265 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d5289 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5316 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5358 : Cert := (.split 13 0 l631 (.split 13 1 l735 (.split 13 2 (.leaf [6,2,3,12,13] [10,4,0,5] 1 1) (.split 13 3 l737 (.split 13 5 l647 (.split 13 6 (.leaf [6,1,13] [10,4,0,5] 0 1) (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 (.leaf [6,1,3,12,13,9] [10,4,0,5] 2 1) (.split 13 11 (.leaf [6,1,3,12,13,11] [10,4,0,5] 2 1) (.split 13 12 (.leaf [6,1,13,12] [10,4,0,5] 2 1) (.split 13 14 (.leaf [6,1,13,14] [10,4,0,5] 2 1) (.dead 13)))))))))))))
noncomputable def d5359 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l214 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d5358 (.dead 4)))))))))))))
noncomputable def d5360 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d5359 (.dead 12)))))))))))))
noncomputable def d5361 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d5316 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d5360 (.dead 14)))))))))))))
noncomputable def d5368 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d5361 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d5369 : Cert := (.split 11 0 d5273 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d5289 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d5368 (.dead 11)))))))))))))
noncomputable def d5386 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l747 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5403 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5410 : Cert := (.split 12 0 d5386 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5403 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5427 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l747 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5444 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5451 : Cert := (.split 12 0 d5427 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5444 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5458 : Cert := (.split 10 0 d5410 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d5451 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d5466 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d5458 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d5482 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5509 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5551 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 l753 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 (.leaf [6,2,9,11,14,13,7] [10,4,0,5,8,1,3] 0 0) (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d5552 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l751 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d5551 (.dead 4)))))))))))))
noncomputable def d5553 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d5552 (.dead 12)))))))))))))
noncomputable def d5554 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d5509 (.split 14 6 l752 (.split 14 7 l718 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d5553 (.dead 14)))))))))))))
noncomputable def d5561 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d5554 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d5562 : Cert := (.split 11 0 d5466 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d5482 (.split 11 6 l55 (.split 11 7 l716 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d5561 (.dead 11)))))))))))))
noncomputable def d5583 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5600 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5607 : Cert := (.split 12 0 d5583 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5600 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5624 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5641 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5648 : Cert := (.split 12 0 d5624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5641 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5655 : Cert := (.split 10 0 d5607 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d5648 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d5663 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d5655 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d5679 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5706 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5748 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 l753 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d5749 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l687 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d5748 (.dead 4)))))))))))))
noncomputable def d5750 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d5749 (.dead 12)))))))))))))
noncomputable def d5751 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d5706 (.split 14 6 l688 (.split 14 7 l653 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d5750 (.dead 14)))))))))))))
noncomputable def d5758 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d5751 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d5759 : Cert := (.split 11 0 d5663 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d5679 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d5758 (.dead 11)))))))))))))
noncomputable def d5761 : Cert := (.split 5 0 l18 (.split 5 1 d5174 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d5369 (.split 5 8 d5562 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d5759 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d5783 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5800 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5807 : Cert := (.split 12 0 d5783 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5800 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5824 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l661 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5841 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5848 : Cert := (.split 12 0 d5824 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5841 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d5855 : Cert := (.split 10 0 d5807 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d5848 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d5863 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d5855 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d5879 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5906 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d5948 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 l753 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d5949 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l670 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d5948 (.dead 4)))))))))))))
noncomputable def d5950 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l694 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d5949 (.dead 12)))))))))))))
noncomputable def d5951 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d5906 (.split 14 6 l672 (.split 14 7 l613 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d5950 (.dead 14)))))))))))))
noncomputable def d5958 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d5951 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d5959 : Cert := (.split 11 0 d5863 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d5879 (.split 11 6 l55 (.split 11 7 l693 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d5958 (.dead 11)))))))))))))
noncomputable def d5978 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d5995 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6002 : Cert := (.split 12 0 d5978 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d5995 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6019 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l199 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d6036 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6043 : Cert := (.split 12 0 d6019 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d6036 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6050 : Cert := (.split 10 0 d6002 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d6043 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d6058 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d6050 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d6074 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6101 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6143 : Cert := (.split 13 0 l631 (.split 13 1 l735 (.split 13 2 l753 (.split 13 3 l737 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d6144 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l214 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d6143 (.dead 4)))))))))))))
noncomputable def d6145 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l197 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d6144 (.dead 12)))))))))))))
noncomputable def d6146 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d6101 (.split 14 6 l217 (.split 14 7 l218 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d6145 (.dead 14)))))))))))))
noncomputable def d6153 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d6146 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d6154 : Cert := (.split 11 0 d6058 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d6074 (.split 11 6 l55 (.split 11 7 l196 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d6153 (.dead 11)))))))))))))
noncomputable def d6171 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l747 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d6188 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6195 : Cert := (.split 12 0 d6171 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d6188 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6212 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l747 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d6229 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6236 : Cert := (.split 12 0 d6212 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d6229 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6243 : Cert := (.split 10 0 d6195 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d6236 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d6251 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d6243 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d6267 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6294 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6336 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 l753 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 (.leaf [6,2,9,11,14,13,7] [10,4,0,5,8,1,3] 5 0) (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d6337 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l751 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d6336 (.dead 4)))))))))))))
noncomputable def d6338 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l717 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d6337 (.dead 12)))))))))))))
noncomputable def d6339 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d6294 (.split 14 6 l752 (.split 14 7 l718 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d6338 (.dead 14)))))))))))))
noncomputable def d6346 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d6339 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d6347 : Cert := (.split 11 0 d6251 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d6267 (.split 11 6 l55 (.split 11 7 l716 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d6346 (.dead 11)))))))))))))
noncomputable def d6368 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d6385 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6392 : Cert := (.split 12 0 d6368 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d6385 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6409 : Cert := (.split 4 1 l587 (.split 4 2 l590 (.split 4 3 l114 (.split 4 5 l683 (.split 4 7 l719 (.split 4 8 l705 (.split 4 9 l591 (.split 4 10 l118 (.split 4 11 l592 (.split 4 12 l119 (.split 4 13 l120 (.split 4 14 l121 (.dead 4)))))))))))))
noncomputable def d6426 : Cert := (.split 0 1 l601 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l640 (.split 0 7 l744 (.split 0 8 l713 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l643 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6433 : Cert := (.split 12 0 d6409 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 d6426 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 l720 (.dead 12)))))))))))))
noncomputable def d6440 : Cert := (.split 10 0 d6392 (.split 10 1 l122 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l200 (.split 10 6 d6433 (.split 10 7 l124 (.split 10 8 l125 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l588 (.dead 10)))))))))))))
noncomputable def d6448 : Cert := (.split 14 1 l126 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 l201 (.split 14 6 d6440 (.split 14 7 l128 (.split 14 8 l129 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 l589 (.dead 14)))))))))))))
noncomputable def d6464 : Cert := (.split 0 1 l606 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l151 (.split 0 7 l723 (.split 0 8 l708 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l607 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6491 : Cert := (.split 0 1 l614 (.split 0 2 l0 (.split 0 3 l557 (.split 0 4 l186 (.split 0 7 l727 (.split 0 8 l711 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l558 (.split 0 13 l615 (.split 0 14 l4 (.dead 0)))))))))))))
noncomputable def d6533 : Cert := (.split 13 0 l631 (.split 13 1 l734 (.split 13 2 l753 (.split 13 3 l508 (.split 13 5 l647 (.split 13 6 l754 (.split 13 7 l654 (.split 13 8 l681 (.split 13 9 l756 (.split 13 11 l757 (.split 13 12 l758 (.split 13 14 l759 (.dead 13)))))))))))))
noncomputable def d6534 : Cert := (.split 4 1 l611 (.split 4 2 l628 (.split 4 3 l169 (.split 4 5 l687 (.split 4 7 l725 (.split 4 8 l710 (.split 4 9 l629 (.split 4 10 l173 (.split 4 11 l630 (.split 4 12 l174 (.split 4 13 l175 (.split 4 14 d6533 (.dead 4)))))))))))))
noncomputable def d6535 : Cert := (.split 12 0 l624 (.split 12 1 l697 (.split 12 2 l573 (.split 12 3 l574 (.split 12 4 l575 (.split 12 5 l646 (.split 12 6 l576 (.split 12 7 l652 (.split 12 8 l577 (.split 12 9 l578 (.split 12 11 l579 (.split 12 14 d6534 (.dead 12)))))))))))))
noncomputable def d6536 : Cert := (.split 14 1 l726 (.split 14 2 l60 (.split 14 3 l580 (.split 14 5 d6491 (.split 14 6 l688 (.split 14 7 l653 (.split 14 8 l680 (.split 14 9 l61 (.split 14 10 l62 (.split 14 11 l63 (.split 14 12 l581 (.split 14 13 d6535 (.dead 14)))))))))))))
noncomputable def d6543 : Cert := (.split 10 0 l215 (.split 10 1 l177 (.split 10 2 l50 (.split 10 3 l571 (.split 10 5 l216 (.split 10 6 d6536 (.split 10 7 l179 (.split 10 8 l180 (.split 10 9 l51 (.split 10 11 l52 (.split 10 12 l572 (.split 10 13 l612 (.dead 10)))))))))))))
noncomputable def d6544 : Cert := (.split 11 0 d6448 (.split 11 1 l526 (.split 11 2 l53 (.split 11 4 l54 (.split 11 5 d6464 (.split 11 6 l55 (.split 11 7 l651 (.split 11 8 l56 (.split 11 9 l57 (.split 11 12 l58 (.split 11 13 l59 (.split 11 14 d6543 (.dead 11)))))))))))))
noncomputable def d6546 : Cert := (.split 5 0 l18 (.split 5 1 d5959 (.split 5 2 l19 (.split 5 3 l565 (.split 5 4 d6154 (.split 5 8 d6347 (.split 5 9 l20 (.split 5 10 l21 (.split 5 11 l22 (.split 5 12 l566 (.split 5 13 d6544 (.split 5 14 l23 (.dead 5)))))))))))))
noncomputable def d6548 : Cert := (.split 7 0 l29 (.split 7 2 l30 (.split 7 3 l567 (.split 7 4 d4979 (.split 7 5 l31 (.split 7 6 d5761 (.split 7 9 l32 (.split 7 10 l33 (.split 7 11 l34 (.split 7 12 l568 (.split 7 13 d6546 (.split 7 14 l35 (.dead 7)))))))))))))
noncomputable def d6550 : Cert := (.split 8 0 l36 (.split 8 2 l37 (.split 8 3 (.leaf [6,1,13,4] [10,14,0,5,7,8,3] 0 0) (.split 8 4 d4189 (.split 8 5 l38 (.split 8 7 l39 (.split 8 9 l40 (.split 8 10 l41 (.split 8 11 l42 (.split 8 12 (.leaf [6,1,13,4] [10,14,0,5,7,8,12] 0 0) (.split 8 13 d6548 (.split 8 14 l43 (.dead 8)))))))))))))
noncomputable def d6552 : Cert := (.split 1 0 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1] 0 2) (.split 1 4 d985 (.split 1 5 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1] 0 3) (.split 1 6 d999 (.split 1 7 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1] 0 4) (.split 1 8 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1,8] 0 5) (.split 1 9 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1,9,11] 0 0) (.split 1 10 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1] 0 0) (.split 1 11 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1,11] 0 0) (.split 1 12 d1833 (.split 1 13 d6550 (.split 1 14 (.leaf [6,2,3,12,13,4] [10,14,0,5,7,1] 0 1) (.dead 1)))))))))))))
noncomputable def cert : Cert := d6552

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 6 10 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30065_aux

theorem PEqualNP.Outside.L_lib_30065 : let N : List (List ℕ) := [[5, 6], [2, 3], [3, 9], [10, 12], [0, 6], [6, 7], [1, 2], [1, 8], [1, 6], [3, 11], [4, 14], [3, 10], [10, 13], [4, 10], [0, 4]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30065_aux.sound 15 PEqualNP.Outside.L_lib_30065_aux.NN 6 10 PEqualNP.Outside.L_lib_30065_aux.arcs PEqualNP.Outside.L_lib_30065_aux.cert (by decide) PEqualNP.Outside.L_lib_30065_aux.ok
