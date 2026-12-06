import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29761_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,35,67,68,100,106,133,134,166,172,192,206,225,232,258,265,289,290,324,331,356,357,390,397,416,422,448,449]

noncomputable def l0 : Cert := (.leaf [13,0,3,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l1 : Cert := (.leaf [13,0,5,12] [14,1,2,4,6] 0 0)
noncomputable def l2 : Cert := (.leaf [13,0,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l3 : Cert := (.leaf [13,0,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l4 : Cert := (.leaf [13,0,12] [14,1,2,4,6] 0 0)
noncomputable def l5 : Cert := (.leaf [13,0] [14,1,2,4,6] 0 0)
noncomputable def l6 : Cert := (.leaf [13,0,7,8,2,3,10,11,5,12] [14,1,4,6] 0 0)
noncomputable def l7 : Cert := (.leaf [13,0,7,8,2,4,5,12] [14,1,6] 0 0)
noncomputable def l8 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,9] 1 1)
noncomputable def l9 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1] 1 0)
noncomputable def l19 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3] 1 1)
noncomputable def l20 : Cert := (.leaf [13,0,7,8,2,4,5,12] [14,1,3,6] 0 0)
noncomputable def l21 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,9] 1 1)
noncomputable def l22 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3] 1 0)
noncomputable def l30 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5] 1 1)
noncomputable def l31 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5] 1 2)
noncomputable def l32 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,9] 1 1)
noncomputable def l33 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5] 1 3)
noncomputable def l34 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5] 1 4)
noncomputable def l35 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5] 1 0)
noncomputable def l36 : Cert := (.leaf [13,0,7] [14,1,2,4,6] 1 0)
noncomputable def l37 : Cert := (.leaf [13,0,7,3,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l38 : Cert := (.leaf [13,0,7,5,12] [14,1,2,4,6] 0 0)
noncomputable def l39 : Cert := (.leaf [13,0,7,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l40 : Cert := (.leaf [13,0,7,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l41 : Cert := (.leaf [13,0,7,12] [14,1,2,4,6] 0 0)
noncomputable def l42 : Cert := (.leaf [13,0,7] [14,1,2,4,6] 0 0)
noncomputable def l51 : Cert := (.leaf [13,0,7,8,9] [14,1,2,4,6] 1 0)
noncomputable def l52 : Cert := (.leaf [13,0,7,8,9,3,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l53 : Cert := (.leaf [13,0,7,8,9,5,12] [14,1,2,4,6] 0 0)
noncomputable def l54 : Cert := (.leaf [13,0,7,8,9] [14,1,2,4,6] 2 0)
noncomputable def l55 : Cert := (.leaf [13,0,7,8,9] [14,1,2,4,6] 3 0)
noncomputable def l56 : Cert := (.leaf [13,0,7,8,9,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l57 : Cert := (.leaf [13,0,7,8,9,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l58 : Cert := (.leaf [13,0,7,8,9,12] [14,1,2,4,6] 0 0)
noncomputable def l59 : Cert := (.leaf [13,0,7,8,9] [14,1,2,4,6] 0 0)
noncomputable def l60 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10] 1 1)
noncomputable def l61 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10] 1 2)
noncomputable def l62 : Cert := (.leaf [13,0,7,8,2,4,5,12] [14,1,3,10,6] 0 0)
noncomputable def l63 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,9] 1 1)
noncomputable def l64 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10] 1 0)
noncomputable def l65 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11] 1 1)
noncomputable def l66 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11] 1 2)
noncomputable def l67 : Cert := (.leaf [13,0,7,8,2,4,5,12] [14,1,3,10,11,6] 0 0)
noncomputable def l68 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,9] 1 1)
noncomputable def l69 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11] 1 3)
noncomputable def l70 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11] 1 0)
noncomputable def l71 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 1)
noncomputable def l72 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 2)
noncomputable def l73 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 5)
noncomputable def l74 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12,9] 1 1)
noncomputable def l75 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 3)
noncomputable def l76 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 4)
noncomputable def l77 : Cert := (.leaf [13,0,7,8,2,4,6] [14,1,3,10,11,5,12] 1 0)
noncomputable def l78 : Cert := (.leaf [13,1,3,10,11,5,12] [14,0,7,8,2,4,6] 0 1)
noncomputable def l79 : Cert := (.leaf [13,3,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l80 : Cert := (.leaf [13,5,12] [14,1,2,4,6] 0 0)
noncomputable def l81 : Cert := (.leaf [13,9,1,3,10,11,5,12] [14,0,7,8,2,4,6] 0 1)
noncomputable def l82 : Cert := (.leaf [13,10,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l83 : Cert := (.leaf [13,11,5,12] [14,1,2,4,6] 0 0)
noncomputable def l84 : Cert := (.leaf [13,12] [14,1,2,4,6] 0 0)
noncomputable def l91 : Cert := (.leaf [13,0,4,6] [14,1,2] 1 1)
noncomputable def l92 : Cert := (.leaf [13,0,6] [14,1,2] 1 1)
noncomputable def l93 : Cert := (.leaf [13,6,3,4] [14,1,2] 1 1)
noncomputable def l94 : Cert := (.leaf [13,6,4] [14,1,2] 1 1)
noncomputable def l95 : Cert := (.leaf [13,6,5] [14,1,2] 1 1)
noncomputable def l96 : Cert := (.leaf [13,6,10,4] [14,1,2] 1 1)
noncomputable def l97 : Cert := (.leaf [13,6,11,4] [14,1,2] 1 1)
noncomputable def l98 : Cert := (.leaf [13,6,12] [14,1,2] 1 1)
noncomputable def l99 : Cert := (.leaf [13,6] [14,1,2] 0 1)
noncomputable def l100 : Cert := (.leaf [13,0,7,4,6] [14,1,2] 1 1)
noncomputable def l101 : Cert := (.leaf [13,0,7,6] [14,1,2] 1 1)
noncomputable def l106 : Cert := (.leaf [13,4,5,12] [14,1,2] 0 1)
noncomputable def l112 : Cert := (.leaf [13,6,1,2] [14,0,7,8,9] 2 0)
noncomputable def l113 : Cert := (.leaf [13,6,2,1] [14,0,7,8,9] 2 0)
noncomputable def l114 : Cert := (.leaf [13,2,1] [14,0,7,8,9] 1 0)
noncomputable def l115 : Cert := (.leaf [13,6,7,1,2] [14,0,8,9] 3 0)
noncomputable def l116 : Cert := (.leaf [13,6,7,1,2] [14,0,9] 3 0)
noncomputable def l117 : Cert := (.leaf [13,6,7,1,2] [14,0] 3 0)
noncomputable def l118 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1] 1 1)
noncomputable def l119 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1,3] 1 1)
noncomputable def l120 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1,3,10,11,5] 1 1)
noncomputable def l121 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1,3,10] 1 1)
noncomputable def l122 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1,3,10,11] 1 1)
noncomputable def l123 : Cert := (.leaf [13,6,7,8,2,4] [14,0,1,3,10,11,5,12] 1 1)
noncomputable def l124 : Cert := (.leaf [13,0,2,4,6] [14,1,7] 1 1)
noncomputable def l125 : Cert := (.leaf [13,0,2,4,6] [14,1,8] 1 1)
noncomputable def l126 : Cert := (.leaf [13,0,2,4,6] [14,1,3,7] 1 1)
noncomputable def l127 : Cert := (.leaf [13,0,2,4,6] [14,1,3,8] 1 1)
noncomputable def l129 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,5,7] 1 1)
noncomputable def l130 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,5,8] 1 1)
noncomputable def l131 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,7] 1 1)
noncomputable def l132 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,8] 1 1)
noncomputable def l133 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,7] 1 1)
noncomputable def l134 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,8] 1 1)
noncomputable def l135 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,5,12,7] 1 1)
noncomputable def l137 : Cert := (.leaf [13,7,1,3,10,11,5,12] [14,0,2,4,6] 0 1)
noncomputable def l139 : Cert := (.leaf [13,6,7,1] [14,0,2,4,5,12] 0 2)
noncomputable def l140 : Cert := (.leaf [13,6,7,1,3] [14,0,2,4,5,12] 0 2)
noncomputable def l141 : Cert := (.leaf [13,6,7,1,3,10] [14,0,2,4,5,12] 0 2)
noncomputable def l142 : Cert := (.leaf [13,6,7,1,3,10,11] [14,0,2,4,5,12] 0 2)
noncomputable def l143 : Cert := (.leaf [13,6,7,1,5] [14,0,2,3,10,11] 1 2)
noncomputable def l144 : Cert := (.leaf [13,6,7,1,12] [14,0,2,3,10,11] 1 2)
noncomputable def l145 : Cert := (.leaf [13,0,2,3] [14,1,10,4,6] 2 0)
noncomputable def l147 : Cert := (.leaf [13,0,2,3,11] [14,1,10,4,6] 2 0)
noncomputable def l155 : Cert := (.leaf [13,0,2,3,10] [14,1,11,4,6] 2 0)
noncomputable def l159 : Cert := (.leaf [13,0,2,4,5] [14,1,3,10,11,12,6] 2 0)
noncomputable def l160 : Cert := (.leaf [13,0,2,4,5] [14,1,3,10,11,12,6] 3 0)
noncomputable def l161 : Cert := (.leaf [13,0,2,4,5] [14,1,3,10,11,12,6] 0 0)
noncomputable def l162 : Cert := (.leaf [13,6,7,1] [14,0,2,4,5,12] 0 3)
noncomputable def l163 : Cert := (.leaf [13,6,7,1,3] [14,0,2,4,5,12] 0 3)
noncomputable def l164 : Cert := (.leaf [13,6,7,1,3,10] [14,0,2,4,5,12] 0 3)
noncomputable def l165 : Cert := (.leaf [13,6,7,1,3,10,11] [14,0,2,4,5,12] 0 3)
noncomputable def l166 : Cert := (.leaf [13,0,2,3,5,12] [14,1,10,4,6] 0 0)
noncomputable def l167 : Cert := (.leaf [13,0,2,3,12] [14,1,10,4,6] 0 0)
noncomputable def l170 : Cert := (.leaf [13,0,2,3,10,5,12] [14,1,11,4,6] 0 0)
noncomputable def l171 : Cert := (.leaf [13,0,2,3,10,12] [14,1,11,4,6] 0 0)
noncomputable def l175 : Cert := (.leaf [13,6,8,2,4] [14,0,1] 1 1)
noncomputable def l176 : Cert := (.leaf [13,6,8,2,4] [14,1,7] 1 1)
noncomputable def l177 : Cert := (.leaf [13,6,8,2,4] [14,0,1,3] 1 1)
noncomputable def l178 : Cert := (.leaf [13,6,8,2,4] [14,1,3,7] 1 1)
noncomputable def l179 : Cert := (.leaf [13,6,8,2,4] [14,0,1,3,10,11,5] 1 1)
noncomputable def l180 : Cert := (.leaf [13,6,8,2,4] [14,1,3,10,11,5,7] 1 1)
noncomputable def l183 : Cert := (.leaf [13,6,8,2,4] [14,0,1,3,10] 1 1)
noncomputable def l184 : Cert := (.leaf [13,6,8,2,4] [14,1,3,10,7] 1 1)
noncomputable def l185 : Cert := (.leaf [13,6,8,2,4] [14,0,1,3,10,11] 1 1)
noncomputable def l186 : Cert := (.leaf [13,6,8,2,4] [14,1,3,10,11,7] 1 1)
noncomputable def l187 : Cert := (.leaf [13,6,8,2,4] [14,0,1,3,10,11,5,12] 1 1)
noncomputable def l188 : Cert := (.leaf [13,6,8,2,4] [14,1,3,10,11,5,12,7] 1 1)
noncomputable def l189 : Cert := (.leaf [13,0,7,2,4,6] [14,1,8] 1 1)
noncomputable def l190 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,8] 1 1)
noncomputable def l192 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,5,8] 1 1)
noncomputable def l193 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,8] 1 1)
noncomputable def l194 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,8] 1 1)
noncomputable def l195 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,5,12,8] 1 1)
noncomputable def l196 : Cert := (.leaf [13,8,1,3,10,11,5,12] [14,0,7,2,4,6] 0 1)
noncomputable def l201 : Cert := (.leaf [13,6,8,1,5] [14,0,2,3,10,11] 1 2)
noncomputable def l202 : Cert := (.leaf [13,6,8,1,12] [14,0,2,3,10,11] 1 2)
noncomputable def l207 : Cert := (.leaf [13,7,1,2] [14,0,8,9] 2 0)
noncomputable def l212 : Cert := (.leaf [13,6,8,1,5] [14,0,7,2,3,10,11] 1 3)
noncomputable def l213 : Cert := (.leaf [13,6,8,1,12] [14,0,7,2,3,10,11] 1 3)
noncomputable def l214 : Cert := (.leaf [13,0,7,2,3] [14,1,10,4,6] 3 0)
noncomputable def l216 : Cert := (.leaf [13,0,7,2,3,11] [14,1,10,4,6] 3 0)
noncomputable def l224 : Cert := (.leaf [13,0,7,2,3,10] [14,1,11,4,6] 3 0)
noncomputable def l228 : Cert := (.leaf [13,0,7,2,4,5] [14,1,3,10,11,12,6] 3 0)
noncomputable def l229 : Cert := (.leaf [13,0,7,2,4,5] [14,1,3,10,11,12,6] 4 0)
noncomputable def l230 : Cert := (.leaf [13,0,7,2,4,5] [14,1,3,10,11,12,6] 0 0)
noncomputable def l235 : Cert := (.leaf [13,0,7,2,3,5,12] [14,1,10,4,6] 0 0)
noncomputable def l236 : Cert := (.leaf [13,0,7,2,3,12] [14,1,10,4,6] 0 0)
noncomputable def l239 : Cert := (.leaf [13,0,7,2,3,10,5,12] [14,1,11,4,6] 0 0)
noncomputable def l240 : Cert := (.leaf [13,0,7,2,3,10,12] [14,1,11,4,6] 0 0)
noncomputable def l243 : Cert := (.leaf [13,6,9,2,4] [14,0,1] 1 1)
noncomputable def l244 : Cert := (.leaf [13,6,9,2,4] [14,1,7] 1 1)
noncomputable def l245 : Cert := (.leaf [13,6,9,2,4] [14,1,8] 1 1)
noncomputable def l246 : Cert := (.leaf [13,6,9,2,4] [14,0,1,3] 1 1)
noncomputable def l247 : Cert := (.leaf [13,6,9,2,4] [14,1,3,7] 1 1)
noncomputable def l248 : Cert := (.leaf [13,6,9,2,4] [14,1,3,8] 1 1)
noncomputable def l250 : Cert := (.leaf [13,6,9,2,4] [14,0,1,3,10,11,5] 1 1)
noncomputable def l251 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,5,7] 1 1)
noncomputable def l252 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,5,8] 1 1)
noncomputable def l254 : Cert := (.leaf [13,6,9,2,4] [14,0,1,3,10] 1 1)
noncomputable def l255 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,7] 1 1)
noncomputable def l256 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,8] 1 1)
noncomputable def l257 : Cert := (.leaf [13,6,9,2,4] [14,0,1,3,10,11] 1 1)
noncomputable def l258 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,7] 1 1)
noncomputable def l259 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,8] 1 1)
noncomputable def l260 : Cert := (.leaf [13,6,9,2,4] [14,0,1,3,10,11,5,12] 1 1)
noncomputable def l261 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,5,12,7] 1 1)
noncomputable def l262 : Cert := (.leaf [13,6,9,2,4] [14,1,3,10,11,5,12,8] 1 1)
noncomputable def l267 : Cert := (.leaf [13,6,9,1,5] [14,0,7,2,3,10,11] 1 3)
noncomputable def l268 : Cert := (.leaf [13,6,9,1,12] [14,0,7,2,3,10,11] 1 3)
noncomputable def l278 : Cert := (.leaf [13,6,9,1,5] [14,0,7,8,2,3,10,11] 1 4)
noncomputable def l279 : Cert := (.leaf [13,6,9,1,12] [14,0,7,8,2,3,10,11] 1 4)
noncomputable def l280 : Cert := (.leaf [13,0,7,8,2,3] [14,1,10,4,6] 4 0)
noncomputable def l282 : Cert := (.leaf [13,6,9,1,10,4] [14,0,7,8,2,3,11] 1 4)
noncomputable def l290 : Cert := (.leaf [13,6,9,1,11,4] [14,0,7,8,2,3,10] 1 4)
noncomputable def l294 : Cert := (.leaf [13,0,7,8,2,4,5] [14,1,3,10,11,12,6] 4 0)
noncomputable def l295 : Cert := (.leaf [13,0,7,8,2,4,5] [14,1,3,10,11,12,6] 5 0)
noncomputable def l296 : Cert := (.leaf [13,0,7,8,2,4,5] [14,1,3,10,11,12,6] 0 0)
noncomputable def l301 : Cert := (.leaf [13,0,7,8,2,3,5,12] [14,1,10,4,6] 0 0)
noncomputable def l302 : Cert := (.leaf [13,0,7,8,2,3,12] [14,1,10,4,6] 0 0)
noncomputable def l305 : Cert := (.leaf [13,0,7,8,2,3,10,5,12] [14,1,11,4,6] 0 0)
noncomputable def l306 : Cert := (.leaf [13,0,7,8,2,3,10,12] [14,1,11,4,6] 0 0)
noncomputable def l309 : Cert := (.leaf [13,0,2,4,6] [14,1,8] 1 0)
noncomputable def l310 : Cert := (.leaf [13,0,2,4,6] [14,1,3,8] 1 0)
noncomputable def l311 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,5,8] 1 0)
noncomputable def l312 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,8] 1 0)
noncomputable def l313 : Cert := (.leaf [13,0,2,4,6] [14,1,3,10,11,8] 1 0)
noncomputable def l320 : Cert := (.leaf [13,0,7,2,4,6] [14,1,8] 1 0)
noncomputable def l321 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,8] 1 0)
noncomputable def l323 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,5,8] 1 0)
noncomputable def l324 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,8] 1 0)
noncomputable def l325 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,8] 1 0)
noncomputable def l326 : Cert := (.leaf [13,0,7,2,4,6] [14,1,3,10,11,5,12,8] 1 0)
noncomputable def l327 : Cert := (.leaf [13,8,9,1,3,10,11,5,12] [14,0,7,2,4,6] 0 1)
noncomputable def l332 : Cert := (.leaf [13,0,2,3,10,11] [14,1,5,6] 2 0)
noncomputable def l333 : Cert := (.leaf [13,0,2,3,10,11] [14,1,12,6] 2 0)
noncomputable def l342 : Cert := (.leaf [13,6,8,9,1,5] [14,0,7,2,3,10,11] 1 3)
noncomputable def l343 : Cert := (.leaf [13,6,8,9,1,12] [14,0,7,2,3,10,11] 1 3)
noncomputable def d63 : Cert := (.split 3 0 l119 (.split 3 1 l19 (.split 3 2 l145 (.split 3 5 (.leaf [13,0,2,3,5,12] [14,1,10,4,6] 2 0) (.split 3 6 l20 (.split 3 7 l126 (.split 3 8 l127 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 (.leaf [13,0,2,3,12] [14,1,10,4,6] 2 0) (.split 3 13 l140 (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d76 : Cert := (.split 10 0 l121 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 (.leaf [13,6,7,1,11,4] [14,0,2,3,10,5,12] 1 2) (.split 10 6 l62 (.split 10 7 l131 (.split 10 8 l132 (.split 10 9 l63 (.split 10 12 (.leaf [13,0,2,3,10,12] [14,1,11,4,6] 2 0) (.split 10 13 l141 (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d80 : Cert := (.split 1 0 l118 (.split 1 4 l6 (.split 1 5 l143 (.split 1 6 l7 (.split 1 7 l124 (.split 1 8 l125 (.split 1 9 l8 (.split 1 10 d63 (.split 1 11 d76 (.split 1 12 l144 (.split 1 13 l139 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d99 : Cert := (.split 5 0 l120 (.split 5 1 l30 (.split 5 2 l159 (.split 5 3 l31 (.split 5 4 l160 (.split 5 7 l129 (.split 5 8 l130 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l161 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d102 : Cert := (.split 11 0 l122 (.split 11 1 l65 (.split 11 2 d80 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l133 (.split 11 8 l134 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d99 (.split 11 13 l142 (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d125 : Cert := (.split 3 0 l119 (.split 3 1 l19 (.split 3 2 l145 (.split 3 5 l166 (.split 3 6 l20 (.split 3 7 l126 (.split 3 8 l127 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 l167 (.split 3 13 l163 (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d138 : Cert := (.split 10 0 l121 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 l170 (.split 10 6 l62 (.split 10 7 l131 (.split 10 8 l132 (.split 10 9 l63 (.split 10 12 l171 (.split 10 13 l164 (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d142 : Cert := (.split 1 0 l118 (.split 1 4 l6 (.split 1 5 l143 (.split 1 6 l7 (.split 1 7 l124 (.split 1 8 l125 (.split 1 9 l8 (.split 1 10 d125 (.split 1 11 d138 (.split 1 12 l144 (.split 1 13 l162 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d161 : Cert := (.split 5 0 l120 (.split 5 1 l30 (.split 5 2 l159 (.split 5 3 l31 (.split 5 4 l160 (.split 5 7 l129 (.split 5 8 l130 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l161 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d164 : Cert := (.split 11 0 l122 (.split 11 1 l65 (.split 11 2 d142 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l133 (.split 11 8 l134 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d161 (.split 11 13 l165 (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d172 : Cert := (.split 12 0 l123 (.split 12 1 l71 (.split 12 2 d102 (.split 12 3 l72 (.split 12 4 d164 (.split 12 5 l73 (.split 12 7 l135 (.split 12 8 (.leaf [13,0,2,4,6] [14,1,3,10,11,5,12,8] 1 1) (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d173 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l137 (.split 13 8 (.leaf [13,8,1,3,10,11,5,12] [14,0,2,4,6] 0 1) (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d172 (.dead 13)))))))))))))
noncomputable def d185 : Cert := (.split 0 2 d173 (.split 0 3 l0 (.split 0 4 l91 (.split 0 5 l1 (.split 0 6 l92 (.split 0 8 l115 (.split 0 9 l116 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 l117 (.dead 0)))))))))))))
noncomputable def d221 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l145 (.split 3 5 l166 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l190 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 l167 (.split 3 13 (.leaf [13,6,8,1,3] [14,0,2,4,5,12] 0 2) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d234 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 l170 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l193 (.split 10 9 l63 (.split 10 12 l171 (.split 10 13 (.leaf [13,6,8,1,3,10] [14,0,2,4,5,12] 0 2) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d238 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l201 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l189 (.split 1 9 l8 (.split 1 10 d221 (.split 1 11 d234 (.split 1 12 l202 (.split 1 13 (.leaf [13,6,8,1] [14,0,2,4,5,12] 0 2) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d257 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l159 (.split 5 3 l31 (.split 5 4 l160 (.split 5 7 l180 (.split 5 8 l192 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l161 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d260 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d238 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l194 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d257 (.split 11 13 (.leaf [13,6,8,1,3,10,11] [14,0,2,4,5,12] 0 2) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d283 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l145 (.split 3 5 l166 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l190 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 l167 (.split 3 13 (.leaf [13,6,8,1,3] [14,0,2,4,5,12] 0 3) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d296 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 l170 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l193 (.split 10 9 l63 (.split 10 12 l171 (.split 10 13 (.leaf [13,6,8,1,3,10] [14,0,2,4,5,12] 0 3) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d300 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l201 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l189 (.split 1 9 l8 (.split 1 10 d283 (.split 1 11 d296 (.split 1 12 l202 (.split 1 13 (.leaf [13,6,8,1] [14,0,2,4,5,12] 0 3) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d319 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l159 (.split 5 3 l31 (.split 5 4 l160 (.split 5 7 l180 (.split 5 8 l192 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l161 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d322 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d300 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l194 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d319 (.split 11 13 (.leaf [13,6,8,1,3,10,11] [14,0,2,4,5,12] 0 3) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d330 : Cert := (.split 12 0 l187 (.split 12 1 l71 (.split 12 2 d260 (.split 12 3 l72 (.split 12 4 d322 (.split 12 5 l73 (.split 12 7 l188 (.split 12 8 l195 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d331 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l137 (.split 13 8 l196 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d330 (.dead 13)))))))))))))
noncomputable def d370 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l214 (.split 3 5 (.leaf [13,6,8,1,10,4] [14,0,7,2,3,5,12] 1 3) (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l190 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 (.leaf [13,0,7,2,3,12] [14,1,10,4,6] 3 0) (.split 3 13 (.leaf [13,6,8,1,3] [14,0,7,2,4,5,12] 0 3) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d383 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 (.leaf [13,6,8,1,11,4] [14,0,7,2,3,10,5,12] 1 3) (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l193 (.split 10 9 l63 (.split 10 12 (.leaf [13,6,8,1,11,4] [14,0,7,2,3,10,12] 1 3) (.split 10 13 (.leaf [13,6,8,1,3,10] [14,0,7,2,4,5,12] 0 3) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d387 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l212 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l189 (.split 1 9 l8 (.split 1 10 d370 (.split 1 11 d383 (.split 1 12 l213 (.split 1 13 (.leaf [13,6,8,1] [14,0,7,2,4,5,12] 0 3) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d406 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l228 (.split 5 3 l31 (.split 5 4 l229 (.split 5 7 l180 (.split 5 8 l192 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l230 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d409 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d387 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l194 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d406 (.split 11 13 (.leaf [13,6,8,1,3,10,11] [14,0,7,2,4,5,12] 0 3) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d432 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l214 (.split 3 5 l235 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l190 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l236 (.split 3 13 (.leaf [13,6,8,1,3] [14,0,7,2,4,5,12] 0 4) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d445 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l239 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l193 (.split 10 9 l63 (.split 10 12 l240 (.split 10 13 (.leaf [13,6,8,1,3,10] [14,0,7,2,4,5,12] 0 4) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d449 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l212 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l189 (.split 1 9 l8 (.split 1 10 d432 (.split 1 11 d445 (.split 1 12 l213 (.split 1 13 (.leaf [13,6,8,1] [14,0,7,2,4,5,12] 0 4) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d468 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l228 (.split 5 3 l31 (.split 5 4 l229 (.split 5 7 l180 (.split 5 8 l192 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l230 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d471 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d449 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l194 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d468 (.split 11 13 (.leaf [13,6,8,1,3,10,11] [14,0,7,2,4,5,12] 0 4) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d479 : Cert := (.split 12 0 l187 (.split 12 1 l71 (.split 12 2 d409 (.split 12 3 l72 (.split 12 4 d471 (.split 12 5 l73 (.split 12 7 l188 (.split 12 8 l195 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d480 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l207 (.split 13 8 l196 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d479 (.dead 13)))))))))))))
noncomputable def d487 : Cert := (.split 0 2 d331 (.split 0 3 l0 (.split 0 4 l91 (.split 0 5 l1 (.split 0 6 l92 (.split 0 8 d480 (.split 0 9 (.leaf [13,6,8,1,2] [14,0,9] 3 0) (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 (.leaf [13,6,8,1,2] [14,0] 3 0) (.dead 0)))))))))))))
noncomputable def d498 : Cert := (.split 7 0 l36 (.split 7 2 d487 (.split 7 3 l37 (.split 7 4 l100 (.split 7 5 l38 (.split 7 6 l101 (.split 7 9 (.leaf [13,6,8,1,2] [14,0,7,9] 3 0) (.split 7 10 l39 (.split 7 11 l40 (.split 7 12 l41 (.split 7 13 l42 (.split 7 14 (.leaf [13,6,8,1,2] [14,0,7] 3 0) (.dead 7)))))))))))))
noncomputable def d523 : Cert := (.split 3 0 l246 (.split 3 1 l19 (.split 3 2 l214 (.split 3 5 l235 (.split 3 6 l20 (.split 3 7 l247 (.split 3 8 l248 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l236 (.split 3 13 (.leaf [13,6,9,1,3] [14,0,7,2,4,5,12] 0 3) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d536 : Cert := (.split 10 0 l254 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l239 (.split 10 6 l62 (.split 10 7 l255 (.split 10 8 l256 (.split 10 9 l63 (.split 10 12 l240 (.split 10 13 (.leaf [13,6,9,1,3,10] [14,0,7,2,4,5,12] 0 3) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d540 : Cert := (.split 1 0 l243 (.split 1 4 l6 (.split 1 5 l267 (.split 1 6 l7 (.split 1 7 l244 (.split 1 8 l245 (.split 1 9 l8 (.split 1 10 d523 (.split 1 11 d536 (.split 1 12 l268 (.split 1 13 (.leaf [13,6,9,1] [14,0,7,2,4,5,12] 0 3) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d559 : Cert := (.split 5 0 l250 (.split 5 1 l30 (.split 5 2 l228 (.split 5 3 l31 (.split 5 4 l229 (.split 5 7 l251 (.split 5 8 l252 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l230 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d562 : Cert := (.split 11 0 l257 (.split 11 1 l65 (.split 11 2 d540 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l258 (.split 11 8 l259 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d559 (.split 11 13 (.leaf [13,6,9,1,3,10,11] [14,0,7,2,4,5,12] 0 3) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d585 : Cert := (.split 3 0 l246 (.split 3 1 l19 (.split 3 2 l214 (.split 3 5 l235 (.split 3 6 l20 (.split 3 7 l247 (.split 3 8 l248 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l236 (.split 3 13 (.leaf [13,6,9,1,3] [14,0,7,2,4,5,12] 0 4) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d598 : Cert := (.split 10 0 l254 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l239 (.split 10 6 l62 (.split 10 7 l255 (.split 10 8 l256 (.split 10 9 l63 (.split 10 12 l240 (.split 10 13 (.leaf [13,6,9,1,3,10] [14,0,7,2,4,5,12] 0 4) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d602 : Cert := (.split 1 0 l243 (.split 1 4 l6 (.split 1 5 l267 (.split 1 6 l7 (.split 1 7 l244 (.split 1 8 l245 (.split 1 9 l8 (.split 1 10 d585 (.split 1 11 d598 (.split 1 12 l268 (.split 1 13 (.leaf [13,6,9,1] [14,0,7,2,4,5,12] 0 4) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d621 : Cert := (.split 5 0 l250 (.split 5 1 l30 (.split 5 2 l228 (.split 5 3 l31 (.split 5 4 l229 (.split 5 7 l251 (.split 5 8 l252 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l230 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d624 : Cert := (.split 11 0 l257 (.split 11 1 l65 (.split 11 2 d602 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l258 (.split 11 8 l259 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d621 (.split 11 13 (.leaf [13,6,9,1,3,10,11] [14,0,7,2,4,5,12] 0 4) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d632 : Cert := (.split 12 0 l260 (.split 12 1 l71 (.split 12 2 d562 (.split 12 3 l72 (.split 12 4 d624 (.split 12 5 l73 (.split 12 7 l261 (.split 12 8 l262 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d660 : Cert := (.split 3 0 l246 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 (.leaf [13,6,9,1,10,4] [14,0,7,8,2,3,5,12] 1 4) (.split 3 6 l20 (.split 3 7 l247 (.split 3 8 l248 (.split 3 9 l21 (.split 3 11 l282 (.split 3 12 (.leaf [13,6,9,1,10,4] [14,0,7,8,2,3,12] 1 4) (.split 3 13 (.leaf [13,6,9,1,3] [14,0,7,8,2,4,5,12] 0 4) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d673 : Cert := (.split 10 0 l254 (.split 10 1 l60 (.split 10 2 l290 (.split 10 3 l61 (.split 10 5 (.leaf [13,6,9,1,11,4] [14,0,7,8,2,3,10,5,12] 1 4) (.split 10 6 l62 (.split 10 7 l255 (.split 10 8 l256 (.split 10 9 l63 (.split 10 12 (.leaf [13,6,9,1,11,4] [14,0,7,8,2,3,10,12] 1 4) (.split 10 13 (.leaf [13,6,9,1,3,10] [14,0,7,8,2,4,5,12] 0 4) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d677 : Cert := (.split 1 0 l243 (.split 1 4 l6 (.split 1 5 l278 (.split 1 6 l7 (.split 1 7 l244 (.split 1 8 l245 (.split 1 9 l8 (.split 1 10 d660 (.split 1 11 d673 (.split 1 12 l279 (.split 1 13 (.leaf [13,6,9,1] [14,0,7,8,2,4,5,12] 0 4) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d696 : Cert := (.split 5 0 l250 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l251 (.split 5 8 l252 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d699 : Cert := (.split 11 0 l257 (.split 11 1 l65 (.split 11 2 d677 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l258 (.split 11 8 l259 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d696 (.split 11 13 (.leaf [13,6,9,1,3,10,11] [14,0,7,8,2,4,5,12] 0 4) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d722 : Cert := (.split 3 0 l246 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l247 (.split 3 8 l248 (.split 3 9 l21 (.split 3 11 l282 (.split 3 12 l302 (.split 3 13 (.leaf [13,6,9,1,3] [14,0,7,8,2,4,5,12] 0 5) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d735 : Cert := (.split 10 0 l254 (.split 10 1 l60 (.split 10 2 l290 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l255 (.split 10 8 l256 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 (.leaf [13,6,9,1,3,10] [14,0,7,8,2,4,5,12] 0 5) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d739 : Cert := (.split 1 0 l243 (.split 1 4 l6 (.split 1 5 l278 (.split 1 6 l7 (.split 1 7 l244 (.split 1 8 l245 (.split 1 9 l8 (.split 1 10 d722 (.split 1 11 d735 (.split 1 12 l279 (.split 1 13 (.leaf [13,6,9,1] [14,0,7,8,2,4,5,12] 0 5) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d758 : Cert := (.split 5 0 l250 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l251 (.split 5 8 l252 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d761 : Cert := (.split 11 0 l257 (.split 11 1 l65 (.split 11 2 d739 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l258 (.split 11 8 l259 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d758 (.split 11 13 (.leaf [13,6,9,1,3,10,11] [14,0,7,8,2,4,5,12] 0 5) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d769 : Cert := (.split 12 0 l260 (.split 12 1 l71 (.split 12 2 d699 (.split 12 3 l72 (.split 12 4 d761 (.split 12 5 l73 (.split 12 7 l261 (.split 12 8 l262 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d775 : Cert := (.split 7 0 l36 (.split 7 2 d632 (.split 7 3 l37 (.split 7 4 l100 (.split 7 5 l38 (.split 7 6 l101 (.split 7 9 d769 (.split 7 10 l39 (.split 7 11 l40 (.split 7 12 l41 (.split 7 13 l42 (.split 7 14 (.leaf [13,6,9,1,2] [14,0,7] 3 0) (.dead 7)))))))))))))
noncomputable def d780 : Cert := (.split 6 1 l112 (.split 6 2 l113 (.split 6 3 l93 (.split 6 4 l94 (.split 6 5 l95 (.split 6 7 d185 (.split 6 8 d498 (.split 6 9 d775 (.split 6 10 l96 (.split 6 11 l97 (.split 6 12 l98 (.split 6 13 l99 (.dead 6)))))))))))))
noncomputable def d829 : Cert := (.split 3 0 l119 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l126 (.split 3 8 l310 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 l302 (.split 3 13 l140 (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d842 : Cert := (.split 10 0 l121 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l131 (.split 10 8 l312 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 l141 (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d846 : Cert := (.split 1 0 l118 (.split 1 4 l6 (.split 1 5 l143 (.split 1 6 l7 (.split 1 7 l124 (.split 1 8 l309 (.split 1 9 l8 (.split 1 10 d829 (.split 1 11 d842 (.split 1 12 l144 (.split 1 13 l139 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d865 : Cert := (.split 5 0 l120 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l129 (.split 5 8 l311 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d868 : Cert := (.split 11 0 l122 (.split 11 1 l65 (.split 11 2 d846 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l133 (.split 11 8 l313 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d865 (.split 11 13 l142 (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d891 : Cert := (.split 3 0 l119 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l126 (.split 3 8 l310 (.split 3 9 l21 (.split 3 11 l147 (.split 3 12 l302 (.split 3 13 l163 (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d904 : Cert := (.split 10 0 l121 (.split 10 1 l60 (.split 10 2 l155 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l131 (.split 10 8 l312 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 l164 (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d908 : Cert := (.split 1 0 l118 (.split 1 4 l6 (.split 1 5 l143 (.split 1 6 l7 (.split 1 7 l124 (.split 1 8 l309 (.split 1 9 l8 (.split 1 10 d891 (.split 1 11 d904 (.split 1 12 l144 (.split 1 13 l162 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d927 : Cert := (.split 5 0 l120 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l129 (.split 5 8 l311 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d930 : Cert := (.split 11 0 l122 (.split 11 1 l65 (.split 11 2 d908 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l133 (.split 11 8 l313 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d927 (.split 11 13 l165 (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d938 : Cert := (.split 12 0 l123 (.split 12 1 l71 (.split 12 2 d868 (.split 12 3 l72 (.split 12 4 d930 (.split 12 5 l73 (.split 12 7 l135 (.split 12 8 (.leaf [13,0,2,4,6] [14,1,3,10,11,5,12,8] 1 0) (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d939 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l137 (.split 13 8 (.leaf [13,8,9,1,3,10,11,5,12] [14,0,2,4,6] 0 1) (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d938 (.dead 13)))))))))))))
noncomputable def d951 : Cert := (.split 0 2 d939 (.split 0 3 l0 (.split 0 4 l91 (.split 0 5 l1 (.split 0 6 l92 (.split 0 8 l115 (.split 0 9 l116 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 l117 (.dead 0)))))))))))))
noncomputable def d987 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l321 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l302 (.split 3 13 (.leaf [13,6,8,9,1,3] [14,0,2,4,5,12] 0 2) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d1000 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l324 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 (.leaf [13,6,8,9,1,3,10] [14,0,2,4,5,12] 0 2) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d1004 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l332 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l320 (.split 1 9 l8 (.split 1 10 d987 (.split 1 11 d1000 (.split 1 12 l333 (.split 1 13 (.leaf [13,6,8,9,1] [14,0,2,4,5,12] 0 2) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1023 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l180 (.split 5 8 l323 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d1026 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d1004 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l325 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d1023 (.split 11 13 (.leaf [13,6,8,9,1,3,10,11] [14,0,2,4,5,12] 0 2) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d1049 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l321 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l302 (.split 3 13 (.leaf [13,6,8,9,1,3] [14,0,2,4,5,12] 0 3) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d1062 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l324 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 (.leaf [13,6,8,9,1,3,10] [14,0,2,4,5,12] 0 3) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d1066 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l332 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l320 (.split 1 9 l8 (.split 1 10 d1049 (.split 1 11 d1062 (.split 1 12 l333 (.split 1 13 (.leaf [13,6,8,9,1] [14,0,2,4,5,12] 0 3) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1085 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l180 (.split 5 8 l323 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d1088 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d1066 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l325 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d1085 (.split 11 13 (.leaf [13,6,8,9,1,3,10,11] [14,0,2,4,5,12] 0 3) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d1096 : Cert := (.split 12 0 l187 (.split 12 1 l71 (.split 12 2 d1026 (.split 12 3 l72 (.split 12 4 d1088 (.split 12 5 l73 (.split 12 7 l188 (.split 12 8 l326 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d1097 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l137 (.split 13 8 l327 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d1096 (.dead 13)))))))))))))
noncomputable def d1136 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l321 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l302 (.split 3 13 (.leaf [13,6,8,9,1,3] [14,0,7,2,4,5,12] 0 3) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d1149 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l324 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 (.leaf [13,6,8,9,1,3,10] [14,0,7,2,4,5,12] 0 3) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d1153 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l342 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l320 (.split 1 9 l8 (.split 1 10 d1136 (.split 1 11 d1149 (.split 1 12 l343 (.split 1 13 (.leaf [13,6,8,9,1] [14,0,7,2,4,5,12] 0 3) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1172 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l180 (.split 5 8 l323 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d1175 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d1153 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l325 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d1172 (.split 11 13 (.leaf [13,6,8,9,1,3,10,11] [14,0,7,2,4,5,12] 0 3) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d1198 : Cert := (.split 3 0 l177 (.split 3 1 l19 (.split 3 2 l280 (.split 3 5 l301 (.split 3 6 l20 (.split 3 7 l178 (.split 3 8 l321 (.split 3 9 l21 (.split 3 11 l216 (.split 3 12 l302 (.split 3 13 (.leaf [13,6,8,9,1,3] [14,0,7,2,4,5,12] 0 4) (.split 3 14 l22 (.dead 3)))))))))))))
noncomputable def d1211 : Cert := (.split 10 0 l183 (.split 10 1 l60 (.split 10 2 l224 (.split 10 3 l61 (.split 10 5 l305 (.split 10 6 l62 (.split 10 7 l184 (.split 10 8 l324 (.split 10 9 l63 (.split 10 12 l306 (.split 10 13 (.leaf [13,6,8,9,1,3,10] [14,0,7,2,4,5,12] 0 4) (.split 10 14 l64 (.dead 10)))))))))))))
noncomputable def d1215 : Cert := (.split 1 0 l175 (.split 1 4 l6 (.split 1 5 l342 (.split 1 6 l7 (.split 1 7 l176 (.split 1 8 l320 (.split 1 9 l8 (.split 1 10 d1198 (.split 1 11 d1211 (.split 1 12 l343 (.split 1 13 (.leaf [13,6,8,9,1] [14,0,7,2,4,5,12] 0 4) (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1234 : Cert := (.split 5 0 l179 (.split 5 1 l30 (.split 5 2 l294 (.split 5 3 l31 (.split 5 4 l295 (.split 5 7 l180 (.split 5 8 l323 (.split 5 9 l32 (.split 5 10 l33 (.split 5 11 l34 (.split 5 13 l296 (.split 5 14 l35 (.dead 5)))))))))))))
noncomputable def d1237 : Cert := (.split 11 0 l185 (.split 11 1 l65 (.split 11 2 d1215 (.split 11 3 l66 (.split 11 6 l67 (.split 11 7 l186 (.split 11 8 l325 (.split 11 9 l68 (.split 11 10 l69 (.split 11 12 d1234 (.split 11 13 (.leaf [13,6,8,9,1,3,10,11] [14,0,7,2,4,5,12] 0 4) (.split 11 14 l70 (.dead 11)))))))))))))
noncomputable def d1245 : Cert := (.split 12 0 l187 (.split 12 1 l71 (.split 12 2 d1175 (.split 12 3 l72 (.split 12 4 d1237 (.split 12 5 l73 (.split 12 7 l188 (.split 12 8 l326 (.split 12 9 l74 (.split 12 10 l75 (.split 12 11 l76 (.split 12 14 l77 (.dead 12)))))))))))))
noncomputable def d1246 : Cert := (.split 13 1 l78 (.split 13 2 l114 (.split 13 3 l79 (.split 13 4 l106 (.split 13 5 l80 (.split 13 7 l207 (.split 13 8 l327 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l84 (.split 13 14 d1245 (.dead 13)))))))))))))
noncomputable def d1253 : Cert := (.split 0 2 d1097 (.split 0 3 l0 (.split 0 4 l91 (.split 0 5 l1 (.split 0 6 l92 (.split 0 8 d1246 (.split 0 9 (.leaf [13,6,8,2,1] [14,0,9] 3 0) (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 (.leaf [13,6,8,2,1] [14,0] 3 0) (.dead 0)))))))))))))
noncomputable def d1264 : Cert := (.split 7 0 l36 (.split 7 2 d1253 (.split 7 3 l37 (.split 7 4 l100 (.split 7 5 l38 (.split 7 6 l101 (.split 7 9 (.leaf [13,6,8,2,1] [14,0,7,9] 3 0) (.split 7 10 l39 (.split 7 11 l40 (.split 7 12 l41 (.split 7 13 l42 (.split 7 14 (.leaf [13,6,8,2,1] [14,0,7] 3 0) (.dead 7)))))))))))))
noncomputable def d1270 : Cert := (.split 6 1 l112 (.split 6 2 l113 (.split 6 3 l93 (.split 6 4 l94 (.split 6 5 l95 (.split 6 7 d951 (.split 6 8 d1264 (.split 6 9 (.leaf [13,6,9,1,2] [14,0,7,8] 3 0) (.split 6 10 l96 (.split 6 11 l97 (.split 6 12 l98 (.split 6 13 l99 (.dead 6)))))))))))))
noncomputable def d1271 : Cert := (.split 8 0 (.leaf [13,0,7,8] [14,1,2,4,6] 1 0) (.split 8 1 d780 (.split 8 3 (.leaf [13,0,7,8,3,10,11,5,12] [14,1,2,4,6] 0 0) (.split 8 4 (.leaf [13,0,7,8,4,6] [14,1,2] 1 1) (.split 8 5 (.leaf [13,0,7,8,5,12] [14,1,2,4,6] 0 0) (.split 8 6 (.leaf [13,0,7,8,6] [14,1,2] 1 1) (.split 8 7 (.leaf [13,0,7,8] [14,1,2,4,6] 2 0) (.split 8 10 (.leaf [13,0,7,8,10,11,5,12] [14,1,2,4,6] 0 0) (.split 8 11 (.leaf [13,0,7,8,11,5,12] [14,1,2,4,6] 0 0) (.split 8 12 (.leaf [13,0,7,8,12] [14,1,2,4,6] 0 0) (.split 8 13 (.leaf [13,0,7,8] [14,1,2,4,6] 0 0) (.split 8 14 d1270 (.dead 8)))))))))))))
noncomputable def d1272 : Cert := (.split 14 2 (.leaf [13,0,1,3,10,11,5,12] [14,2,4,6] 0 0) (.split 14 3 (.leaf [13,0,1,2] [14,3,4,6] 2 0) (.split 14 4 (.leaf [13,0,1,3,10,11,5,12] [14,4,6] 0 0) (.split 14 5 (.leaf [13,0,1,2] [14,5,6] 2 0) (.split 14 6 (.leaf [13,0,1,2,4,5,12] [14,6] 0 0) (.split 14 7 (.leaf [13,0,1,3,10,11,5,12] [14,7,8,2,4,6] 0 0) (.split 14 8 (.leaf [13,0,1,3,10,11,5,12] [14,8,2,4,6] 0 0) (.split 14 9 (.leaf [13,0,1,3,10,11,5,12] [14,9,2,4,6] 0 0) (.split 14 10 (.leaf [13,0,1,2] [14,10,4,6] 2 0) (.split 14 11 (.leaf [13,0,1,2] [14,11,4,6] 2 0) (.split 14 12 (.leaf [13,0,1,2] [14,12,6] 2 0) (.split 14 13 d1271 (.dead 14)))))))))))))
noncomputable def d1273 : Cert := (.split 9 0 l51 (.split 9 3 l52 (.split 9 4 (.leaf [13,0,7,8,9,4,6] [14,1,2] 1 1) (.split 9 5 l53 (.split 9 6 (.leaf [13,0,7,8,9,6] [14,1,2] 1 1) (.split 9 7 l54 (.split 9 8 l55 (.split 9 10 l56 (.split 9 11 l57 (.split 9 12 l58 (.split 9 13 l59 (.split 9 14 d1272 (.dead 9)))))))))))))
noncomputable def d1287 : Cert := (.split 4 0 (.leaf [13,0,7,8,2,4] [14,1,3,10,11,5,6] 1 0) (.split 4 1 (.leaf [13,0,7,8,2,6] [14,1,3,4] 1 1) (.split 4 2 (.leaf [13,0,7,8,2,4] [14,1,3,10,11,5,6] 4 0) (.split 4 3 (.leaf [13,0,7,8,2,6] [14,1,3,4] 1 2) (.split 4 7 (.leaf [13,0,7,8,2,4] [14,1,3,10,11,5,6] 2 0) (.split 4 8 (.leaf [13,0,7,8,2,4] [14,1,3,10,11,5,6] 3 0) (.split 4 9 (.leaf [13,0,7,8,2,4,9] [14,1,3,10,11,5,6] 4 0) (.split 4 10 (.leaf [13,0,7,8,2,6] [14,1,3,4,10] 1 3) (.split 4 11 (.leaf [13,0,7,8,2,6] [14,1,3,4,11] 1 3) (.split 4 12 (.leaf [13,0,7,8,2,4,12] [14,1,3,10,11,5,6] 0 0) (.split 4 13 (.leaf [13,0,7,8,2,4] [14,1,3,10,11,5,6] 0 0) (.split 4 14 (.leaf [13,0,7,8,2,6] [14,1,3,4] 1 0) (.dead 4)))))))))))))
noncomputable def d1323 : Cert := (.split 0 2 (.leaf [13,6,7,1,3,4] [14,0,2] 1 0) (.split 0 3 l0 (.split 0 4 (.leaf [13,0,4,6] [14,1,2] 1 0) (.split 0 5 l1 (.split 0 6 (.leaf [13,0,6] [14,1,2] 1 0) (.split 0 8 (.leaf [13,6,7,1,2,4] [14,0,8,9] 1 0) (.split 0 9 (.leaf [13,6,7,1,2,4] [14,0,9] 1 0) (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 (.leaf [13,6,7,1,2,4] [14,0] 1 0) (.dead 0)))))))))))))
noncomputable def d1336 : Cert := (.split 7 0 l36 (.split 7 2 (.leaf [13,6,8,9,1,3,4] [14,0,7,2] 1 0) (.split 7 3 l37 (.split 7 4 (.leaf [13,0,7,4,6] [14,1,2] 1 0) (.split 7 5 l38 (.split 7 6 (.leaf [13,0,7,6] [14,1,2] 1 0) (.split 7 9 (.leaf [13,6,8,2,4] [14,0,7,9] 1 0) (.split 7 10 l39 (.split 7 11 l40 (.split 7 12 l41 (.split 7 13 l42 (.split 7 14 (.leaf [13,6,8,2,4] [14,0,7] 1 0) (.dead 7)))))))))))))
noncomputable def d1342 : Cert := (.split 6 1 (.leaf [13,6,1,3,4] [14,0,7,8,2] 1 0) (.split 6 2 (.leaf [13,6,2,4] [14,0,7,8,9] 1 0) (.split 6 3 (.leaf [13,6,3,4] [14,1,2] 1 0) (.split 6 4 (.leaf [13,6,4] [14,1,2] 1 0) (.split 6 5 (.leaf [13,6,5] [14,1,2] 1 0) (.split 6 7 d1323 (.split 6 8 d1336 (.split 6 9 (.leaf [13,6,9,1,3,4] [14,0,7,8,2] 1 0) (.split 6 10 (.leaf [13,6,10,4] [14,1,2] 1 0) (.split 6 11 (.leaf [13,6,11,4] [14,1,2] 1 0) (.split 6 12 (.leaf [13,6,12] [14,1,2] 1 0) (.split 6 13 (.leaf [13,6] [14,1,2] 0 0) (.dead 6)))))))))))))
noncomputable def d1343 : Cert := (.split 9 0 l51 (.split 9 3 l52 (.split 9 4 (.leaf [13,0,7,8,9,4,6] [14,1,2] 1 0) (.split 9 5 l53 (.split 9 6 (.leaf [13,0,7,8,9,6] [14,1,2] 1 0) (.split 9 7 l54 (.split 9 8 l55 (.split 9 10 l56 (.split 9 11 l57 (.split 9 12 l58 (.split 9 13 l59 (.split 9 14 d1342 (.dead 9)))))))))))))
noncomputable def d1344 : Cert := (.split 2 0 (.leaf [13,0,7,8,2] [14,1,3,4,6] 1 0) (.split 2 1 d1273 (.split 2 5 (.leaf [13,0,7,8,2,5,12] [14,1,3,4,6] 0 0) (.split 2 6 d1287 (.split 2 7 (.leaf [13,0,7,8,2] [14,1,3,4,6] 2 0) (.split 2 8 (.leaf [13,0,7,8,2] [14,1,3,4,6] 3 0) (.split 2 9 (.leaf [13,0,7,8,2,9] [14,1,3,4,6] 4 0) (.split 2 10 (.leaf [13,0,7,8,2,10,11,5,12] [14,1,3,4,6] 0 0) (.split 2 11 (.leaf [13,0,7,8,2,11,5,12] [14,1,3,4,6] 0 0) (.split 2 12 (.leaf [13,0,7,8,2,12] [14,1,3,4,6] 0 0) (.split 2 13 (.leaf [13,0,7,8,2] [14,1,3,4,6] 0 0) (.split 2 14 d1343 (.dead 2)))))))))))))
noncomputable def cert : Cert := d1344

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 13 14 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29761_aux

theorem PEqualNP.Outside.L_lib_29761 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29761_aux.sound 15 PEqualNP.Outside.L_lib_29761_aux.NN 13 14 PEqualNP.Outside.L_lib_29761_aux.arcs PEqualNP.Outside.L_lib_29761_aux.cert (by decide) PEqualNP.Outside.L_lib_29761_aux.ok
