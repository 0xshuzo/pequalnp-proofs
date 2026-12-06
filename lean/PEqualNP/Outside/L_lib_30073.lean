import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30073_aux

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

def NN : List (List ℕ) := [[1, 2], [2, 8], [11, 13], [4, 10], [0, 10], [0, 6], [1, 7], [0, 1], [2, 9], [2, 13], [0, 5], [3, 13], [3, 14], [3, 12], [3, 4]]

def arcs : List ℕ := [1,2,34,40,75,77,100,106,128,138,160,166,193,199,224,225,258,265,290,301,320,325,355,365,387,398,419,428,451,452]

noncomputable def l0 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0] 0 3)
noncomputable def l1 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0,7] 0 4)
noncomputable def l2 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0,8,9] 0 0)
noncomputable def l3 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0,9] 0 0)
noncomputable def l4 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0] 0 1)
noncomputable def l5 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0] 0 0)
noncomputable def l6 : Cert := (.leaf [10,5,6,1,2,11,3] [13,12,14,4,0] 0 2)
noncomputable def l44 : Cert := (.leaf [10,5,6,1,8,9] [13,3,4,0,2] 3 0)
noncomputable def l45 : Cert := (.leaf [10,5,6,1,8,9,3] [13,12,14,4,0,2] 0 0)
noncomputable def l46 : Cert := (.leaf [10,5,6,1,8,9] [13,3,4,0,2] 1 0)
noncomputable def l47 : Cert := (.leaf [10,5,6,1,8,9] [13,3,4,0,2] 2 0)
noncomputable def l48 : Cert := (.leaf [10,5,6,1,8,9,7] [13,3,4,0,2] 3 0)
noncomputable def l49 : Cert := (.leaf [10,5,6,1,8,9] [13,3,4,0,2] 4 0)
noncomputable def l50 : Cert := (.leaf [10,5,6,1,8,9] [13,3,4,0,2] 0 0)
noncomputable def l51 : Cert := (.leaf [10,5,6,1,8,9,11,3] [13,12,14,4,0,2] 0 0)
noncomputable def l55 : Cert := (.leaf [10,0,2,11,3] [13,12,1,8,9] 0 0)
noncomputable def l56 : Cert := (.leaf [10,0,2,11,3] [13,12,5,6,1,8,9] 0 0)
noncomputable def l57 : Cert := (.leaf [10,0,2,11,3] [13,12,6,1,8,9] 0 0)
noncomputable def l58 : Cert := (.leaf [10,0,2,11,3] [13,12,7,1,8,9] 0 0)
noncomputable def l59 : Cert := (.leaf [10,0,2,11,3] [13,12,8,9] 0 0)
noncomputable def l60 : Cert := (.leaf [10,0,2,11,3] [13,12,9] 0 0)
noncomputable def l61 : Cert := (.leaf [10,0,2,11,3] [13,12] 0 0)
noncomputable def l62 : Cert := (.leaf [10,0,2,11,3] [13,1,8,9] 0 0)
noncomputable def l63 : Cert := (.leaf [10,0,2,11,3] [13,5,6,1,8,9] 0 0)
noncomputable def l64 : Cert := (.leaf [10,0,2,11,3] [13,6,1,8,9] 0 0)
noncomputable def l65 : Cert := (.leaf [10,0,2,11,3] [13,7,1,8,9] 0 0)
noncomputable def l66 : Cert := (.leaf [10,0,2,11,3] [13,8,9] 0 0)
noncomputable def l67 : Cert := (.leaf [10,0,2,11,3] [13,9] 0 0)
noncomputable def l68 : Cert := (.leaf [10,0,2,11,3] [13,12,14,1,8,9] 0 0)
noncomputable def l69 : Cert := (.leaf [10,0,2,11,3] [13,12,14,5,6,1,8,9] 0 0)
noncomputable def l70 : Cert := (.leaf [10,0,2,11,3] [13,12,14,6,1,8,9] 0 0)
noncomputable def l71 : Cert := (.leaf [10,0,2,11,3] [13,12,14,7,1,8,9] 0 0)
noncomputable def l72 : Cert := (.leaf [10,0,2,11,3] [13,12,14,8,9] 0 0)
noncomputable def l73 : Cert := (.leaf [10,0,2,11,3] [13,12,14,9] 0 0)
noncomputable def l74 : Cert := (.leaf [10,0,2,11,3] [13,12,14] 0 1)
noncomputable def l75 : Cert := (.leaf [10,0,2,11,3] [13,12,14] 0 0)
noncomputable def l97 : Cert := (.leaf [10,0,1,8,9] [13,3,4] 1 1)
noncomputable def l98 : Cert := (.leaf [10,0,2,11] [13,3,4] 1 1)
noncomputable def l99 : Cert := (.leaf [10,0,1,2,11] [13,3,4] 2 1)
noncomputable def l100 : Cert := (.leaf [10,0,2,11] [13,3,4] 2 1)
noncomputable def l101 : Cert := (.leaf [10,0,2,11,5] [13,3,4] 1 1)
noncomputable def l102 : Cert := (.leaf [10,0,1,2,11,6] [13,3,4] 2 1)
noncomputable def l103 : Cert := (.leaf [10,0,2,11,7] [13,3,4] 1 1)
noncomputable def l104 : Cert := (.leaf [10,0,2,11,8] [13,3,4] 2 1)
noncomputable def l105 : Cert := (.leaf [10,0,2,11,9] [13,3,4] 2 1)
noncomputable def l106 : Cert := (.leaf [10,0,2,11] [13,3,4] 0 1)
noncomputable def l149 : Cert := (.leaf [10,0,1,8,9,4] [13,3,2] 1 0)
noncomputable def l163 : Cert := (.leaf [10,0,11,3] [13,12,2] 0 0)
noncomputable def l164 : Cert := (.leaf [10,0,11,3] [13,2] 0 0)
noncomputable def l165 : Cert := (.leaf [10,0,11,3] [13,12,14,2] 0 0)
noncomputable def l166 : Cert := (.leaf [10,5,6,1,2,4] [13,3,0,11] 0 1)
noncomputable def l167 : Cert := (.leaf [10,0,2,4] [13,3,1,8,9] 1 0)
noncomputable def l168 : Cert := (.leaf [10,0,2,4] [13,3,5,6,1,8,9] 1 0)
noncomputable def l169 : Cert := (.leaf [10,0,2,4] [13,3,6,1,8,9] 1 0)
noncomputable def l170 : Cert := (.leaf [10,0,2,4] [13,3,7,1,8,9] 1 0)
noncomputable def l171 : Cert := (.leaf [10,0,2,4] [13,3,8,9] 1 0)
noncomputable def l172 : Cert := (.leaf [10,0,2,4] [13,3,9] 1 0)
noncomputable def l173 : Cert := (.leaf [10,0,2,4] [13,3,11] 1 1)
noncomputable def l174 : Cert := (.leaf [10,0,2,4] [13,3,12] 1 1)
noncomputable def l175 : Cert := (.leaf [10,0,2,4] [13,3] 1 0)
noncomputable def l176 : Cert := (.leaf [10,0,2,4] [13,3,14] 1 1)
noncomputable def l198 : Cert := (.leaf [10,0,1,8,9,12,14,4] [13,3,2] 1 0)
noncomputable def l199 : Cert := (.leaf [10,0,1,8,9,14,4] [13,3,2] 1 0)
noncomputable def l206 : Cert := (.leaf [10,5,6,1,2,12,14,4] [13,3,0,11] 0 1)
noncomputable def l207 : Cert := (.leaf [10,0,2,12,14,4] [13,3,1,8,9] 1 0)
noncomputable def l208 : Cert := (.leaf [10,0,2,12,14,4] [13,3,5,6,1,8,9] 1 0)
noncomputable def l209 : Cert := (.leaf [10,0,2,12,14,4] [13,3,6,1,8,9] 1 0)
noncomputable def l210 : Cert := (.leaf [10,0,2,12,14,4] [13,3,7,1,8,9] 1 0)
noncomputable def l211 : Cert := (.leaf [10,0,2,12,14,4] [13,3,8,9] 1 0)
noncomputable def l212 : Cert := (.leaf [10,0,2,12,14,4] [13,3,9] 1 0)
noncomputable def l213 : Cert := (.leaf [10,0,2,12,14,4] [13,3,11] 1 1)
noncomputable def l214 : Cert := (.leaf [10,0,2,12,14,4] [13,3] 1 0)
noncomputable def l217 : Cert := (.leaf [10,5,6,1,2,12,3] [13,0,11] 0 0)
noncomputable def l218 : Cert := (.leaf [10,5,6,1,2,12,3] [13,4,0,11] 0 0)
noncomputable def l219 : Cert := (.leaf [10,0,2,12,3] [13,11] 0 0)
noncomputable def l220 : Cert := (.leaf [10,5,6,1,2,12,3] [13,14,4,0,11] 0 0)
noncomputable def l226 : Cert := (.leaf [10,0,1,8,9,4] [13,12,14,11] 1 0)
noncomputable def l229 : Cert := (.leaf [10,0,11,14] [13,3,4] 2 1)
noncomputable def l230 : Cert := (.leaf [10,0,11,4] [13,3,12] 1 1)
noncomputable def l231 : Cert := (.leaf [10,0,11,4] [13,3,14] 1 1)
noncomputable def l232 : Cert := (.leaf [10,5,6,1,2,14,4] [13,3,0,11] 0 1)
noncomputable def l233 : Cert := (.leaf [10,0,2,14,4] [13,3,1,8,9] 1 0)
noncomputable def l234 : Cert := (.leaf [10,0,2,14,4] [13,3,5,6,1,8,9] 1 0)
noncomputable def l235 : Cert := (.leaf [10,0,2,14,4] [13,3,6,1,8,9] 1 0)
noncomputable def l236 : Cert := (.leaf [10,0,2,14,4] [13,3,7,1,8,9] 1 0)
noncomputable def l237 : Cert := (.leaf [10,0,2,14,4] [13,3,8,9] 1 0)
noncomputable def l238 : Cert := (.leaf [10,0,2,14,4] [13,3,9] 1 0)
noncomputable def l239 : Cert := (.leaf [10,0,2,14,4] [13,3,11] 1 1)
noncomputable def l241 : Cert := (.leaf [10,0,2,14,4] [13,3] 1 0)
noncomputable def l242 : Cert := (.leaf [10,5,6,1,2,14,3] [13,12,0,11] 0 0)
noncomputable def l243 : Cert := (.leaf [10,5,6,1,2,14,3] [13,12,4,0,11] 0 0)
noncomputable def l244 : Cert := (.leaf [10,0,2,14,3] [13,12,11] 0 0)
noncomputable def l271 : Cert := (.leaf [10,0,1,8,9] [13,3,4,11] 1 1)
noncomputable def l281 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 3 0)
noncomputable def l282 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 1 0)
noncomputable def l283 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 2 0)
noncomputable def l284 : Cert := (.leaf [10,5,6,1,8,9,12,14,11,7] [13,3,4,0,2] 3 0)
noncomputable def l285 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 4 0)
noncomputable def l286 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 5 0)
noncomputable def l287 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 0 0)
noncomputable def l288 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 6 0)
noncomputable def l289 : Cert := (.leaf [10,5,6,1,8,9,12,14,11] [13,3,4,0,2] 7 0)
noncomputable def l298 : Cert := (.leaf [10,0,11] [13,3,14] 1 1)
noncomputable def l299 : Cert := (.leaf [10,0,2,11] [13,3,14] 2 1)
noncomputable def d13 : Cert := (.split 0 3 (.leaf [10,0,3] [13,12,14,4,2] 0 0) (.split 0 4 l0 (.split 0 5 (.leaf [10,0,5] [13,3,4,2] 1 0) (.split 0 6 (.leaf [10,0,6,7] [13,3,4,2] 1 0) (.split 0 7 l1 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 (.leaf [10,0] [13,3,4,2] 0 0) (.split 0 11 (.leaf [10,0,11,3] [13,12,14,4,2] 0 0) (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 l6 (.dead 0)))))))))))))
noncomputable def d26 : Cert := (.split 9 0 l97 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 (.leaf [10,5,6,1,8,9,4] [13,12,14,0,2] 0 0) (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 (.leaf [10,0,1,8,9,12,14] [13,3,4] 1 1) (.split 9 14 (.leaf [10,0,1,8,9,14] [13,3,4] 1 1) (.dead 9)))))))))))))
noncomputable def d52 : Cert := (.split 3 0 (.leaf [10,5,6,1,8,9,4] [13,3,0] 0 1) (.split 3 1 (.leaf [10,0,2,11,4] [13,3,1,8,9] 1 0) (.split 3 2 l149 (.split 3 5 (.leaf [10,0,2,11,4] [13,3,5,6,1,8,9] 1 0) (.split 3 6 (.leaf [10,0,2,11,4] [13,3,6,1,8,9] 1 0) (.split 3 7 (.leaf [10,5,6,1,8,9,4] [13,3,7,0] 0 1) (.split 3 8 (.leaf [10,0,2,11,4] [13,3,8,9] 1 0) (.split 3 9 (.leaf [10,0,2,11,4] [13,3,9] 1 0) (.split 3 11 (.leaf [10,0,1,8,9,4] [13,3,11] 1 1) (.split 3 12 (.leaf [10,0,1,8,9,4] [13,3,12] 1 1) (.split 3 13 (.leaf [10,0,1,8,9,4] [13,3] 1 0) (.split 3 14 (.leaf [10,0,1,8,9,4] [13,3,14] 1 1) (.dead 3)))))))))))))
noncomputable def d61 : Cert := (.split 11 0 l98 (.split 11 1 l99 (.split 11 2 l100 (.split 11 4 d52 (.split 11 5 l101 (.split 11 6 l102 (.split 11 7 l103 (.split 11 8 l104 (.split 11 9 l105 (.split 11 10 l106 (.split 11 12 (.leaf [10,0,2,11,12,14] [13,3,4] 0 1) (.split 11 14 (.leaf [10,0,2,11,14] [13,3,4] 0 1) (.dead 11)))))))))))))
noncomputable def d70 : Cert := (.split 9 0 l97 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 d61 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 (.leaf [10,0,1,8,9,12,14] [13,3,4] 0 1) (.split 9 14 (.leaf [10,0,1,8,9,14] [13,3,4] 0 1) (.dead 9)))))))))))))
noncomputable def d74 : Cert := (.split 14 0 d26 (.split 14 1 l68 (.split 14 2 (.leaf [10,0,3] [13,12,14,2] 0 0) (.split 14 5 l69 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 d70 (.split 14 11 (.leaf [10,0,3] [13,12,14,11] 0 0) (.split 14 12 l74 (.split 14 13 l75 (.dead 14)))))))))))))
noncomputable def d99 : Cert := (.split 9 0 l97 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 l149 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 l198 (.split 9 14 l199 (.dead 9)))))))))))))
noncomputable def d109 : Cert := (.split 3 0 l166 (.split 3 1 l167 (.split 3 2 d99 (.split 3 5 l168 (.split 3 6 l169 (.split 3 7 l170 (.split 3 8 l171 (.split 3 9 l172 (.split 3 11 l173 (.split 3 12 l174 (.split 3 13 l175 (.split 3 14 l176 (.dead 3)))))))))))))
noncomputable def d149 : Cert := (.split 3 0 l206 (.split 3 1 l207 (.split 3 2 (.leaf [10,0,11,4] [13,3,2] 1 0) (.split 3 5 l208 (.split 3 6 l209 (.split 3 7 l210 (.split 3 8 l211 (.split 3 9 l212 (.split 3 11 l213 (.split 3 12 l230 (.split 3 13 l214 (.split 3 14 l231 (.dead 3)))))))))))))
noncomputable def d158 : Cert := (.split 11 0 l98 (.split 11 1 l99 (.split 11 2 l100 (.split 11 4 d149 (.split 11 5 l101 (.split 11 6 l102 (.split 11 7 l103 (.split 11 8 l104 (.split 11 9 l105 (.split 11 10 l106 (.split 11 12 (.leaf [10,0,11,12,14] [13,3,4] 2 1) (.split 11 14 l229 (.dead 11)))))))))))))
noncomputable def d161 : Cert := (.split 14 0 (.leaf [10,0,2,12,14] [13,3,4] 1 1) (.split 14 1 l68 (.split 14 2 l165 (.split 14 5 l69 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [10,0,2,12,14] [13,3,4] 0 1) (.split 14 11 d158 (.split 14 12 l74 (.split 14 13 l75 (.dead 14)))))))))))))
noncomputable def d164 : Cert := (.split 13 0 l217 (.split 13 1 l62 (.split 13 2 l164 (.split 13 4 l218 (.split 13 5 l63 (.split 13 6 l64 (.split 13 7 l65 (.split 13 8 l66 (.split 13 9 l67 (.split 13 10 d161 (.split 13 11 l219 (.split 13 14 l220 (.dead 13)))))))))))))
noncomputable def d217 : Cert := (.split 11 0 l98 (.split 11 1 l99 (.split 11 2 l100 (.split 11 4 l231 (.split 11 5 l101 (.split 11 6 l102 (.split 11 7 l103 (.split 11 8 l104 (.split 11 9 l105 (.split 11 10 l106 (.split 11 12 (.leaf [10,0,11,12] [13,3,4] 0 1) (.split 11 14 l229 (.dead 11)))))))))))))
noncomputable def d218 : Cert := (.split 3 0 l232 (.split 3 1 l233 (.split 3 2 l199 (.split 3 5 l234 (.split 3 6 l235 (.split 3 7 l236 (.split 3 8 l237 (.split 3 9 l238 (.split 3 11 l239 (.split 3 12 (.leaf [10,0,2,14,4] [13,3,12] 1 1) (.split 3 13 l241 (.split 3 14 d217 (.dead 3)))))))))))))
noncomputable def d219 : Cert := (.split 9 0 l97 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 l226 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 (.leaf [10,0,1,8,9,12] [13,3,4] 0 1) (.split 9 14 d218 (.dead 9)))))))))))))
noncomputable def d222 : Cert := (.split 14 0 (.leaf [10,0,2,14] [13,3,4] 1 1) (.split 14 1 l68 (.split 14 2 l165 (.split 14 5 l69 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [10,0,2,14] [13,3,4] 0 1) (.split 14 11 d219 (.split 14 12 l74 (.split 14 13 l75 (.dead 14)))))))))))))
noncomputable def d225 : Cert := (.split 12 0 l242 (.split 12 1 l55 (.split 12 2 l163 (.split 12 4 l243 (.split 12 5 l56 (.split 12 6 l57 (.split 12 7 l58 (.split 12 8 l59 (.split 12 9 l60 (.split 12 10 d222 (.split 12 11 l244 (.split 12 13 l61 (.dead 12)))))))))))))
noncomputable def d226 : Cert := (.split 2 0 (.leaf [10,0,2] [13,3,4] 1 1) (.split 2 1 (.leaf [10,0,1,2] [13,3,4] 2 1) (.split 2 3 (.leaf [10,5,6,1,2,3] [13,12,14,4,0,11] 0 0) (.split 2 4 d109 (.split 2 5 (.leaf [10,0,2,5] [13,3,4] 1 1) (.split 2 6 (.leaf [10,0,1,2,6] [13,3,4] 2 1) (.split 2 7 (.leaf [10,0,2,7] [13,3,4] 1 1) (.split 2 8 (.leaf [10,0,2,8] [13,3,4] 2 1) (.split 2 9 (.leaf [10,0,2,9] [13,3,4] 2 1) (.split 2 10 (.leaf [10,0,2] [13,3,4] 0 1) (.split 2 12 d164 (.split 2 14 d225 (.dead 2)))))))))))))
noncomputable def d230 : Cert := (.split 0 3 d74 (.split 0 4 l0 (.split 0 5 (.leaf [10,0,5] [13,3,4] 1 1) (.split 0 6 (.leaf [10,0,6,7] [13,3,4] 1 1) (.split 0 7 l1 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 (.leaf [10,0] [13,3,4] 0 1) (.split 0 11 d226 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 l6 (.dead 0)))))))))))))
noncomputable def d261 : Cert := (.split 9 0 l271 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 l149 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 l198 (.split 9 14 l199 (.dead 9)))))))))))))
noncomputable def d271 : Cert := (.split 3 0 l166 (.split 3 1 l167 (.split 3 2 d261 (.split 3 5 l168 (.split 3 6 l169 (.split 3 7 l170 (.split 3 8 l171 (.split 3 9 l172 (.split 3 11 l173 (.split 3 12 l174 (.split 3 13 l175 (.split 3 14 l176 (.dead 3)))))))))))))
noncomputable def d327 : Cert := (.split 11 0 (.leaf [10,0,11] [13,3,12] 1 1) (.split 11 1 l281 (.split 11 2 (.leaf [10,0,2,11] [13,3,12] 2 1) (.split 11 4 l230 (.split 11 5 l282 (.split 11 6 l283 (.split 11 7 l284 (.split 11 8 l285 (.split 11 9 l286 (.split 11 10 l287 (.split 11 12 l288 (.split 11 14 l289 (.dead 11)))))))))))))
noncomputable def d341 : Cert := (.split 11 0 l298 (.split 11 1 l281 (.split 11 2 l299 (.split 11 4 l231 (.split 11 5 l282 (.split 11 6 l283 (.split 11 7 l284 (.split 11 8 l285 (.split 11 9 l286 (.split 11 10 l287 (.split 11 12 l288 (.split 11 14 l289 (.dead 11)))))))))))))
noncomputable def d342 : Cert := (.split 3 0 l206 (.split 3 1 l207 (.split 3 2 l198 (.split 3 5 l208 (.split 3 6 l209 (.split 3 7 l210 (.split 3 8 l211 (.split 3 9 l212 (.split 3 11 l213 (.split 3 12 d327 (.split 3 13 l214 (.split 3 14 d341 (.dead 3)))))))))))))
noncomputable def d355 : Cert := (.split 12 0 (.leaf [10,0,2,12] [13,3,4,11] 1 1) (.split 12 1 l55 (.split 12 2 l163 (.split 12 4 (.leaf [10,0,1,8,9,14,3] [13,12,4,11] 0 0) (.split 12 5 l56 (.split 12 6 l57 (.split 12 7 l58 (.split 12 8 l59 (.split 12 9 l60 (.split 12 10 (.leaf [10,0,2,12] [13,3,4,11] 0 1) (.split 12 11 (.leaf [10,0,1,8,9,14,3] [13,12,11] 0 0) (.split 12 13 l61 (.dead 12)))))))))))))
noncomputable def d356 : Cert := (.split 9 0 l271 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 l226 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 d342 (.split 9 14 d355 (.dead 9)))))))))))))
noncomputable def d359 : Cert := (.split 14 0 (.leaf [10,0,2,12,14] [13,3,4,11] 1 1) (.split 14 1 l68 (.split 14 2 l165 (.split 14 5 l69 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [10,0,2,12,14] [13,3,4,11] 0 1) (.split 14 11 d356 (.split 14 12 l74 (.split 14 13 l75 (.dead 14)))))))))))))
noncomputable def d362 : Cert := (.split 13 0 l217 (.split 13 1 l62 (.split 13 2 l164 (.split 13 4 l218 (.split 13 5 l63 (.split 13 6 l64 (.split 13 7 l65 (.split 13 8 l66 (.split 13 9 l67 (.split 13 10 d359 (.split 13 11 l219 (.split 13 14 l220 (.dead 13)))))))))))))
noncomputable def d415 : Cert := (.split 11 0 l298 (.split 11 1 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 3 0) (.split 11 2 l299 (.split 11 4 l231 (.split 11 5 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 1 0) (.split 11 6 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 2 0) (.split 11 7 (.leaf [10,5,6,1,8,9,14,11,7] [13,3,4,0,2] 3 0) (.split 11 8 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 4 0) (.split 11 9 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 5 0) (.split 11 10 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 0 0) (.split 11 12 (.leaf [10,5,6,1,8,9,14,11,12] [13,3,4,0,2] 6 0) (.split 11 14 (.leaf [10,5,6,1,8,9,14,11] [13,3,4,0,2] 6 0) (.dead 11)))))))))))))
noncomputable def d416 : Cert := (.split 3 0 l232 (.split 3 1 l233 (.split 3 2 l199 (.split 3 5 l234 (.split 3 6 l235 (.split 3 7 l236 (.split 3 8 l237 (.split 3 9 l238 (.split 3 11 l239 (.split 3 12 (.leaf [10,0,1,8,9,14,4] [13,3,12] 1 1) (.split 3 13 l241 (.split 3 14 d415 (.dead 3)))))))))))))
noncomputable def d417 : Cert := (.split 9 0 l271 (.split 9 1 l44 (.split 9 3 l45 (.split 9 4 l226 (.split 9 5 l46 (.split 9 6 l47 (.split 9 7 l48 (.split 9 8 l49 (.split 9 10 l50 (.split 9 11 l51 (.split 9 12 (.leaf [10,0,1,8,9,12] [13,3,4,11] 0 1) (.split 9 14 d416 (.dead 9)))))))))))))
noncomputable def d420 : Cert := (.split 14 0 (.leaf [10,0,2,14] [13,3,4,11] 1 1) (.split 14 1 l68 (.split 14 2 l165 (.split 14 5 l69 (.split 14 6 l70 (.split 14 7 l71 (.split 14 8 l72 (.split 14 9 l73 (.split 14 10 (.leaf [10,0,2,14] [13,3,4,11] 0 1) (.split 14 11 d417 (.split 14 12 l74 (.split 14 13 l75 (.dead 14)))))))))))))
noncomputable def d423 : Cert := (.split 12 0 l242 (.split 12 1 l55 (.split 12 2 l163 (.split 12 4 l243 (.split 12 5 l56 (.split 12 6 l57 (.split 12 7 l58 (.split 12 8 l59 (.split 12 9 l60 (.split 12 10 d420 (.split 12 11 l244 (.split 12 13 l61 (.dead 12)))))))))))))
noncomputable def d424 : Cert := (.split 2 0 (.leaf [10,0,2] [13,3,4,11] 1 1) (.split 2 1 (.leaf [10,0,1,2] [13,3,4,11] 2 1) (.split 2 3 (.leaf [10,0,2,3] [13,12,14,4,11] 0 0) (.split 2 4 d271 (.split 2 5 (.leaf [10,0,2,5] [13,3,4,11] 1 1) (.split 2 6 (.leaf [10,0,1,2,6] [13,3,4,11] 2 1) (.split 2 7 (.leaf [10,0,2,7] [13,3,4,11] 1 1) (.split 2 8 (.leaf [10,0,2,8] [13,3,4,11] 2 1) (.split 2 9 (.leaf [10,0,2,9] [13,3,4,11] 2 1) (.split 2 10 (.leaf [10,0,2] [13,3,4,11] 0 1) (.split 2 12 d362 (.split 2 14 d423 (.dead 2)))))))))))))
noncomputable def d428 : Cert := (.split 0 3 (.leaf [10,0,3] [13,12,14,4,11] 0 0) (.split 0 4 l0 (.split 0 5 (.leaf [10,0,5] [13,3,4,11] 1 1) (.split 0 6 (.leaf [10,0,6,7] [13,3,4,11] 1 1) (.split 0 7 l1 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 (.leaf [10,0] [13,3,4,11] 0 1) (.split 0 11 d424 (.split 0 12 l4 (.split 0 13 l5 (.split 0 14 l6 (.dead 0)))))))))))))
noncomputable def d432 : Cert := (.split 4 1 (.leaf [10,0,2,11,3] [13,12,14,4,1,8,9] 0 0) (.split 4 2 d13 (.split 4 3 d230 (.split 4 5 (.leaf [10,0,2,11,3] [13,12,14,4,5,6,1,8,9] 0 0) (.split 4 6 (.leaf [10,0,2,11,3] [13,12,14,4,6,1,8,9] 0 0) (.split 4 7 (.leaf [10,0,2,11,3] [13,12,14,4,7,1,8,9] 0 0) (.split 4 8 (.leaf [10,0,2,11,3] [13,12,14,4,8,9] 0 0) (.split 4 9 (.leaf [10,0,2,11,3] [13,12,14,4,9] 0 0) (.split 4 11 d428 (.split 4 12 (.leaf [10,0,2,11,3] [13,12,14,4] 0 1) (.split 4 13 (.leaf [10,0,2,11,3] [13,12,14,4] 0 0) (.split 4 14 (.leaf [10,0,2,11,3] [13,12,14,4] 0 2) (.dead 4)))))))))))))
noncomputable def cert : Cert := d432

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 10 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30073_aux

theorem PEqualNP.Outside.L_lib_30073 : let N : List (List ℕ) := [[1, 2], [2, 8], [11, 13], [4, 10], [0, 10], [0, 6], [1, 7], [0, 1], [2, 9], [2, 13], [0, 5], [3, 13], [3, 14], [3, 12], [3, 4]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30073_aux.sound 15 PEqualNP.Outside.L_lib_30073_aux.NN 10 13 PEqualNP.Outside.L_lib_30073_aux.arcs PEqualNP.Outside.L_lib_30073_aux.cert (by decide) PEqualNP.Outside.L_lib_30073_aux.ok
