import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30811_aux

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

def NN : List (List ℕ) := [[2, 4], [0, 13], [4, 14], [5, 6], [3, 5], [6, 7], [7, 8], [8, 15], [9, 10], [10, 11], [11, 16], [1, 12], [1, 17], [0, 2], [3, 4], [8, 9], [11, 12], [0, 1]]

def arcs : List ℕ := [2,4,32,45,68,78,101,102,131,133,166,167,199,200,232,239,265,266,298,299,331,336,353,364,385,401,416,418,451,452,488,489,523,524,544,545]

noncomputable def c0 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,17,2,14] 0 0)
noncomputable def c1 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,17,13,2,14] 0 0)
noncomputable def c2 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,14] 0 0)
noncomputable def c3 : Cert := (.dead 17)
noncomputable def c4 : Cert := (.split 17 16 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 4) c3)
noncomputable def c5 : Cert := (.split 17 2 c0 (.split 17 3 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 0) (.split 17 4 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17,4] 1 0) (.split 17 5 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 1) (.split 17 6 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 2) (.split 17 7 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 3) (.split 17 8 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 4) (.split 17 9 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 5) (.split 17 10 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 6) (.split 17 11 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 7) (.split 17 12 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17] 1 8) (.split 17 13 c1 (.split 17 14 c2 (.split 17 15 (.leaf [1,0,2,14] [3,5,6,7,8,9,10,11,12,17,15] 1 4) c4))))))))))))))
noncomputable def c6 : Cert := (.leaf [1,0,4,5] [3,6,7,8,9,10,11,2,14] 0 0)
noncomputable def c7 : Cert := (.leaf [1,0,4,5] [3,6,7,8,9,10,11,13,2,14] 0 0)
noncomputable def c8 : Cert := (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,14] 0 0)
noncomputable def c9 : Cert := (.dead 11)
noncomputable def c10 : Cert := (.split 11 0 (.leaf [1,13,2,14,6,8,10,16,12] [3,5,7,15,9,11,0,4] 0 0) (.split 11 2 c6 (.split 11 3 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 0) (.split 11 4 (.leaf [1,0,2,14,6,8,10,16,12] [3,5,7,15,9,11,4] 0 0) (.split 11 5 (.leaf [1,0,2,14,6,8,10,16,12] [3,5,7,15,9,11] 0 1) (.split 11 6 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 1) (.split 11 7 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 2) (.split 11 8 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 3) (.split 11 9 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 4) (.split 11 10 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11] 0 5) (.split 11 13 c7 (.split 11 14 c8 (.split 11 15 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,15] 0 3) (.split 11 16 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,16] 0 6) (.split 11 17 (.leaf [1,13,2,14,6,8,10,16,12] [3,5,7,15,9,11,17,0,4] 0 0) c9)))))))))))))))
noncomputable def c11 : Cert := (.leaf [1,0,7,8,9,10,11] [3,5,2,4] 0 0)
noncomputable def c12 : Cert := (.leaf [1,13,2,4] [3,5,6,7,8,9,10,11,12,17,0] 2 1)
noncomputable def c13 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 1)
noncomputable def c14 : Cert := (.dead 4)
noncomputable def c15 : Cert := (.split 4 0 (.leaf [1,0,4] [3,5,2,14] 1 0) (.split 4 1 (.leaf [1,0,4] [3,5,2,14] 0 0) (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6,7,8,9,10,11] [3,5,2,14] 0 0) (.split 4 7 (.leaf [1,0,4,7,8,9,10,11] [3,5,2,14] 0 0) (.split 4 8 (.leaf [1,0,4,8,9,10,11] [3,5,2,14] 0 0) (.split 4 9 (.leaf [1,0,4,9,10,11] [3,5,2,14] 0 0) (.split 4 10 (.leaf [1,0,4,10,11] [3,5,2,14] 0 0) (.split 4 11 (.leaf [1,0,4,11] [3,5,2,14] 0 0) (.split 4 12 (.leaf [1,0,4,12] [3,5,2,14] 0 0) (.split 4 13 (.leaf [1,0,4,13] [3,5,2,14] 1 0) (.split 4 14 c13 (.split 4 15 (.leaf [1,0,4,15,8,9,10,11] [3,5,2,14] 0 0) (.split 4 16 (.leaf [1,0,4,16,11] [3,5,2,14] 0 0) (.split 4 17 (.leaf [1,0,4,17] [3,5,2,14] 1 0) c14)))))))))))))))
noncomputable def c16 : Cert := (.dead 0)
noncomputable def c17 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,2,4] 0 0) (.split 0 3 (.leaf [1,13,2,4,5] [3,6,7,8,9,10,11,12,17,0] 2 0) (.split 0 6 (.leaf [1,0,6,7,8,9,10,11] [3,5,2,4] 0 0) (.split 0 7 c11 (.split 0 8 (.leaf [1,0,8,9,10,11] [3,5,2,4] 0 0) (.split 0 9 (.leaf [1,0,9,10,11] [3,5,2,4] 0 0) (.split 0 10 (.leaf [1,0,10,11] [3,5,2,4] 0 0) (.split 0 11 (.leaf [1,0,11] [3,5,2,4] 0 0) (.split 0 12 (.leaf [1,0,12] [3,5,2,4] 0 0) (.split 0 13 (.leaf [1,0,13] [3,5,2,4] 1 0) (.split 0 14 (.leaf [1,0,14,6,7,8,9,10,11] [3,5,2,4] 0 0) (.split 0 15 (.leaf [1,0,15,8,9,10,11] [3,5,2,4] 0 0) (.split 0 16 (.leaf [1,0,16,11] [3,5,2,4] 0 0) (.split 0 17 (.leaf [1,0,17] [3,5,2,4] 1 0) (.split 0 5 c15 c16)))))))))))))))
noncomputable def c18 : Cert := (.leaf [1,0,4,5,9,10,11] [3,6,7,15,13,2,14] 0 0)
noncomputable def c19 : Cert := (.dead 15)
noncomputable def c20 : Cert := (.split 15 0 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,15,0,4] 0 0) (.split 15 1 (.leaf [1,13,2,14,6,7,15] [3,5,9,10,11,12,17,0,4] 0 0) (.split 15 2 (.leaf [1,0,4,5,9,10,11] [3,6,7,15,2,14] 0 0) (.split 15 3 (.leaf [1,0,2,4,5,9,10,11] [3,6,7,15] 0 0) (.split 15 4 (.leaf [1,0,2,14,6,8,9,10,11] [3,5,7,15,4] 0 0) (.split 15 5 (.leaf [1,0,2,14,6,8,9,10,11] [3,5,7,15] 0 1) (.split 15 6 (.leaf [1,0,2,4,5,9,10,11] [3,6,7,15] 0 1) (.split 15 7 (.leaf [1,0,2,4,5,9,10,11] [3,6,7,15] 0 2) (.split 15 10 (.leaf [1,13,2,14,6,8,9,11] [3,5,7,15,10,16,12,17,0,4] 0 0) (.split 15 11 (.leaf [1,13,2,14,6,7,15,11] [3,5,9,10,16,12,17,0,4] 0 0) (.split 15 12 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,15,12,17,0,4] 0 0) (.split 15 13 c18 (.split 15 14 (.leaf [1,0,2,4,5,9,10,11] [3,6,7,15,14] 0 0) (.split 15 16 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,15,16,12,17,0,4] 0 0) (.split 15 17 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,15,17,0,4] 0 0) c19)))))))))))))))
noncomputable def c21 : Cert := (.leaf [1,0,4,5,11] [3,6,7,8,9,2,14] 0 0)
noncomputable def c22 : Cert := (.leaf [1,0,4,5,11] [3,6,7,8,9,13,2,14] 0 0)
noncomputable def c23 : Cert := (.leaf [1,0,2,4,5,11] [3,6,7,8,9,14] 0 0)
noncomputable def c24 : Cert := (.dead 9)
noncomputable def c25 : Cert := (.split 9 0 (.leaf [1,13,2,14,6,8,10,11] [3,5,7,15,9,0,4] 0 0) (.split 9 1 (.leaf [1,13,2,14,6,7,8,9] [3,5,11,12,17,0,4] 0 0) (.split 9 2 c21 (.split 9 3 (.leaf [1,0,2,4,5,11] [3,6,7,8,9] 0 0) (.split 9 4 (.leaf [1,0,2,14,6,8,10,11] [3,5,7,15,9,4] 0 0) (.split 9 5 (.leaf [1,0,2,14,6,8,10,11] [3,5,7,15,9] 0 1) (.split 9 6 (.leaf [1,0,2,4,5,11] [3,6,7,8,9] 0 1) (.split 9 7 (.leaf [1,0,2,4,5,11] [3,6,7,8,9] 0 2) (.split 9 8 (.leaf [1,0,2,4,5,11] [3,6,7,8,9] 0 3) (.split 9 12 (.leaf [1,13,2,14,6,8,10,11] [3,5,7,15,9,12,17,0,4] 0 0) (.split 9 13 c22 (.split 9 14 c23 (.split 9 15 (.leaf [1,0,2,4,5,11] [3,6,7,8,9,15] 0 3) (.split 9 16 (.leaf [1,13,2,14,6,8,10,11] [3,5,7,15,9,16,12,17,0,4] 0 0) (.split 9 17 (.leaf [1,13,2,14,6,8,10,11] [3,5,7,15,9,17,0,4] 0 0) c24)))))))))))))))
noncomputable def c26 : Cert := (.leaf [1,0,7,8,9,10,11] [3,5,13,2,4] 0 0)
noncomputable def c27 : Cert := (.leaf [1,13,2,4] [3,5,6,7,8,9,10,11,12,17,0] 0 1)
noncomputable def c28 : Cert := (.leaf [1,13,2,4] [3,5,6,7,8,9,10,11,12,17,0] 1 1)
noncomputable def c29 : Cert := (.split 4 0 (.leaf [1,0,4] [3,5,13,2,14] 1 0) (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6,7,8,9,10,11] [3,5,13,2,14] 0 0) (.split 4 7 (.leaf [1,0,4,7,8,9,10,11] [3,5,13,2,14] 0 0) (.split 4 8 (.leaf [1,0,4,8,9,10,11] [3,5,13,2,14] 0 0) (.split 4 9 (.leaf [1,0,4,9,10,11] [3,5,13,2,14] 0 0) (.split 4 10 (.leaf [1,0,4,10,11] [3,5,13,2,14] 0 0) (.split 4 11 (.leaf [1,0,4,11] [3,5,13,2,14] 0 0) (.split 4 12 (.leaf [1,0,4,12] [3,5,13,2,14] 0 0) (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 (.leaf [1,0,4,15,8,9,10,11] [3,5,13,2,14] 0 0) (.split 4 16 (.leaf [1,0,4,16,11] [3,5,13,2,14] 0 0) (.split 4 17 (.leaf [1,0,4,17] [3,5,13,2,14] 1 0) c14)))))))))))))))
noncomputable def c30 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 0)
noncomputable def c31 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17,4] 1 0)
noncomputable def c32 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 1)
noncomputable def c33 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 2)
noncomputable def c34 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 3)
noncomputable def c35 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 4)
noncomputable def c36 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 5)
noncomputable def c37 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 6)
noncomputable def c38 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 7)
noncomputable def c39 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17] 1 8)
noncomputable def c40 : Cert := (.split 17 2 c0 (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 c1 (.split 17 14 c2 (.split 17 15 (.leaf [1,0,2,4,5,13] [3,6,7,8,9,10,11,12,17,15] 1 3) c4))))))))))))))
noncomputable def c41 : Cert := (.split 0 1 (.leaf [1,0] [3,5,13,2,4] 0 0) (.split 0 3 (.leaf [1,13,2,4,5] [3,6,7,8,9,10,11,12,17,0] 1 0) (.split 0 6 (.leaf [1,0,6,7,8,9,10,11] [3,5,13,2,4] 0 0) (.split 0 7 c26 (.split 0 8 (.leaf [1,0,8,9,10,11] [3,5,13,2,4] 0 0) (.split 0 9 (.leaf [1,0,9,10,11] [3,5,13,2,4] 0 0) (.split 0 10 (.leaf [1,0,10,11] [3,5,13,2,4] 0 0) (.split 0 11 (.leaf [1,0,11] [3,5,13,2,4] 0 0) (.split 0 12 (.leaf [1,0,12] [3,5,13,2,4] 0 0) (.split 0 14 (.leaf [1,0,14,6,7,8,9,10,11] [3,5,13,2,4] 0 0) (.split 0 15 (.leaf [1,0,15,8,9,10,11] [3,5,13,2,4] 0 0) (.split 0 16 (.leaf [1,0,16,11] [3,5,13,2,4] 0 0) (.split 0 17 (.leaf [1,0,17] [3,5,13,2,4] 1 0) (.split 0 5 c29 (.split 0 13 c40 c16)))))))))))))))
noncomputable def c42 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0] 0 0)
noncomputable def c43 : Cert := (.leaf [1,0,7,8,9,10,11] [3,5,14] 0 0)
noncomputable def c44 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,14] 0 0)
noncomputable def c45 : Cert := (.leaf [1,0,2,4,7,8,9,10,11] [3,5,14] 0 0)
noncomputable def c46 : Cert := (.split 4 0 (.leaf [1,13,0,2,4] [3,5,14] 2 0) (.split 4 1 (.leaf [1,13,0,2,4] [3,5,14] 0 0) (.split 4 2 (.leaf [1,13,0,2,4] [3,5,14] 3 0) (.split 4 6 (.leaf [1,0,2,4,6,7,8,9,10,11] [3,5,14] 0 0) (.split 4 7 c45 (.split 4 8 (.leaf [1,0,2,4,8,9,10,11] [3,5,14] 0 0) (.split 4 9 (.leaf [1,0,2,4,9,10,11] [3,5,14] 0 0) (.split 4 10 (.leaf [1,0,2,4,10,11] [3,5,14] 0 0) (.split 4 11 (.leaf [1,0,2,4,11] [3,5,14] 0 0) (.split 4 12 (.leaf [1,0,2,4,12] [3,5,14] 0 0) (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 (.leaf [1,0,2,4,15,8,9,10,11] [3,5,14] 0 0) (.split 4 16 (.leaf [1,0,2,4,16,11] [3,5,14] 0 0) (.split 4 17 (.leaf [1,0,2,4,17] [3,5,14] 1 0) c14)))))))))))))))
noncomputable def c47 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,14] 0 0) (.split 0 3 c42 (.split 0 6 (.leaf [1,0,6,7,8,9,10,11] [3,5,14] 0 0) (.split 0 7 c43 (.split 0 8 (.leaf [1,0,8,9,10,11] [3,5,14] 0 0) (.split 0 9 (.leaf [1,0,9,10,11] [3,5,14] 0 0) (.split 0 10 (.leaf [1,0,10,11] [3,5,14] 0 0) (.split 0 11 (.leaf [1,0,11] [3,5,14] 0 0) (.split 0 12 (.leaf [1,0,12] [3,5,14] 0 0) (.split 0 13 (.leaf [1,0,13] [3,5,14] 1 0) (.split 0 14 c44 (.split 0 15 (.leaf [1,0,15,8,9,10,11] [3,5,14] 0 0) (.split 0 16 (.leaf [1,0,16,11] [3,5,14] 0 0) (.split 0 17 (.leaf [1,0,17] [3,5,14] 1 0) (.split 0 5 c46 c16)))))))))))))))
noncomputable def c48 : Cert := (.dead 7)
noncomputable def c49 : Cert := (.split 7 0 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,0,4] 0 0) (.split 7 1 (.leaf [1,13,2,14,6,7] [3,5,15,8,9,10,11,12,17,0,4] 0 0) (.split 7 2 (.leaf [1,0,4,5,15,8,9,10,11] [3,6,7,2,14] 0 0) (.split 7 3 (.leaf [1,0,2,4,5,15,8,9,10,11] [3,6,7] 0 0) (.split 7 4 (.leaf [1,0,2,14,6,8,9,10,11] [3,5,7,4] 0 0) (.split 7 5 (.leaf [1,0,2,14,6,8,9,10,11] [3,5,7] 0 1) (.split 7 6 (.leaf [1,0,2,4,5,15,8,9,10,11] [3,6,7] 0 1) (.split 7 9 (.leaf [1,13,2,14,6,7,9,11] [3,5,15,8,10,16,12,17,0,4] 0 0) (.split 7 10 (.leaf [1,13,2,14,6,8,9,11] [3,5,7,10,16,12,17,0,4] 0 0) (.split 7 11 (.leaf [1,13,2,14,6,7,11] [3,5,15,8,9,10,16,12,17,0,4] 0 0) (.split 7 12 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,12,17,0,4] 0 0) (.split 7 13 (.leaf [1,0,4,5,15,8,9,10,11] [3,6,7,13,2,14] 0 0) (.split 7 14 (.leaf [1,0,2,4,5,15,8,9,10,11] [3,6,7,14] 0 0) (.split 7 16 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,16,12,17,0,4] 0 0) (.split 7 17 (.leaf [1,13,2,14,6,8,9,10,11] [3,5,7,17,0,4] 0 0) c48)))))))))))))))
noncomputable def c50 : Cert := (.dead 5)
noncomputable def c51 : Cert := (.split 5 0 (.leaf [1,13,2,14,6,7,8,9,10,11] [3,5,0,4] 0 0) (.split 5 3 (.leaf [1,0,2,14,6,7,8,9,10,11] [3,5] 0 0) (.split 5 4 (.leaf [1,0,2,14,6,7,8,9,10,11] [3,5,4] 0 0) (.split 5 8 (.leaf [1,13,2,14,6,7,15,9,11] [3,5,8,10,16,12,17,0,4] 0 0) (.split 5 10 (.leaf [1,13,2,14,6,7,8,9,11] [3,5,10,16,12,17,0,4] 0 0) (.split 5 12 (.leaf [1,13,2,14,6,7,8,9,10,11] [3,5,12,17,0,4] 0 0) (.split 5 16 (.leaf [1,13,2,14,6,7,8,9,10,11] [3,5,16,12,17,0,4] 0 0) (.split 5 17 (.leaf [1,13,2,14,6,7,8,9,10,11] [3,5,17,0,4] 0 0) (.split 5 1 c10 (.split 5 2 c17 (.split 5 9 c20 (.split 5 11 c25 (.split 5 13 c41 (.split 5 14 c47 (.split 5 15 c49 c50)))))))))))))))
noncomputable def c52 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,2,14] 0 0)
noncomputable def c53 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16] 0 0)
noncomputable def c54 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16] 0 1)
noncomputable def c55 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16] 0 2)
noncomputable def c56 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16] 0 3)
noncomputable def c57 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,13,2,14] 0 0)
noncomputable def c58 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,14] 0 0)
noncomputable def c59 : Cert := (.split 17 2 c0 (.split 17 3 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 0) (.split 17 4 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17,4] 1 0) (.split 17 5 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17] 1 1) (.split 17 6 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 1) (.split 17 7 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17] 1 3) (.split 17 8 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 2) (.split 17 9 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17] 1 5) (.split 17 10 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 3) (.split 17 11 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17] 1 6) (.split 17 12 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17] 0 5) (.split 17 13 c1 (.split 17 14 c2 (.split 17 15 (.leaf [1,0,2,14,8,10,16] [3,5,6,7,15,9,11,12,17] 1 4) c4))))))))))))))
noncomputable def c60 : Cert := (.leaf [1,0,5,7,15,9,11] [3,6,8,10,16,4] 0 0)
noncomputable def c61 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0] 0 1)
noncomputable def c62 : Cert := (.leaf [1,0,7,15,9,11] [3,5,6,8,10,16,4] 0 0)
noncomputable def c63 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0] 0 2)
noncomputable def c64 : Cert := (.leaf [1,0,9,11] [3,5,6,7,8,10,16,4] 0 0)
noncomputable def c65 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0] 0 3)
noncomputable def c66 : Cert := (.leaf [1,0,11] [3,5,6,7,8,9,10,16,4] 0 0)
noncomputable def c67 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,16,4] 1 0)
noncomputable def c68 : Cert := (.leaf [1,0,15,9,11] [3,5,6,7,8,10,16,4] 0 0)
noncomputable def c69 : Cert := (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,0] 0 4)
noncomputable def c70 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,6,7,8,9,10,16,4] 0 0) (.split 0 3 c42 (.split 0 5 c60 (.split 0 6 c61 (.split 0 7 c62 (.split 0 8 c63 (.split 0 9 c64 (.split 0 10 c65 (.split 0 11 c66 (.split 0 12 (.leaf [1,0,12] [3,5,6,7,8,9,10,16,4] 0 0) (.split 0 13 c67 (.split 0 14 c44 (.split 0 15 c68 (.split 0 16 c69 (.split 0 17 (.leaf [1,0,17] [3,5,6,7,8,9,10,16,4] 1 0) c16)))))))))))))))
noncomputable def c71 : Cert := (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9,4] 0 0)
noncomputable def c72 : Cert := (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9] 0 1)
noncomputable def c73 : Cert := (.leaf [1,0,4,5,7,15,9] [3,6,8,10,11,2,14] 0 0)
noncomputable def c74 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11] 0 0)
noncomputable def c75 : Cert := (.leaf [1,0,2,14,8,10,16,12] [3,5,6,7,15,9,11,4] 0 0)
noncomputable def c76 : Cert := (.leaf [1,0,2,14,8,10,16,12] [3,5,6,7,15,9,11] 0 1)
noncomputable def c77 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11] 0 1)
noncomputable def c78 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11] 0 2)
noncomputable def c79 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11] 0 3)
noncomputable def c80 : Cert := (.leaf [1,0,4,5,7,15,9] [3,6,8,10,11,13,2,14] 0 0)
noncomputable def c81 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,14] 0 0)
noncomputable def c82 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,16] 0 4)
noncomputable def c83 : Cert := (.split 11 0 (.leaf [1,13,2,14,8,10,16,12] [3,5,6,7,15,9,11,0] 0 1) (.split 11 2 c73 (.split 11 3 c74 (.split 11 4 c75 (.split 11 5 c76 (.split 11 6 c77 (.split 11 7 (.leaf [1,0,2,14,8,10,16,12] [3,5,6,7,15,9,11] 0 3) (.split 11 8 c78 (.split 11 9 (.leaf [1,0,2,14,8,10,16,12] [3,5,6,7,15,9,11] 0 5) (.split 11 10 c79 (.split 11 13 c80 (.split 11 14 c81 (.split 11 15 (.leaf [1,0,2,14,8,10,16,12] [3,5,6,7,15,9,11] 0 4) (.split 11 16 c82 (.split 11 17 (.leaf [1,13,2,14,8,10,16,12] [3,5,6,7,15,9,11,17,0] 0 1) c9)))))))))))))))
noncomputable def c84 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,16] 2 1)
noncomputable def c85 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,16] 0 1)
noncomputable def c86 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,16] 3 1)
noncomputable def c87 : Cert := (.leaf [1,0,4,6,8,10,11] [3,5,7,15,9,2,14] 0 0)
noncomputable def c88 : Cert := (.leaf [1,0,4,8,10,11] [3,5,6,7,15,9,2,14] 0 0)
noncomputable def c89 : Cert := (.leaf [1,0,4,10,11] [3,5,6,7,8,9,2,14] 0 0)
noncomputable def c90 : Cert := (.leaf [1,0,2,4,11] [3,5,6,7,8,9,10,16] 0 1)
noncomputable def c91 : Cert := (.leaf [1,0,2,4,12] [3,5,6,7,8,9,10,16] 0 1)
noncomputable def c92 : Cert := (.leaf [1,0,4,16,11] [3,5,6,7,8,9,2,14] 0 0)
noncomputable def c93 : Cert := (.split 4 17 (.leaf [1,0,2,4,17] [3,5,6,7,8,9,10,16] 1 1) c14)
noncomputable def c94 : Cert := (.split 4 0 c84 (.split 4 1 c85 (.split 4 2 c86 (.split 4 6 c87 (.split 4 7 (.leaf [1,0,2,4,7,15,9] [3,5,6,8,10,16] 2 1) (.split 4 8 c88 (.split 4 9 (.leaf [1,0,2,4,9] [3,5,6,7,8,10,16] 2 1) (.split 4 10 c89 (.split 4 11 c90 (.split 4 12 c91 (.split 4 13 (.leaf [1,0,2,4,13] [3,5,6,7,8,9,10,16] 1 1) (.split 4 14 (.leaf [1,0,2,4,14] [3,5,6,7,8,9,10,16] 3 1) (.split 4 15 (.leaf [1,0,2,4,15,9] [3,5,6,7,8,10,16] 2 1) (.split 4 16 c92 c93))))))))))))))
noncomputable def c95 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 1 2)
noncomputable def c96 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 0 2)
noncomputable def c97 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 2 2)
noncomputable def c98 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 3 2)
noncomputable def c99 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 4 2)
noncomputable def c100 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9] 5 2)
noncomputable def c101 : Cert := (.leaf [1,0,2,4,5,7,15,10,11] [3,6,8,9] 0 2)
noncomputable def c102 : Cert := (.leaf [1,0,2,4,5,7,15,11] [3,6,8,9] 0 2)
noncomputable def c103 : Cert := (.leaf [1,0,2,4,5,7,15,12] [3,6,8,9] 0 2)
noncomputable def c104 : Cert := (.leaf [1,0,2,4,5,7,15,13] [3,6,8,9] 1 2)
noncomputable def c105 : Cert := (.leaf [1,0,2,4,5,7,15,14] [3,6,8,9] 3 2)
noncomputable def c106 : Cert := (.split 15 17 (.leaf [1,0,2,4,5,7,15,17] [3,6,8,9] 1 2) c19)
noncomputable def c107 : Cert := (.split 15 0 c95 (.split 15 1 c96 (.split 15 2 c97 (.split 15 3 (.leaf [1,0,2,14,8,9] [3,5,6,7,15] 4 0) (.split 15 4 c98 (.split 15 5 c99 (.split 15 6 (.leaf [1,0,2,14,8,9] [3,5,6,7,15] 4 2) (.split 15 7 c100 (.split 15 10 c101 (.split 15 11 c102 (.split 15 12 c103 (.split 15 13 c104 (.split 15 14 c105 (.split 15 16 (.leaf [1,0,2,4,5,7,15,16] [3,6,8,9] 4 2) c106))))))))))))))
noncomputable def c108 : Cert := (.leaf [1,0,4,6,8,10,11] [3,5,7,15,9,13,2,14] 0 0)
noncomputable def c109 : Cert := (.leaf [1,0,2,4,7,15,9,11] [3,5,6,8,10,16] 0 1)
noncomputable def c110 : Cert := (.leaf [1,0,4,8,10,11] [3,5,6,7,15,9,13,2,14] 0 0)
noncomputable def c111 : Cert := (.leaf [1,0,2,4,9,11] [3,5,6,7,8,10,16] 0 1)
noncomputable def c112 : Cert := (.leaf [1,0,4,10,11] [3,5,6,7,8,9,13,2,14] 0 0)
noncomputable def c113 : Cert := (.leaf [1,0,2,4,15,9,11] [3,5,6,7,8,10,16] 0 1)
noncomputable def c114 : Cert := (.leaf [1,0,4,16,11] [3,5,6,7,8,9,13,2,14] 0 0)
noncomputable def c115 : Cert := (.split 4 0 (.leaf [1,0,2,4] [3,5,6,7,8,9,10,16] 1 1) (.split 4 1 (.leaf [1,0,2,4] [3,5,6,7,8,9,10,16] 0 1) (.split 4 2 (.leaf [1,0,2,4] [3,5,6,7,8,9,10,16] 2 1) (.split 4 6 c108 (.split 4 7 c109 (.split 4 8 c110 (.split 4 9 c111 (.split 4 10 c112 (.split 4 11 c90 (.split 4 12 c91 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 c113 (.split 4 16 c114 c93))))))))))))))
noncomputable def c116 : Cert := (.leaf [1,0,2,4,6,8,10,11] [3,5,7,15,9,14] 0 0)
noncomputable def c117 : Cert := (.leaf [1,0,2,4,8,10,11] [3,5,6,7,15,9,14] 0 0)
noncomputable def c118 : Cert := (.leaf [1,0,2,4,10,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c119 : Cert := (.leaf [1,0,2,4,16,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c120 : Cert := (.split 4 0 c84 (.split 4 1 c85 (.split 4 2 c86 (.split 4 6 c116 (.split 4 7 c109 (.split 4 8 c117 (.split 4 9 c111 (.split 4 10 c118 (.split 4 11 c90 (.split 4 12 c91 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 c113 (.split 4 16 c119 c93))))))))))))))
noncomputable def c121 : Cert := (.split 9 0 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,0] 0 1) (.split 9 3 (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9] 0 0) (.split 9 4 c71 (.split 9 5 c72 (.split 9 6 (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9] 0 2) (.split 9 7 (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9] 0 3) (.split 9 12 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,12,17,0] 0 1) (.split 9 15 (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9] 0 4) (.split 9 16 (.leaf [1,0,2,14,8,10,11] [3,5,6,7,15,9,16] 0 1) (.split 9 17 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,17,0] 0 1) (.split 9 1 c83 (.split 9 2 c94 (.split 9 8 c107 (.split 9 13 c115 (.split 9 14 c120 c24)))))))))))))))
noncomputable def c122 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,6,7,8,9,10,16] 0 1) (.split 0 3 c42 (.split 0 6 c61 (.split 0 7 (.leaf [1,0,7,15,9,11] [3,5,6,8,10,16] 0 1) (.split 0 8 c63 (.split 0 9 (.leaf [1,0,9,11] [3,5,6,7,8,10,16] 0 1) (.split 0 10 c65 (.split 0 11 (.leaf [1,0,11] [3,5,6,7,8,9,10,16] 0 1) (.split 0 12 (.leaf [1,0,12] [3,5,6,7,8,9,10,16] 0 1) (.split 0 13 (.leaf [1,0,13] [3,5,6,7,8,9,10,16] 1 1) (.split 0 14 c44 (.split 0 15 (.leaf [1,0,15,9,11] [3,5,6,7,8,10,16] 0 1) (.split 0 16 c69 (.split 0 17 (.leaf [1,0,17] [3,5,6,7,8,9,10,16] 1 1) (.split 0 5 c121 c16)))))))))))))))
noncomputable def c123 : Cert := (.leaf [1,0,4,5,8,10,11] [3,6,7,15,9,2,14] 0 0)
noncomputable def c124 : Cert := (.leaf [1,0,4,5,8,10,11] [3,6,7,15,9,13,2,14] 0 0)
noncomputable def c125 : Cert := (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9,14] 0 0)
noncomputable def c126 : Cert := (.split 11 0 (.leaf [1,13,2,14,8,10,16,12] [3,5,6,7,15,9,11,0,4] 0 0) (.split 11 2 c73 (.split 11 3 c74 (.split 11 4 c75 (.split 11 5 c76 (.split 11 6 c77 (.split 11 7 (.leaf [1,0,2,4,5,8,10,16,12] [3,6,7,15,9,11] 0 2) (.split 11 8 c78 (.split 11 9 (.leaf [1,0,2,4,5,8,10,16,12] [3,6,7,15,9,11] 0 4) (.split 11 10 c79 (.split 11 13 c80 (.split 11 14 c81 (.split 11 15 (.leaf [1,0,2,4,5,8,10,16,12] [3,6,7,15,9,11] 0 3) (.split 11 16 c82 (.split 11 17 (.leaf [1,13,2,14,8,10,16,12] [3,5,6,7,15,9,11,17,0,4] 0 0) c9)))))))))))))))
noncomputable def c127 : Cert := (.split 15 0 c95 (.split 15 1 c96 (.split 15 2 c97 (.split 15 3 (.leaf [1,0,2,4,5,8,9] [3,6,7,15] 5 0) (.split 15 4 c98 (.split 15 5 c99 (.split 15 6 (.leaf [1,0,2,4,5,8,9] [3,6,7,15] 5 1) (.split 15 7 c100 (.split 15 10 c101 (.split 15 11 c102 (.split 15 12 c103 (.split 15 13 c104 (.split 15 14 c105 (.split 15 16 (.leaf [1,0,2,4,5,7,15,16] [3,6,8,9] 5 2) c106))))))))))))))
noncomputable def c128 : Cert := (.split 9 0 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,0,4] 0 0) (.split 9 2 c123 (.split 9 3 (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9] 0 0) (.split 9 4 c71 (.split 9 5 c72 (.split 9 6 (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9] 0 1) (.split 9 7 (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9] 0 2) (.split 9 12 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,12,17,0,4] 0 0) (.split 9 13 c124 (.split 9 14 c125 (.split 9 15 (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9] 0 3) (.split 9 16 (.leaf [1,0,2,4,5,8,10,11] [3,6,7,15,9,16] 0 2) (.split 9 17 (.leaf [1,13,2,14,8,10,11] [3,5,6,7,15,9,17,0,4] 0 0) (.split 9 1 c126 (.split 9 8 c127 c24)))))))))))))))
noncomputable def c129 : Cert := (.split 5 0 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,16] 2 2) (.split 5 1 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,16] 0 2) (.split 5 2 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,16] 3 2) (.split 5 3 (.leaf [1,0,2,14,8,9,10,11] [3,5] 0 0) (.split 5 4 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,16] 4 2) (.split 5 9 (.leaf [1,0,2,4,5,9,11] [3,6,7,8,10,16] 0 2) (.split 5 10 (.leaf [1,13,2,14,8,9,11] [3,5,10,16,12,17,0,4] 0 0) (.split 5 11 (.leaf [1,0,2,4,5,11] [3,6,7,8,9,10,16] 0 2) (.split 5 12 (.leaf [1,0,2,4,5,12] [3,6,7,8,9,10,16] 0 2) (.split 5 13 (.leaf [1,0,2,4,5,13] [3,6,7,8,9,10,16] 1 2) (.split 5 14 (.leaf [1,0,2,4,5,14] [3,6,7,8,9,10,16] 3 2) (.split 5 15 (.leaf [1,0,2,4,5,15,9,11] [3,6,7,8,10,16] 0 2) (.split 5 16 (.leaf [1,13,2,14,8,9,10,11] [3,5,16,12,17,0,4] 0 0) (.split 5 17 (.leaf [1,0,2,4,5,17] [3,6,7,8,9,10,16] 1 2) (.split 5 8 c128 c50)))))))))))))))
noncomputable def c130 : Cert := (.split 15 0 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 1 3) (.split 15 1 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 0 3) (.split 15 2 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 2 3) (.split 15 3 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7,15] 0 0) (.split 15 4 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 3 3) (.split 15 5 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 4 3) (.split 15 6 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7,15] 0 2) (.split 15 7 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,16] 5 3) (.split 15 10 (.leaf [1,13,2,14,8,9,11] [3,5,6,7,15,10,16,12,17,0,4] 0 0) (.split 15 11 (.leaf [1,0,2,4,5,7,15,11] [3,6,8,9,10,16] 0 3) (.split 15 12 (.leaf [1,0,2,4,5,7,15,12] [3,6,8,9,10,16] 0 3) (.split 15 13 (.leaf [1,0,2,4,5,7,15,13] [3,6,8,9,10,16] 1 3) (.split 15 14 (.leaf [1,0,2,4,5,7,15,14] [3,6,8,9,10,16] 3 3) (.split 15 16 (.leaf [1,13,2,14,8,9,10,11] [3,5,6,7,15,16,12,17,0,4] 0 0) (.split 15 17 (.leaf [1,0,2,4,5,7,15,17] [3,6,8,9,10,16] 1 3) c19)))))))))))))))
noncomputable def c131 : Cert := (.split 7 0 (.leaf [1,0,2,4,5,7] [3,6,8,9,10,16,15] 1 2) (.split 7 1 (.leaf [1,0,2,4,5,7] [3,6,8,9,10,16,15] 0 2) (.split 7 2 (.leaf [1,0,2,4,5,7] [3,6,8,9,10,16,15] 2 2) (.split 7 3 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7] 0 0) (.split 7 4 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7,4] 0 0) (.split 7 5 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7] 0 1) (.split 7 6 (.leaf [1,0,2,14,8,9,10,11] [3,5,6,7] 0 2) (.split 7 9 (.leaf [1,0,2,4,5,7,9,11] [3,6,8,10,16,15] 0 2) (.split 7 10 (.leaf [1,13,2,14,8,9,11] [3,5,6,7,10,16,12,17,0,4] 0 0) (.split 7 11 (.leaf [1,0,2,4,5,7,11] [3,6,8,9,10,16,15] 0 2) (.split 7 12 (.leaf [1,0,2,4,5,7,12] [3,6,8,9,10,16,15] 0 2) (.split 7 13 (.leaf [1,0,2,4,5,7,13] [3,6,8,9,10,16,15] 1 2) (.split 7 14 (.leaf [1,0,2,4,5,7,14] [3,6,8,9,10,16,15] 3 2) (.split 7 16 (.leaf [1,13,2,14,8,9,10,11] [3,5,6,7,16,12,17,0,4] 0 0) (.split 7 17 (.leaf [1,0,2,4,5,7,17] [3,6,8,9,10,16,15] 1 2) c48)))))))))))))))
noncomputable def c132 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,2,14] 0 0)
noncomputable def c133 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,13,2,14] 0 0)
noncomputable def c134 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,14] 0 0)
noncomputable def c135 : Cert := (.dead 12)
noncomputable def c136 : Cert := (.split 12 16 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12] 0 4) c135)
noncomputable def c137 : Cert := (.split 12 0 (.leaf [1,13,2,14,8,10,16,17] [3,5,6,7,15,9,11,12,0,4] 0 0) (.split 12 2 c132 (.split 12 3 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12] 0 0) (.split 12 4 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12,4] 1 0) (.split 12 5 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12] 1 1) (.split 12 6 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12] 0 1) (.split 12 7 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12] 1 3) (.split 12 8 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12] 0 2) (.split 12 9 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12] 1 5) (.split 12 10 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12] 0 3) (.split 12 11 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12] 1 6) (.split 12 13 c133 (.split 12 14 c134 (.split 12 15 (.leaf [1,0,2,14,8,10,16,17] [3,5,6,7,15,9,11,12] 1 4) c136))))))))))))))
noncomputable def c138 : Cert := (.dead 16)
noncomputable def c139 : Cert := (.split 16 1 (.leaf [1,13,2,14,8,10,16] [3,5,6,7,15,9,11,12,17,0,4] 0 0) (.split 16 2 c52 (.split 16 3 c53 (.split 16 6 c54 (.split 16 8 c55 (.split 16 10 c56 (.split 16 13 c57 (.split 16 14 c58 (.split 16 0 c59 (.split 16 4 c70 (.split 16 5 c122 (.split 16 7 c129 (.split 16 9 c130 (.split 16 15 c131 (.split 16 17 c137 c138)))))))))))))))
noncomputable def c140 : Cert := (.leaf [1,13,2,14,10,16,12] [3,5,6,7,8,9,11,0,4] 0 0)
noncomputable def c141 : Cert := (.leaf [1,0,2,14,10,16,12] [3,5,6,7,8,9,11,4] 0 0)
noncomputable def c142 : Cert := (.leaf [1,0,2,14,10,16,12] [3,5,6,7,8,9,11] 0 1)
noncomputable def c143 : Cert := (.leaf [1,0,2,14,10,16,12] [3,5,6,7,8,9,11] 0 3)
noncomputable def c144 : Cert := (.leaf [1,0,2,14,10,16,12] [3,5,6,7,8,9,11] 0 5)
noncomputable def c145 : Cert := (.leaf [1,0,2,14,10,16,12] [3,5,6,7,8,9,11,15] 0 4)
noncomputable def c146 : Cert := (.leaf [1,13,2,14,10,16,12] [3,5,6,7,8,9,11,17,0,4] 0 0)
noncomputable def c147 : Cert := (.split 11 0 c140 (.split 11 2 c73 (.split 11 3 c74 (.split 11 4 c141 (.split 11 5 c142 (.split 11 6 c77 (.split 11 7 c143 (.split 11 8 c78 (.split 11 9 c144 (.split 11 10 c79 (.split 11 13 c80 (.split 11 14 c81 (.split 11 15 c145 (.split 11 16 c82 (.split 11 17 c146 c9)))))))))))))))
noncomputable def c148 : Cert := (.leaf [1,0,11] [3,5,6,7,8,9,2,4] 0 0)
noncomputable def c149 : Cert := (.split 4 0 (.leaf [1,0,4] [3,5,6,7,8,9,2,14] 1 0) (.split 4 1 (.leaf [1,0,4] [3,5,6,7,8,9,2,14] 0 0) (.split 4 2 c12 (.split 4 6 c87 (.split 4 7 (.leaf [1,13,2,4,7,15,9] [3,5,6,8,10,11,12,17,0] 2 1) (.split 4 8 c88 (.split 4 9 (.leaf [1,13,2,4,9] [3,5,6,7,8,10,11,12,17,0] 2 1) (.split 4 10 c89 (.split 4 11 (.leaf [1,0,4,11] [3,5,6,7,8,9,2,14] 0 0) (.split 4 12 (.leaf [1,0,4,12] [3,5,6,7,8,9,2,14] 0 0) (.split 4 13 (.leaf [1,0,4,13] [3,5,6,7,8,9,2,14] 1 0) (.split 4 14 c13 (.split 4 15 (.leaf [1,13,2,4,15,9] [3,5,6,7,8,10,11,12,17,0] 2 1) (.split 4 16 c92 (.split 4 17 (.leaf [1,0,4,17] [3,5,6,7,8,9,2,14] 1 0) c14)))))))))))))))
noncomputable def c150 : Cert := (.leaf [1,0,2,14,10,11] [3,5] 0 0)
noncomputable def c151 : Cert := (.leaf [1,0,2,14,10,11] [3,5,4] 0 0)
noncomputable def c152 : Cert := (.split 5 0 (.leaf [1,0,4,5] [3,6,7,8,9,2,14] 1 0) (.split 5 1 (.leaf [1,0,4,5] [3,6,7,8,9,2,14] 0 0) (.split 5 2 c11 (.split 5 3 c150 (.split 5 4 c151 (.split 5 8 c123 (.split 5 9 (.leaf [1,0,7,8,10,11] [3,5,9,2,4] 0 0) (.split 5 10 (.leaf [1,0,4,5,10,11] [3,6,7,8,9,2,14] 0 0) (.split 5 11 c21 (.split 5 12 (.leaf [1,0,4,5,12] [3,6,7,8,9,2,14] 0 0) (.split 5 13 (.leaf [1,0,4,5,13] [3,6,7,8,9,2,14] 1 0) (.split 5 14 c43 (.split 5 15 (.leaf [1,0,7,8,10,11] [3,5,15,9,2,4] 0 0) (.split 5 16 (.leaf [1,0,4,5,16,11] [3,6,7,8,9,2,14] 0 0) (.split 5 17 (.leaf [1,0,4,5,17] [3,6,7,8,9,2,14] 1 0) c50)))))))))))))))
noncomputable def c153 : Cert := (.leaf [1,0,9,10,11] [3,5,6,7,15,2,4] 0 0)
noncomputable def c154 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,15] 0 0)
noncomputable def c155 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,15,4] 0 0)
noncomputable def c156 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,15] 0 1)
noncomputable def c157 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,15] 0 2)
noncomputable def c158 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,15] 0 3)
noncomputable def c159 : Cert := (.leaf [1,0,9,10,11] [3,5,6,7,15,14] 0 0)
noncomputable def c160 : Cert := (.split 15 0 (.leaf [1,0,4,5,7,15] [3,6,8,9,2,14] 1 0) (.split 15 1 (.leaf [1,0,4,5,7,15] [3,6,8,9,2,14] 0 0) (.split 15 2 c153 (.split 15 3 c154 (.split 15 4 c155 (.split 15 5 c156 (.split 15 6 c157 (.split 15 7 c158 (.split 15 10 (.leaf [1,0,4,5,7,15,10,11] [3,6,8,9,2,14] 0 0) (.split 15 11 (.leaf [1,0,4,5,7,15,11] [3,6,8,9,2,14] 0 0) (.split 15 12 (.leaf [1,0,4,5,7,15,12] [3,6,8,9,2,14] 0 0) (.split 15 13 (.leaf [1,0,4,5,7,15,13] [3,6,8,9,2,14] 1 0) (.split 15 14 c159 (.split 15 16 (.leaf [1,0,4,5,7,15,16,11] [3,6,8,9,2,14] 0 0) (.split 15 17 (.leaf [1,0,4,5,7,15,17] [3,6,8,9,2,14] 1 0) c19)))))))))))))))
noncomputable def c161 : Cert := (.leaf [1,0,15,8,9,10,11] [3,5,6,7,2,4] 0 0)
noncomputable def c162 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7] 0 0)
noncomputable def c163 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7,4] 0 0)
noncomputable def c164 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7] 0 1)
noncomputable def c165 : Cert := (.leaf [1,0,2,14,10,11] [3,5,6,7] 0 2)
noncomputable def c166 : Cert := (.leaf [1,0,15,8,9,10,11] [3,5,6,7,14] 0 0)
noncomputable def c167 : Cert := (.split 7 0 (.leaf [1,0,4,5,7] [3,6,8,9,2,14] 1 0) (.split 7 1 (.leaf [1,0,4,5,7] [3,6,8,9,2,14] 0 0) (.split 7 2 c161 (.split 7 3 c162 (.split 7 4 c163 (.split 7 5 c164 (.split 7 6 c165 (.split 7 9 (.leaf [1,0,15,8,10,11] [3,5,6,7,9,2,4] 0 0) (.split 7 10 (.leaf [1,0,4,5,7,10,11] [3,6,8,9,2,14] 0 0) (.split 7 11 (.leaf [1,0,4,5,7,11] [3,6,8,9,2,14] 0 0) (.split 7 12 (.leaf [1,0,4,5,7,12] [3,6,8,9,2,14] 0 0) (.split 7 13 (.leaf [1,0,4,5,7,13] [3,6,8,9,2,14] 1 0) (.split 7 14 c166 (.split 7 16 (.leaf [1,0,4,5,7,16,11] [3,6,8,9,2,14] 0 0) (.split 7 17 (.leaf [1,0,4,5,7,17] [3,6,8,9,2,14] 1 0) c48)))))))))))))))
noncomputable def c168 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,6,7,8,9,2,4] 0 0) (.split 0 3 (.leaf [1,13,2,4,5,7,15,9] [3,6,8,10,11,12,17,0] 2 0) (.split 0 6 (.leaf [1,0,6,8,10,11] [3,5,7,15,9,2,4] 0 0) (.split 0 8 (.leaf [1,0,8,10,11] [3,5,6,7,15,9,2,4] 0 0) (.split 0 10 (.leaf [1,0,10,11] [3,5,6,7,8,9,2,4] 0 0) (.split 0 11 c148 (.split 0 12 (.leaf [1,0,12] [3,5,6,7,8,9,2,4] 0 0) (.split 0 13 (.leaf [1,0,13] [3,5,6,7,8,9,2,4] 1 0) (.split 0 14 (.leaf [1,0,14,10,11] [3,5,6,7,8,9,2,4] 0 0) (.split 0 16 (.leaf [1,0,16,11] [3,5,6,7,8,9,2,4] 0 0) (.split 0 17 (.leaf [1,0,17] [3,5,6,7,8,9,2,4] 1 0) (.split 0 5 c149 (.split 0 7 c152 (.split 0 9 c160 (.split 0 15 c167 c16)))))))))))))))
noncomputable def c169 : Cert := (.leaf [1,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2,14] 0 0)
noncomputable def c170 : Cert := (.leaf [1,5,7,15,9,11] [3,6,8,10,16,12,17,0,2,4] 0 0)
noncomputable def c171 : Cert := (.leaf [1,7,15,9,11] [3,5,6,8,10,16,12,17,0,2,4] 0 0)
noncomputable def c172 : Cert := (.leaf [1,9,11] [3,5,6,7,8,10,16,12,17,0,2,4] 0 0)
noncomputable def c173 : Cert := (.leaf [1,11] [3,5,6,7,8,9,10,16,12,17,0,2,4] 0 0)
noncomputable def c174 : Cert := (.leaf [1,15,9,11] [3,5,6,7,8,10,16,12,17,0,2,4] 0 0)
noncomputable def c175 : Cert := (.leaf [1,0,4,5,7,15,9,13] [3,6,8,10,11,2,14] 1 0)
noncomputable def c176 : Cert := (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11,14] 1 0)
noncomputable def c177 : Cert := (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11,16] 1 4)
noncomputable def c178 : Cert := (.leaf [1,0,4,5,7,15,9,10,11] [3,6,8,2,14] 0 0)
noncomputable def c179 : Cert := (.leaf [1,0,4,5,7,15,9,10,11] [3,6,8,13,2,14] 0 0)
noncomputable def c180 : Cert := (.leaf [1,0,2,4,5,7,15,9,10,11] [3,6,8,14] 0 0)
noncomputable def c181 : Cert := (.leaf [1,0,4,5,7,8] [3,6,2,14] 0 0)
noncomputable def c182 : Cert := (.leaf [1,0,4,5,7,8] [3,6,9,10,11,13,2,14] 0 0)
noncomputable def c183 : Cert := (.leaf [1,0,4,5,7,8] [3,6,10,11,13,2,14] 0 0)
noncomputable def c184 : Cert := (.leaf [1,0,4,5,7,8] [3,6,11,13,2,14] 0 0)
noncomputable def c185 : Cert := (.leaf [1,0,4,5,7,8] [3,6,13,2,14] 0 0)
noncomputable def c186 : Cert := (.leaf [1,0,2,4,5,7,8] [3,6,14] 0 0)
noncomputable def c187 : Cert := (.leaf [1,0,4,5,7,8] [3,6,15,9,10,11,13,2,14] 0 0)
noncomputable def c188 : Cert := (.leaf [1,0,4,5,7,8] [3,6,16,11,13,2,14] 0 0)
noncomputable def c189 : Cert := (.leaf [1,0] [3,5,6,7,8,9,10,11,13,2,4] 0 0)
noncomputable def c190 : Cert := (.leaf [1,13,2,4,5,7,15,9] [3,6,8,10,11,12,17,0] 1 0)
noncomputable def c191 : Cert := (.leaf [1,0,6] [3,5,7,8,9,10,11,13,2,4] 0 0)
noncomputable def c192 : Cert := (.leaf [1,0,8] [3,5,6,7,15,9,10,11,13,2,4] 0 0)
noncomputable def c193 : Cert := (.leaf [1,0,10,11] [3,5,6,7,8,9,13,2,4] 0 0)
noncomputable def c194 : Cert := (.leaf [1,0,11] [3,5,6,7,8,9,13,2,4] 0 0)
noncomputable def c195 : Cert := (.leaf [1,0,12] [3,5,6,7,8,9,10,11,13,2,4] 0 0)
noncomputable def c196 : Cert := (.leaf [1,0,16,11] [3,5,6,7,8,9,13,2,4] 0 0)
noncomputable def c197 : Cert := (.leaf [1,0,17] [3,5,6,7,8,9,10,11,13,2,4] 1 0)
noncomputable def c198 : Cert := (.leaf [1,0,4] [3,5,6,7,8,9,10,11,13,2,14] 1 0)
noncomputable def c199 : Cert := (.leaf [1,13,2,4,7,15,9] [3,5,6,8,10,11,12,17,0] 1 1)
noncomputable def c200 : Cert := (.leaf [1,0,4,8] [3,5,6,7,15,9,10,11,13,2,14] 0 0)
noncomputable def c201 : Cert := (.leaf [1,0,4,11] [3,5,6,7,8,9,13,2,14] 0 0)
noncomputable def c202 : Cert := (.leaf [1,0,4,12] [3,5,6,7,8,9,10,11,13,2,14] 0 0)
noncomputable def c203 : Cert := (.split 4 16 c114 (.split 4 17 (.leaf [1,0,4,17] [3,5,6,7,8,9,10,11,13,2,14] 1 0) c14))
noncomputable def c204 : Cert := (.split 4 9 (.leaf [1,13,2,4,9] [3,5,6,7,8,10,11,12,17,0] 1 1) (.split 4 10 c112 (.split 4 11 c201 (.split 4 12 c202 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 (.leaf [1,13,2,4,15,9] [3,5,6,7,8,10,11,12,17,0] 1 1) c203)))))))
noncomputable def c205 : Cert := (.split 4 0 c198 (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6] [3,5,7,8,9,10,11,13,2,14] 0 0) (.split 4 7 c199 (.split 4 8 c200 c204))))))
noncomputable def c206 : Cert := (.leaf [1,0,4,5] [3,6,7,8,9,10,11,13,2,14] 1 0)
noncomputable def c207 : Cert := (.leaf [1,0,7,8] [3,5,2,4] 0 0)
noncomputable def c208 : Cert := (.leaf [1,0,4,5,8] [3,6,7,15,9,10,11,13,2,14] 0 0)
noncomputable def c209 : Cert := (.leaf [1,0,4,5,10,11] [3,6,7,8,9,13,2,14] 0 0)
noncomputable def c210 : Cert := (.leaf [1,0,4,5,12] [3,6,7,8,9,10,11,13,2,14] 0 0)
noncomputable def c211 : Cert := (.leaf [1,0,7,8] [3,5,14] 0 0)
noncomputable def c212 : Cert := (.split 5 16 (.leaf [1,0,4,5,16,11] [3,6,7,8,9,13,2,14] 0 0) (.split 5 17 (.leaf [1,0,4,5,17] [3,6,7,8,9,10,11,13,2,14] 1 0) c50))
noncomputable def c213 : Cert := (.split 5 11 c22 (.split 5 12 c210 (.split 5 13 (.leaf [1,0,7,8] [3,5,13,2,4] 0 0) (.split 5 14 c211 (.split 5 15 (.leaf [1,0,7,8] [3,5,15,9,10,11,13,2,4] 0 0) c212)))))
noncomputable def c214 : Cert := (.split 5 10 c209 c213)
noncomputable def c215 : Cert := (.split 5 0 c206 (.split 5 1 c7 (.split 5 2 c207 (.split 5 3 c150 (.split 5 4 c151 (.split 5 8 c208 (.split 5 9 (.leaf [1,0,7,8] [3,5,9,10,11,13,2,4] 0 0) c214)))))))
noncomputable def c216 : Cert := (.leaf [1,0,4,5,7,15] [3,6,8,9,10,11,13,2,14] 1 0)
noncomputable def c217 : Cert := (.leaf [1,0,4,5,7,15] [3,6,8,9,10,11,13,2,14] 0 0)
noncomputable def c218 : Cert := (.leaf [1,0,4,5,7,15,10,11] [3,6,8,9,13,2,14] 0 0)
noncomputable def c219 : Cert := (.leaf [1,0,4,5,7,15,11] [3,6,8,9,13,2,14] 0 0)
noncomputable def c220 : Cert := (.leaf [1,0,4,5,7,15,12] [3,6,8,9,10,11,13,2,14] 0 0)
noncomputable def c221 : Cert := (.leaf [1,0,9,10,11] [3,5,6,7,15,13,2,4] 0 0)
noncomputable def c222 : Cert := (.leaf [1,0,4,5,7,15,16,11] [3,6,8,9,13,2,14] 0 0)
noncomputable def c223 : Cert := (.leaf [1,0,4,5,7,15,17] [3,6,8,9,10,11,13,2,14] 1 0)
noncomputable def c224 : Cert := (.split 15 10 c218 (.split 15 11 c219 (.split 15 12 c220 (.split 15 13 c221 (.split 15 14 c159 (.split 15 16 c222 (.split 15 17 c223 c19)))))))
noncomputable def c225 : Cert := (.split 15 0 c216 (.split 15 1 c217 (.split 15 2 c153 (.split 15 3 c154 (.split 15 4 c155 (.split 15 5 c156 (.split 15 6 c157 (.split 15 7 c158 c224))))))))
noncomputable def c226 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,12,17,15] 1 4)
noncomputable def c227 : Cert := (.split 17 14 c2 (.split 17 15 c226 c4))
noncomputable def c228 : Cert := (.split 17 2 c0 (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 c1 c227))))))))))))
noncomputable def c229 : Cert := (.leaf [1,0,4,5,7] [3,6,8,9,10,11,13,2,14] 1 0)
noncomputable def c230 : Cert := (.leaf [1,0,4,5,7] [3,6,8,9,10,11,13,2,14] 0 0)
noncomputable def c231 : Cert := (.leaf [1,0,15,8] [3,5,6,7,2,4] 0 0)
noncomputable def c232 : Cert := (.leaf [1,0,15,8] [3,5,6,7,9,10,11,13,2,4] 0 0)
noncomputable def c233 : Cert := (.leaf [1,0,4,5,7,10,11] [3,6,8,9,13,2,14] 0 0)
noncomputable def c234 : Cert := (.leaf [1,0,4,5,7,11] [3,6,8,9,13,2,14] 0 0)
noncomputable def c235 : Cert := (.leaf [1,0,4,5,7,12] [3,6,8,9,10,11,13,2,14] 0 0)
noncomputable def c236 : Cert := (.leaf [1,0,15,8] [3,5,6,7,14] 0 0)
noncomputable def c237 : Cert := (.split 7 16 (.leaf [1,0,4,5,7,16,11] [3,6,8,9,13,2,14] 0 0) (.split 7 17 (.leaf [1,0,4,5,7,17] [3,6,8,9,10,11,13,2,14] 1 0) c48))
noncomputable def c238 : Cert := (.split 7 11 c234 (.split 7 12 c235 (.split 7 13 (.leaf [1,0,15,8] [3,5,6,7,13,2,4] 0 0) (.split 7 14 c236 c237))))
noncomputable def c239 : Cert := (.split 7 9 c232 (.split 7 10 c233 c238))
noncomputable def c240 : Cert := (.split 7 0 c229 (.split 7 1 c230 (.split 7 2 c231 (.split 7 3 c162 (.split 7 4 c163 (.split 7 5 c164 (.split 7 6 c165 c239)))))))
noncomputable def c241 : Cert := (.split 0 1 c189 (.split 0 3 c190 (.split 0 6 c191 (.split 0 8 c192 (.split 0 10 c193 (.split 0 11 c194 (.split 0 12 c195 (.split 0 14 (.leaf [1,0,14,10,11] [3,5,6,7,8,9,13,2,4] 0 0) (.split 0 16 c196 (.split 0 17 c197 (.split 0 5 c205 (.split 0 7 c215 (.split 0 9 c225 (.split 0 13 c228 (.split 0 15 c240 c16)))))))))))))))
noncomputable def c242 : Cert := (.dead 6)
noncomputable def c243 : Cert := (.split 6 0 (.leaf [1,13,2,14,10,11] [3,5,6,0,4] 0 0) (.split 6 2 c181 (.split 6 3 (.leaf [1,0,2,14,10,11] [3,5,6] 0 0) (.split 6 4 (.leaf [1,0,2,14,10,11] [3,5,6,4] 0 0) (.split 6 5 (.leaf [1,0,2,14,10,11] [3,5,6] 0 1) (.split 6 9 c182 (.split 6 10 c183 (.split 6 11 c184 (.split 6 12 (.leaf [1,13,2,14,10,11] [3,5,6,12,17,0,4] 0 0) (.split 6 13 c185 (.split 6 14 c186 (.split 6 15 c187 (.split 6 16 c188 (.split 6 17 (.leaf [1,13,2,14,10,11] [3,5,6,17,0,4] 0 0) (.split 6 1 c241 c242)))))))))))))))
noncomputable def c244 : Cert := (.dead 8)
noncomputable def c245 : Cert := (.split 8 0 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,0,4] 0 0) (.split 8 2 c178 (.split 8 3 (.leaf [1,0,2,14,10,11] [3,5,6,7,8] 0 0) (.split 8 4 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,4] 0 0) (.split 8 5 (.leaf [1,0,2,14,10,11] [3,5,6,7,8] 0 1) (.split 8 6 (.leaf [1,0,2,14,10,11] [3,5,6,7,8] 0 2) (.split 8 7 (.leaf [1,0,2,14,10,11] [3,5,6,7,8] 0 3) (.split 8 11 (.leaf [1,0,4,5,7,15,9,10,16,12] [3,6,8,11,13,2,14] 0 0) (.split 8 12 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,12,17,0,4] 0 0) (.split 8 13 c179 (.split 8 14 c180 (.split 8 15 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,15] 0 4) (.split 8 16 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,16,12,17,0,4] 0 0) (.split 8 17 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,17,0,4] 0 0) (.split 8 1 c243 c244)))))))))))))))
noncomputable def c246 : Cert := (.split 11 0 c140 (.split 11 2 c175 (.split 11 3 (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11] 1 0) (.split 11 4 c141 (.split 11 5 c142 (.split 11 6 (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11] 1 1) (.split 11 7 c143 (.split 11 8 (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11] 1 2) (.split 11 9 c144 (.split 11 10 (.leaf [1,0,2,4,5,7,15,9,13] [3,6,8,10,11] 1 3) (.split 11 14 c176 (.split 11 15 c145 (.split 11 16 c177 (.split 11 17 c146 (.split 11 13 c245 c9)))))))))))))))
noncomputable def c247 : Cert := (.dead 1)
noncomputable def c248 : Cert := (.split 1 2 (.leaf [1,2,14,10,11] [3,5,6,7,8,9,13,0,4] 0 0) (.split 1 4 c169 (.split 1 5 c170 (.split 1 6 (.leaf [1,6,8,10,11] [3,5,7,15,9,13,0,2,4] 0 0) (.split 1 7 c171 (.split 1 8 (.leaf [1,8,10,11] [3,5,6,7,15,9,13,0,2,4] 0 0) (.split 1 9 c172 (.split 1 10 (.leaf [1,10,11] [3,5,6,7,8,9,13,0,2,4] 0 0) (.split 1 11 c173 (.split 1 12 (.leaf [1,12] [3,5,6,7,8,9,13,0,2,4] 0 0) (.split 1 14 (.leaf [1,14,10,11] [3,5,6,7,8,9,13,0,2,4] 0 0) (.split 1 15 c174 (.split 1 16 (.leaf [1,16,11] [3,5,6,7,8,9,13,0,2,4] 0 0) (.split 1 17 (.leaf [1,17] [3,5,6,7,8,9,13,0,2,4] 0 0) (.split 1 3 c246 c247)))))))))))))))
noncomputable def c249 : Cert := (.leaf [1,13,2,5,7,15,9,11] [3,6,8,10,16,12,17,0,4] 0 0)
noncomputable def c250 : Cert := (.leaf [1,13,2,7,15,9,11] [3,5,6,8,10,16,12,17,0,4] 0 0)
noncomputable def c251 : Cert := (.leaf [1,13,2,9,11] [3,5,6,7,8,10,16,12,17,0,4] 0 0)
noncomputable def c252 : Cert := (.leaf [1,13,2,15,9,11] [3,5,6,7,8,10,16,12,17,0,4] 0 0)
noncomputable def c253 : Cert := (.leaf [1,0,2,4,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c254 : Cert := (.leaf [1,0,2,4,5,10,11] [3,6,7,8,9,14] 0 0)
noncomputable def c255 : Cert := (.leaf [1,0,2,4,5,16,11] [3,6,7,8,9,14] 0 0)
noncomputable def c256 : Cert := (.split 5 0 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,14] 2 0) (.split 5 1 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,14] 0 0) (.split 5 2 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,14] 3 0) (.split 5 3 (.leaf [1,0,2,4,7,8,9,10,11] [3,5] 0 0) (.split 5 4 (.leaf [1,13,0,2,4,5] [3,6,7,8,9,14] 4 0) (.split 5 8 c125 (.split 5 9 (.leaf [1,0,2,4,7,8,10,11] [3,5,9,14] 0 0) (.split 5 10 c254 (.split 5 11 c23 (.split 5 12 (.leaf [1,0,2,4,5,12] [3,6,7,8,9,14] 0 0) (.split 5 13 (.leaf [1,0,2,4,5,13] [3,6,7,8,9,14] 1 0) (.split 5 14 c45 (.split 5 15 (.leaf [1,0,2,4,7,8,10,11] [3,5,15,9,14] 0 0) (.split 5 16 c255 (.split 5 17 (.leaf [1,0,2,4,5,17] [3,6,7,8,9,14] 1 0) c50)))))))))))))))
noncomputable def c257 : Cert := (.leaf [1,0,2,4,9,10,11] [3,5,6,7,15] 0 0)
noncomputable def c258 : Cert := (.leaf [1,0,2,4,9,10,11] [3,5,6,7,15] 0 2)
noncomputable def c259 : Cert := (.leaf [1,0,2,4,5,7,15,10,11] [3,6,8,9,14] 0 0)
noncomputable def c260 : Cert := (.leaf [1,0,2,4,5,7,15,11] [3,6,8,9,14] 0 0)
noncomputable def c261 : Cert := (.leaf [1,0,2,4,9,10,11] [3,5,6,7,15,14] 0 0)
noncomputable def c262 : Cert := (.leaf [1,0,2,4,5,7,15,16,11] [3,6,8,9,14] 0 0)
noncomputable def c263 : Cert := (.split 15 0 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 1 0) (.split 15 1 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 0 0) (.split 15 2 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 2 0) (.split 15 3 c257 (.split 15 4 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 3 0) (.split 15 5 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 4 0) (.split 15 6 c258 (.split 15 7 (.leaf [1,0,2,4,5,7,15] [3,6,8,9,14] 5 0) (.split 15 10 c259 (.split 15 11 c260 (.split 15 12 (.leaf [1,0,2,4,5,7,15,12] [3,6,8,9,14] 0 0) (.split 15 13 (.leaf [1,0,2,4,5,7,15,13] [3,6,8,9,14] 1 0) (.split 15 14 c261 (.split 15 16 c262 (.split 15 17 (.leaf [1,0,2,4,5,7,15,17] [3,6,8,9,14] 1 0) c19)))))))))))))))
noncomputable def c264 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 0)
noncomputable def c265 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 2)
noncomputable def c266 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 3)
noncomputable def c267 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 4)
noncomputable def c268 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 5)
noncomputable def c269 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 6)
noncomputable def c270 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 7)
noncomputable def c271 : Cert := (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 8)
noncomputable def c272 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,14] 1 0)
noncomputable def c273 : Cert := (.leaf [1,0,16,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c274 : Cert := (.split 0 15 (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0,15] 3 4) (.split 0 16 c273 (.split 0 17 (.leaf [1,13,2,4,14] [3,5,6,7,8,9,10,11,12,17,0] 3 9) c16)))
noncomputable def c275 : Cert := (.split 0 14 c44 c274)
noncomputable def c276 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,6,7,8,9,14] 0 0) (.split 0 3 c264 (.split 0 5 c13 (.split 0 6 c265 (.split 0 7 c266 (.split 0 8 c267 (.split 0 9 c268 (.split 0 10 c269 (.split 0 11 c270 (.split 0 12 c271 (.split 0 13 c272 c275)))))))))))
noncomputable def c277 : Cert := (.leaf [1,0,2,4,5,7,10,11] [3,6,8,9,14] 0 0)
noncomputable def c278 : Cert := (.leaf [1,0,2,4,5,7,11] [3,6,8,9,14] 0 0)
noncomputable def c279 : Cert := (.leaf [1,0,2,4,5,7,16,11] [3,6,8,9,14] 0 0)
noncomputable def c280 : Cert := (.split 7 0 (.leaf [1,0,2,4,5,7] [3,6,8,9,14] 1 0) (.split 7 1 (.leaf [1,0,2,4,5,7] [3,6,8,9,14] 0 0) (.split 7 2 (.leaf [1,0,4,15,8,9,10,11] [3,5,6,7,2] 0 0) (.split 7 3 (.leaf [1,0,2,4,15,8,9,10,11] [3,5,6,7] 0 0) (.split 7 4 c163 (.split 7 5 (.leaf [1,0,2,4,15,8,9,10,11] [3,5,6,7] 0 1) (.split 7 6 (.leaf [1,0,2,4,15,8,9,10,11] [3,5,6,7] 0 2) (.split 7 9 (.leaf [1,0,2,4,15,8,10,11] [3,5,6,7,9,14] 0 0) (.split 7 10 c277 (.split 7 11 c278 (.split 7 12 (.leaf [1,0,2,4,5,7,12] [3,6,8,9,14] 0 0) (.split 7 13 (.leaf [1,0,2,4,5,7,13] [3,6,8,9,14] 1 0) (.split 7 14 (.leaf [1,0,2,4,15,8,9,10,11] [3,5,6,7,14] 0 0) (.split 7 16 c279 (.split 7 17 (.leaf [1,0,2,4,5,7,17] [3,6,8,9,14] 1 0) c48)))))))))))))))
noncomputable def c281 : Cert := (.split 4 0 (.leaf [1,13,0,2,4] [3,5,6,7,8,9,14] 2 0) (.split 4 1 (.leaf [1,13,0,2,4] [3,5,6,7,8,9,14] 0 0) (.split 4 2 (.leaf [1,13,0,2,4] [3,5,6,7,8,9,14] 3 0) (.split 4 6 c116 (.split 4 8 c117 (.split 4 10 c118 (.split 4 11 c253 (.split 4 12 (.leaf [1,0,2,4,12] [3,5,6,7,8,9,14] 0 0) (.split 4 13 (.leaf [1,0,2,4,13] [3,5,6,7,8,9,14] 1 0) (.split 4 16 c119 (.split 4 17 (.leaf [1,0,2,4,17] [3,5,6,7,8,9,14] 1 0) (.split 4 7 c256 (.split 4 9 c263 (.split 4 14 c276 (.split 4 15 c280 c14)))))))))))))))
noncomputable def c282 : Cert := (.dead 2)
noncomputable def c283 : Cert := (.split 2 0 (.leaf [1,13,0,2] [3,5,6,7,8,9,14] 2 0) (.split 2 1 (.leaf [1,13,0,2] [3,5,6,7,8,9,14] 0 0) (.split 2 5 c249 (.split 2 6 (.leaf [1,0,2,6,8,10,11] [3,5,7,15,9,14] 0 0) (.split 2 7 c250 (.split 2 8 (.leaf [1,0,2,8,10,11] [3,5,6,7,15,9,14] 0 0) (.split 2 9 c251 (.split 2 10 (.leaf [1,0,2,10,11] [3,5,6,7,8,9,14] 0 0) (.split 2 11 (.leaf [1,0,2,11] [3,5,6,7,8,9,14] 0 0) (.split 2 12 (.leaf [1,0,2,12] [3,5,6,7,8,9,14] 0 0) (.split 2 13 (.leaf [1,0,2,13] [3,5,6,7,8,9,14] 1 0) (.split 2 15 c252 (.split 2 16 (.leaf [1,0,2,16,11] [3,5,6,7,8,9,14] 0 0) (.split 2 17 (.leaf [1,0,2,17] [3,5,6,7,8,9,14] 1 0) (.split 2 3 c281 c282)))))))))))))))
noncomputable def c284 : Cert := (.split 9 0 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,9,0,4] 0 0) (.split 9 3 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9] 0 0) (.split 9 4 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9,4] 0 0) (.split 9 5 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9] 0 1) (.split 9 6 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9] 0 2) (.split 9 7 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9] 0 3) (.split 9 8 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9] 0 4) (.split 9 12 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,9,12,17,0,4] 0 0) (.split 9 15 (.leaf [1,0,2,14,10,11] [3,5,6,7,8,9,15] 0 4) (.split 9 16 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,9,16,12,17,0,4] 0 0) (.split 9 17 (.leaf [1,13,2,14,10,11] [3,5,6,7,8,9,17,0,4] 0 0) (.split 9 1 c147 (.split 9 2 c168 (.split 9 13 c248 (.split 9 14 c283 c24)))))))))))))))
noncomputable def c285 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,2,14] 0 0)
noncomputable def c286 : Cert := (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,13,2,14] 0 0)
noncomputable def c287 : Cert := (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,14] 0 0)
noncomputable def c288 : Cert := (.leaf [1,13,2,14,12] [3,5,6,7,8,0,4] 0 0)
noncomputable def c289 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8] 0 0)
noncomputable def c290 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,4] 0 0)
noncomputable def c291 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8] 0 1)
noncomputable def c292 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8] 0 2)
noncomputable def c293 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8] 0 3)
noncomputable def c294 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,15] 0 4)
noncomputable def c295 : Cert := (.leaf [1,13,2,14,12] [3,5,6,7,8,17,0,4] 0 0)
noncomputable def c296 : Cert := (.leaf [1,13] [3,5,6,7,8,9,10,11,12,17,0,2,4] 0 0)
noncomputable def c297 : Cert := (.leaf [1,13,6,8] [3,5,7,15,9,10,11,12,17,0,2,4] 0 0)
noncomputable def c298 : Cert := (.leaf [1,13,8] [3,5,6,7,15,9,10,11,12,17,0,2,4] 0 0)
noncomputable def c299 : Cert := (.leaf [1,13,10] [3,5,6,7,8,9,11,12,17,0,2,4] 0 0)
noncomputable def c300 : Cert := (.leaf [1,13,11] [3,5,6,7,8,9,10,16,12,17,0,2,4] 0 0)
noncomputable def c301 : Cert := (.leaf [1,13,2,14,12] [3,5,6,7,8,9,10,11,0,4] 0 0)
noncomputable def c302 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 0)
noncomputable def c303 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,4] 0 0)
noncomputable def c304 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 1)
noncomputable def c305 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 2)
noncomputable def c306 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 3)
noncomputable def c307 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 4)
noncomputable def c308 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 5)
noncomputable def c309 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11] 0 6)
noncomputable def c310 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13] 0 0)
noncomputable def c311 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,15] 0 4)
noncomputable def c312 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,16] 0 7)
noncomputable def c313 : Cert := (.leaf [1,13,2,14,12] [3,5,6,7,8,9,10,11,17,0,4] 0 0)
noncomputable def c314 : Cert := (.leaf [1,13,0] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c315 : Cert := (.leaf [1,0,6,8] [3,5,7,15,9,10,11,2,4] 0 0)
noncomputable def c316 : Cert := (.leaf [1,0,8] [3,5,6,7,15,9,10,11,2,4] 0 0)
noncomputable def c317 : Cert := (.leaf [1,0,10] [3,5,6,7,8,9,11,2,4] 0 0)
noncomputable def c318 : Cert := (.leaf [1,0,12] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c319 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,2,4] 1 0)
noncomputable def c320 : Cert := (.leaf [1,0,14,12] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c321 : Cert := (.leaf [1,0,16,12] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c322 : Cert := (.leaf [1,0,17] [3,5,6,7,8,9,10,11,2,4] 1 0)
noncomputable def c323 : Cert := (.leaf [1,0,4] [3,5,6,7,8,9,10,11,2,14] 1 0)
noncomputable def c324 : Cert := (.leaf [1,0,4] [3,5,6,7,8,9,10,11,2,14] 0 0)
noncomputable def c325 : Cert := (.leaf [1,0,4,6,8] [3,5,7,15,9,10,11,2,14] 0 0)
noncomputable def c326 : Cert := (.leaf [1,0,4,8] [3,5,6,7,15,9,10,11,2,14] 0 0)
noncomputable def c327 : Cert := (.leaf [1,0,4,10] [3,5,6,7,8,9,11,2,14] 0 0)
noncomputable def c328 : Cert := (.leaf [1,13,2,4,11] [3,5,6,7,8,9,10,16,12,17,0] 0 1)
noncomputable def c329 : Cert := (.leaf [1,0,4,12] [3,5,6,7,8,9,10,11,2,14] 0 0)
noncomputable def c330 : Cert := (.leaf [1,0,4,13] [3,5,6,7,8,9,10,11,2,14] 1 0)
noncomputable def c331 : Cert := (.split 4 16 (.leaf [1,0,4,16,12] [3,5,6,7,8,9,10,11,2,14] 0 0) (.split 4 17 (.leaf [1,0,4,17] [3,5,6,7,8,9,10,11,2,14] 1 0) c14))
noncomputable def c332 : Cert := (.split 4 7 (.leaf [1,13,2,4,7,15,9,11] [3,5,6,8,10,16,12,17,0] 0 1) (.split 4 8 c326 (.split 4 9 (.leaf [1,13,2,4,9,11] [3,5,6,7,8,10,16,12,17,0] 0 1) (.split 4 10 c327 (.split 4 11 c328 (.split 4 12 c329 (.split 4 13 c330 (.split 4 14 c13 (.split 4 15 (.leaf [1,13,2,4,15,9,11] [3,5,6,7,8,10,16,12,17,0] 0 1) c331)))))))))
noncomputable def c333 : Cert := (.split 4 0 c323 (.split 4 1 c324 (.split 4 2 c12 (.split 4 6 c325 c332))))
noncomputable def c334 : Cert := (.leaf [1,0,4,5] [3,6,7,8,9,10,11,2,14] 1 0)
noncomputable def c335 : Cert := (.leaf [1,0,2,14,12] [3,5] 0 0)
noncomputable def c336 : Cert := (.leaf [1,0,2,14,12] [3,5,4] 0 0)
noncomputable def c337 : Cert := (.leaf [1,0,4,5,8] [3,6,7,15,9,10,11,2,14] 0 0)
noncomputable def c338 : Cert := (.leaf [1,0,7,8] [3,5,9,10,11,2,4] 0 0)
noncomputable def c339 : Cert := (.leaf [1,0,4,5,10] [3,6,7,8,9,11,2,14] 0 0)
noncomputable def c340 : Cert := (.leaf [1,0,7,8] [3,5,11,2,4] 0 0)
noncomputable def c341 : Cert := (.leaf [1,0,4,5,12] [3,6,7,8,9,10,11,2,14] 0 0)
noncomputable def c342 : Cert := (.leaf [1,0,2,14,12] [3,5,13] 0 0)
noncomputable def c343 : Cert := (.split 5 16 (.leaf [1,0,4,5,16,12] [3,6,7,8,9,10,11,2,14] 0 0) (.split 5 17 (.leaf [1,0,4,5,17] [3,6,7,8,9,10,11,2,14] 1 0) c50))
noncomputable def c344 : Cert := (.split 5 14 c211 (.split 5 15 (.leaf [1,0,7,8] [3,5,15,9,10,11,2,4] 0 0) c343))
noncomputable def c345 : Cert := (.split 5 11 c340 (.split 5 12 c341 (.split 5 13 c342 c344)))
noncomputable def c346 : Cert := (.split 5 0 c334 (.split 5 1 c6 (.split 5 2 c207 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 c337 (.split 5 9 c338 (.split 5 10 c339 c345))))))))
noncomputable def c347 : Cert := (.leaf [1,0,4,5,7,15] [3,6,8,9,10,11,2,14] 1 0)
noncomputable def c348 : Cert := (.leaf [1,0,4,5,7,15] [3,6,8,9,10,11,2,14] 0 0)
noncomputable def c349 : Cert := (.leaf [1,0,9,10] [3,5,6,7,15,2,4] 0 0)
noncomputable def c350 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15] 0 0)
noncomputable def c351 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15,4] 0 0)
noncomputable def c352 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15] 0 1)
noncomputable def c353 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15] 0 2)
noncomputable def c354 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15] 0 3)
noncomputable def c355 : Cert := (.leaf [1,0,4,5,7,15,10] [3,6,8,9,11,2,14] 0 0)
noncomputable def c356 : Cert := (.leaf [1,0,9,10] [3,5,6,7,15,11,2,4] 0 0)
noncomputable def c357 : Cert := (.leaf [1,0,4,5,7,15,12] [3,6,8,9,10,11,2,14] 0 0)
noncomputable def c358 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,15,13] 0 0)
noncomputable def c359 : Cert := (.leaf [1,0,9,10] [3,5,6,7,15,14] 0 0)
noncomputable def c360 : Cert := (.split 15 16 (.leaf [1,0,4,5,7,15,16,12] [3,6,8,9,10,11,2,14] 0 0) (.split 15 17 (.leaf [1,0,4,5,7,15,17] [3,6,8,9,10,11,2,14] 1 0) c19))
noncomputable def c361 : Cert := (.split 15 14 c359 c360)
noncomputable def c362 : Cert := (.split 15 0 c347 (.split 15 1 c348 (.split 15 2 c349 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 (.split 15 10 c355 (.split 15 11 c356 (.split 15 12 c357 (.split 15 13 c358 c361))))))))))))
noncomputable def c363 : Cert := (.leaf [1,0,4,5,7,15,9] [3,6,8,10,11,2,14] 1 0)
noncomputable def c364 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9] 0 0)
noncomputable def c365 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,4] 0 0)
noncomputable def c366 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9] 0 1)
noncomputable def c367 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9] 0 2)
noncomputable def c368 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9] 0 3)
noncomputable def c369 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9] 0 4)
noncomputable def c370 : Cert := (.leaf [1,0,4,5,7,15,9,12] [3,6,8,10,11,2,14] 0 0)
noncomputable def c371 : Cert := (.leaf [1,0,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c372 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,8,9,15] 0 4)
noncomputable def c373 : Cert := (.split 9 16 (.leaf [1,0,4,5,7,15,9,16,12] [3,6,8,10,11,2,14] 0 0) (.split 9 17 (.leaf [1,0,4,5,7,15,9,17] [3,6,8,10,11,2,14] 1 0) c24))
noncomputable def c374 : Cert := (.split 9 0 c363 (.split 9 1 c73 (.split 9 2 c148 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c370 (.split 9 13 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,13] 0 0) (.split 9 14 c371 (.split 9 15 c372 c373)))))))))))))
noncomputable def c375 : Cert := (.leaf [1,0,4,5,7] [3,6,8,9,10,11,2,14] 1 0)
noncomputable def c376 : Cert := (.leaf [1,0,4,5,7] [3,6,8,9,10,11,2,14] 0 0)
noncomputable def c377 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7] 0 0)
noncomputable def c378 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,4] 0 0)
noncomputable def c379 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7] 0 1)
noncomputable def c380 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7] 0 2)
noncomputable def c381 : Cert := (.leaf [1,0,15,8] [3,5,6,7,9,10,11,2,4] 0 0)
noncomputable def c382 : Cert := (.leaf [1,0,4,5,7,10] [3,6,8,9,11,2,14] 0 0)
noncomputable def c383 : Cert := (.leaf [1,0,15,8] [3,5,6,7,11,2,4] 0 0)
noncomputable def c384 : Cert := (.leaf [1,0,4,5,7,12] [3,6,8,9,10,11,2,14] 0 0)
noncomputable def c385 : Cert := (.leaf [1,0,2,14,12] [3,5,6,7,13] 0 0)
noncomputable def c386 : Cert := (.split 7 16 (.leaf [1,0,4,5,7,16,12] [3,6,8,9,10,11,2,14] 0 0) (.split 7 17 (.leaf [1,0,4,5,7,17] [3,6,8,9,10,11,2,14] 1 0) c48))
noncomputable def c387 : Cert := (.split 7 14 c236 c386)
noncomputable def c388 : Cert := (.split 7 11 c383 (.split 7 12 c384 (.split 7 13 c385 c387)))
noncomputable def c389 : Cert := (.split 7 0 c375 (.split 7 1 c376 (.split 7 2 c231 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 c381 (.split 7 10 c382 c388)))))))))
noncomputable def c390 : Cert := (.split 0 1 c314 (.split 0 3 c42 (.split 0 6 c315 (.split 0 8 c316 (.split 0 10 c317 (.split 0 12 c318 (.split 0 13 c319 (.split 0 14 c320 (.split 0 16 c321 (.split 0 17 c322 (.split 0 5 c333 (.split 0 7 c346 (.split 0 9 c362 (.split 0 11 c374 (.split 0 15 c389 c16)))))))))))))))
noncomputable def c391 : Cert := (.leaf [1,13,0,2] [3,5,6,7,8,9,10,11,14] 2 0)
noncomputable def c392 : Cert := (.leaf [1,13,0,2] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c393 : Cert := (.leaf [1,0,2,6,8] [3,5,7,15,9,10,11,14] 0 0)
noncomputable def c394 : Cert := (.leaf [1,0,2,8] [3,5,6,7,15,9,10,11,14] 0 0)
noncomputable def c395 : Cert := (.leaf [1,13,2,11] [3,5,6,7,8,9,10,16,12,17,0,4] 0 0)
noncomputable def c396 : Cert := (.leaf [1,0,2,12] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c397 : Cert := (.leaf [1,0,2,13] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c398 : Cert := (.leaf [1,0,2,16,12] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c399 : Cert := (.leaf [1,0,2,17] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c400 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,14] 1 0)
noncomputable def c401 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,14] 2 0)
noncomputable def c402 : Cert := (.leaf [1,0,2,4,5,7,15,9,12] [3,6,8,10,11,14] 0 0)
noncomputable def c403 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,14] 6 0)
noncomputable def c404 : Cert := (.leaf [1,0,2,4,5,7,15,9,16,12] [3,6,8,10,11,14] 0 0)
noncomputable def c405 : Cert := (.leaf [1,0,2,4,5,7,15,9,17] [3,6,8,10,11,14] 1 0)
noncomputable def c406 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,11,14] 2 0)
noncomputable def c407 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c408 : Cert := (.leaf [1,13,0,2,4] [3,5,6,7,8,9,10,11,14] 3 0)
noncomputable def c409 : Cert := (.leaf [1,0,2,4,6,8] [3,5,7,15,9,10,11,14] 0 0)
noncomputable def c410 : Cert := (.leaf [1,0,2,4,8] [3,5,6,7,15,9,10,11,14] 0 0)
noncomputable def c411 : Cert := (.leaf [1,0,2,4,10] [3,5,6,7,8,9,11,14] 0 0)
noncomputable def c412 : Cert := (.leaf [1,0,2,4,12] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c413 : Cert := (.leaf [1,0,2,4,13] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c414 : Cert := (.leaf [1,0,2,4,17] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c415 : Cert := (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,14] 2 0)
noncomputable def c416 : Cert := (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,14] 3 0)
noncomputable def c417 : Cert := (.leaf [1,0,2,4,7,8] [3,5] 0 0)
noncomputable def c418 : Cert := (.leaf [1,13,0,2,4,5] [3,6,7,8,9,10,11,14] 4 0)
noncomputable def c419 : Cert := (.leaf [1,0,2,4,5,8] [3,6,7,15,9,10,11,14] 0 0)
noncomputable def c420 : Cert := (.leaf [1,0,2,4,7,8] [3,5,9,10,11,14] 0 0)
noncomputable def c421 : Cert := (.leaf [1,0,2,4,5,10] [3,6,7,8,9,11,14] 0 0)
noncomputable def c422 : Cert := (.leaf [1,0,2,4,5,12] [3,6,7,8,9,10,11,14] 0 0)
noncomputable def c423 : Cert := (.leaf [1,0,2,4,5,13] [3,6,7,8,9,10,11,14] 1 0)
noncomputable def c424 : Cert := (.split 5 17 (.leaf [1,0,2,4,5,17] [3,6,7,8,9,10,11,14] 1 0) c50)
noncomputable def c425 : Cert := (.split 5 16 c255 c424)
noncomputable def c426 : Cert := (.split 5 11 c23 (.split 5 12 c422 (.split 5 13 c423 (.split 5 14 (.leaf [1,0,2,4,7,8] [3,5,14] 0 0) (.split 5 15 (.leaf [1,0,2,4,7,8] [3,5,15,9,10,11,14] 0 0) c425)))))
noncomputable def c427 : Cert := (.split 5 0 c415 (.split 5 1 c8 (.split 5 2 c416 (.split 5 3 c417 (.split 5 4 c418 (.split 5 8 c419 (.split 5 9 c420 (.split 5 10 c421 c426))))))))
noncomputable def c428 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 1 0)
noncomputable def c429 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 0 0)
noncomputable def c430 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 2 0)
noncomputable def c431 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 3 0)
noncomputable def c432 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 4 0)
noncomputable def c433 : Cert := (.leaf [1,0,2,4,5,7,15] [3,6,8,9,10,11,14] 5 0)
noncomputable def c434 : Cert := (.leaf [1,0,2,4,5,7,15,10] [3,6,8,9,11,14] 0 0)
noncomputable def c435 : Cert := (.leaf [1,0,2,4,5,7,15,12] [3,6,8,9,10,11,14] 0 0)
noncomputable def c436 : Cert := (.leaf [1,0,2,4,5,7,15,13] [3,6,8,9,10,11,14] 1 0)
noncomputable def c437 : Cert := (.split 15 17 (.leaf [1,0,2,4,5,7,15,17] [3,6,8,9,10,11,14] 1 0) c19)
noncomputable def c438 : Cert := (.split 15 16 c262 c437)
noncomputable def c439 : Cert := (.split 15 0 c428 (.split 15 1 c429 (.split 15 2 c430 (.split 15 3 (.leaf [1,0,2,4,9,10] [3,5,6,7,15] 0 0) (.split 15 4 c431 (.split 15 5 c432 (.split 15 6 (.leaf [1,0,2,4,9,10] [3,5,6,7,15] 0 2) (.split 15 7 c433 (.split 15 10 c434 (.split 15 11 c260 (.split 15 12 c435 (.split 15 13 c436 (.split 15 14 (.leaf [1,0,2,4,9,10] [3,5,6,7,15,14] 0 0) c438)))))))))))))
noncomputable def c440 : Cert := (.leaf [1,13,0] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c441 : Cert := (.leaf [1,0,13] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c442 : Cert := (.split 0 1 c440 (.split 0 3 c264 (.split 0 5 c13 (.split 0 6 c265 (.split 0 7 c266 (.split 0 8 c267 (.split 0 9 c268 (.split 0 10 c269 (.split 0 11 c270 (.split 0 12 c271 (.split 0 13 c441 c275)))))))))))
noncomputable def c443 : Cert := (.leaf [1,0,2,4,5,7] [3,6,8,9,10,11,14] 1 0)
noncomputable def c444 : Cert := (.leaf [1,0,2,4,5,7] [3,6,8,9,10,11,14] 0 0)
noncomputable def c445 : Cert := (.leaf [1,0,4,15,8] [3,5,6,7,2] 0 0)
noncomputable def c446 : Cert := (.leaf [1,0,2,4,15,8] [3,5,6,7] 0 0)
noncomputable def c447 : Cert := (.leaf [1,0,2,4,15,8] [3,5,6,7] 0 1)
noncomputable def c448 : Cert := (.leaf [1,0,2,4,15,8] [3,5,6,7] 0 2)
noncomputable def c449 : Cert := (.leaf [1,0,2,4,15,8] [3,5,6,7,9,10,11,14] 0 0)
noncomputable def c450 : Cert := (.leaf [1,0,2,4,5,7,10] [3,6,8,9,11,14] 0 0)
noncomputable def c451 : Cert := (.leaf [1,0,2,4,5,7,12] [3,6,8,9,10,11,14] 0 0)
noncomputable def c452 : Cert := (.leaf [1,0,2,4,5,7,13] [3,6,8,9,10,11,14] 1 0)
noncomputable def c453 : Cert := (.split 7 17 (.leaf [1,0,2,4,5,7,17] [3,6,8,9,10,11,14] 1 0) c48)
noncomputable def c454 : Cert := (.split 7 16 c279 c453)
noncomputable def c455 : Cert := (.split 7 11 c278 (.split 7 12 c451 (.split 7 13 c452 (.split 7 14 (.leaf [1,0,2,4,15,8] [3,5,6,7,14] 0 0) c454))))
noncomputable def c456 : Cert := (.split 7 0 c443 (.split 7 1 c444 (.split 7 2 c445 (.split 7 3 c446 (.split 7 4 c378 (.split 7 5 c447 (.split 7 6 c448 (.split 7 9 c449 (.split 7 10 c450 c455)))))))))
noncomputable def c457 : Cert := (.split 4 0 c406 (.split 4 1 c407 (.split 4 2 c408 (.split 4 6 c409 (.split 4 8 c410 (.split 4 10 c411 (.split 4 11 c253 (.split 4 12 c412 (.split 4 13 c413 (.split 4 16 c119 (.split 4 17 c414 (.split 4 7 c427 (.split 4 9 c439 (.split 4 14 c442 (.split 4 15 c456 c14)))))))))))))))
noncomputable def c458 : Cert := (.split 9 0 c400 (.split 9 1 c81 (.split 9 2 c401 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c402 (.split 9 13 c176 (.split 9 15 c403 (.split 9 16 c404 (.split 9 17 c405 (.split 9 14 c457 c24)))))))))))))))
noncomputable def c459 : Cert := (.split 2 0 c391 (.split 2 1 c392 (.split 2 5 c249 (.split 2 6 c393 (.split 2 7 c250 (.split 2 8 c394 (.split 2 9 c251 (.split 2 10 (.leaf [1,0,2,10] [3,5,6,7,8,9,11,14] 0 0) (.split 2 11 c395 (.split 2 12 c396 (.split 2 13 c397 (.split 2 15 c252 (.split 2 16 c398 (.split 2 17 c399 (.split 2 3 c458 c282)))))))))))))))
noncomputable def c460 : Cert := (.split 11 0 c301 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 c310 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 2 c390 (.split 11 14 c459 c9)))))))))))))))
noncomputable def c461 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,10,11,0,2,4] 0 0)
noncomputable def c462 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c463 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c464 : Cert := (.leaf [1,2,14,12] [3,5,6,7,8,9,10,11,13,0,4] 0 0)
noncomputable def c465 : Cert := (.leaf [1,6,8] [3,5,7,15,9,10,11,12,17,0,2,4] 0 0)
noncomputable def c466 : Cert := (.leaf [1,8] [3,5,6,7,15,9,10,11,12,17,0,2,4] 0 0)
noncomputable def c467 : Cert := (.leaf [1,10] [3,5,6,7,8,9,11,12,17,0,2,4] 0 0)
noncomputable def c468 : Cert := (.leaf [1,12] [3,5,6,7,8,9,10,11,13,0,2,4] 0 0)
noncomputable def c469 : Cert := (.leaf [1,14,12] [3,5,6,7,8,9,10,11,13,0,2,4] 0 0)
noncomputable def c470 : Cert := (.leaf [1,16,12] [3,5,6,7,8,9,10,11,13,0,2,4] 0 0)
noncomputable def c471 : Cert := (.leaf [1,17] [3,5,6,7,8,9,10,11,13,0,2,4] 0 0)
noncomputable def c472 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,0,2,4] 0 0)
noncomputable def c473 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,2,4] 0 0)
noncomputable def c474 : Cert := (.leaf [1,0,4,5,7,15,9,12] [3,6,8,10,11,13,2,14] 0 0)
noncomputable def c475 : Cert := (.leaf [1,13,12] [3,5,6,7,8,9,14] 0 0)
noncomputable def c476 : Cert := (.leaf [1,0,4,5,7,15,9,16,12] [3,6,8,10,11,13,2,14] 0 0)
noncomputable def c477 : Cert := (.leaf [1,0,4,5,7,15,9,17] [3,6,8,10,11,13,2,14] 1 0)
noncomputable def c478 : Cert := (.leaf [1,13,12] [3,5,6,7,15,2,4] 0 0)
noncomputable def c479 : Cert := (.leaf [1,0,4,5,7,15,10] [3,6,8,9,11,13,2,14] 0 0)
noncomputable def c480 : Cert := (.leaf [1,13,12] [3,5,6,7,15,14] 0 0)
noncomputable def c481 : Cert := (.leaf [1,13,2,4,5,7,15] [3,6,8,9,10,11,12,17,0] 1 0)
noncomputable def c482 : Cert := (.leaf [1,0,6,8] [3,5,7,15,9,10,11,13,2,4] 0 0)
noncomputable def c483 : Cert := (.leaf [1,0,9,10] [3,5,6,7,15,13,2,4] 0 0)
noncomputable def c484 : Cert := (.leaf [1,0,10] [3,5,6,7,8,9,11,13,2,4] 0 0)
noncomputable def c485 : Cert := (.leaf [1,0,14,12] [3,5,6,7,8,9,10,11,13,2,4] 0 0)
noncomputable def c486 : Cert := (.leaf [1,0,4,6,8] [3,5,7,15,9,10,11,13,2,14] 0 0)
noncomputable def c487 : Cert := (.leaf [1,13,2,4,7,15] [3,5,6,8,9,10,11,12,17,0] 1 1)
noncomputable def c488 : Cert := (.split 4 11 c201 (.split 4 12 c202 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 (.leaf [1,13,2,4,15] [3,5,6,7,8,9,10,11,12,17,0] 1 1) c203)))))
noncomputable def c489 : Cert := (.split 4 9 (.leaf [1,0,4,9,10] [3,5,6,7,15,13,2,14] 0 0) (.split 4 10 (.leaf [1,0,4,10] [3,5,6,7,8,9,11,13,2,14] 0 0) c488))
noncomputable def c490 : Cert := (.split 4 0 c198 (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 c486 (.split 4 7 c487 (.split 4 8 c200 c489))))))
noncomputable def c491 : Cert := (.leaf [1,13,12] [3,5,0,2,4] 0 0)
noncomputable def c492 : Cert := (.leaf [1,0,4,5,9,10] [3,6,7,15,13,2,14] 0 0)
noncomputable def c493 : Cert := (.leaf [1,0,4,5,10] [3,6,7,8,9,11,13,2,14] 0 0)
noncomputable def c494 : Cert := (.split 5 0 c491 (.split 5 1 c7 (.split 5 2 c207 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 c208 (.split 5 9 c492 (.split 5 10 c493 c213))))))))
noncomputable def c495 : Cert := (.split 17 2 c0 (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,16,12,17,13] 0 5) c227))))))))))))
noncomputable def c496 : Cert := (.leaf [1,13,12] [3,5,6,7,0,2,4] 0 0)
noncomputable def c497 : Cert := (.leaf [1,0,4,5,7,10] [3,6,8,9,11,13,2,14] 0 0)
noncomputable def c498 : Cert := (.split 7 0 c496 (.split 7 1 c230 (.split 7 2 c231 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 c232 (.split 7 10 c497 c238)))))))))
noncomputable def c499 : Cert := (.split 0 1 c189 (.split 0 3 c481 (.split 0 6 c482 (.split 0 8 c192 (.split 0 9 c483 (.split 0 10 c484 (.split 0 11 c194 (.split 0 12 c195 (.split 0 14 c485 (.split 0 16 c196 (.split 0 17 c197 (.split 0 5 c490 (.split 0 7 c494 (.split 0 13 c495 (.split 0 15 c498 c16)))))))))))))))
noncomputable def c500 : Cert := (.split 15 0 c216 (.split 15 1 c217 (.split 15 2 c478 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 (.split 15 10 c479 (.split 15 11 c219 (.split 15 12 c220 (.split 15 14 c480 (.split 15 16 c222 (.split 15 17 c223 (.split 15 13 c499 c19)))))))))))))))
noncomputable def c501 : Cert := (.split 9 0 c472 (.split 9 1 c80 (.split 9 2 c473 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c474 (.split 9 14 c475 (.split 9 15 c372 (.split 9 16 c476 (.split 9 17 c477 (.split 9 13 c500 c24)))))))))))))))
noncomputable def c502 : Cert := (.split 1 2 c464 (.split 1 4 c169 (.split 1 5 c170 (.split 1 6 c465 (.split 1 7 c171 (.split 1 8 c466 (.split 1 9 c172 (.split 1 10 c467 (.split 1 11 c173 (.split 1 12 c468 (.split 1 14 c469 (.split 1 15 c174 (.split 1 16 c470 (.split 1 17 c471 (.split 1 3 c501 c247)))))))))))))))
noncomputable def c503 : Cert := (.split 11 0 c461 (.split 11 2 c462 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 14 c463 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 13 c502 c9)))))))))))))))
noncomputable def c504 : Cert := (.leaf [1,13,2] [3,5,6,7,8,9,10,11,12,17,0,4] 0 0)
noncomputable def c505 : Cert := (.leaf [1,13,2,6,8] [3,5,7,15,9,10,11,12,17,0,4] 0 0)
noncomputable def c506 : Cert := (.leaf [1,13,2,8] [3,5,6,7,15,9,10,11,12,17,0,4] 0 0)
noncomputable def c507 : Cert := (.leaf [1,13,2,10] [3,5,6,7,8,9,11,12,17,0,4] 0 0)
noncomputable def c508 : Cert := (.leaf [1,13,2] [3,5,6,7,8,9,10,11,12,17,0,4] 1 0)
noncomputable def c509 : Cert := (.split 2 0 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2] 0 7) (.split 2 1 c504 (.split 2 3 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2] 0 0) (.split 2 5 c249 (.split 2 6 c505 (.split 2 7 c250 (.split 2 8 c506 (.split 2 9 c251 (.split 2 10 c507 (.split 2 11 c395 (.split 2 12 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2] 0 5) (.split 2 13 c508 (.split 2 15 c252 (.split 2 16 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2] 0 4) (.split 2 17 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2] 0 6) c282)))))))))))))))
noncomputable def c510 : Cert := (.leaf [1,13,16,12] [3,5,6,7,8,9,10,11,2,4] 0 0)
noncomputable def c511 : Cert := (.split 11 17 c313 c9)
noncomputable def c512 : Cert := (.split 11 15 c311 (.split 11 16 c312 c511))
noncomputable def c513 : Cert := (.split 11 0 (.leaf [1,13,16,12] [3,5,6,7,8,9,10,11,0,2,4] 0 0) (.split 11 2 c510 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13,16] 0 7) (.split 11 14 (.leaf [1,13,16,12] [3,5,6,7,8,9,10,11,14] 0 0) c512))))))))))))
noncomputable def c514 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,0,2,4] 0 0)
noncomputable def c515 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,2,4] 0 0)
noncomputable def c516 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 0)
noncomputable def c517 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,4] 0 0)
noncomputable def c518 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 1)
noncomputable def c519 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 2)
noncomputable def c520 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 3)
noncomputable def c521 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 4)
noncomputable def c522 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 5)
noncomputable def c523 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 6)
noncomputable def c524 : Cert := (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12] 0 7)
noncomputable def c525 : Cert := (.split 12 14 (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,14] 0 0) (.split 12 15 (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,15] 0 4) (.split 12 16 (.leaf [1,13,17] [3,5,6,7,8,9,10,11,12,16] 0 7) c135)))
noncomputable def c526 : Cert := (.split 12 0 c514 (.split 12 2 c515 (.split 12 3 c516 (.split 12 4 c517 (.split 12 5 c518 (.split 12 6 c519 (.split 12 7 c520 (.split 12 8 c521 (.split 12 9 c522 (.split 12 10 c523 (.split 12 11 c524 (.split 12 13 c133 c525))))))))))))
noncomputable def c527 : Cert := (.dead 13)
noncomputable def c528 : Cert := (.split 13 1 c296 (.split 13 4 (.leaf [1,13,4,5,7,15,9,11] [3,6,8,10,16,12,17,0,2,14] 0 0) (.split 13 5 (.leaf [1,13,5,7,15,9,11] [3,6,8,10,16,12,17,0,2,4] 0 0) (.split 13 6 c297 (.split 13 7 (.leaf [1,13,7,15,9,11] [3,5,6,8,10,16,12,17,0,2,4] 0 0) (.split 13 8 c298 (.split 13 9 (.leaf [1,13,9,11] [3,5,6,7,8,10,16,12,17,0,2,4] 0 0) (.split 13 10 c299 (.split 13 11 c300 (.split 13 15 (.leaf [1,13,15,9,11] [3,5,6,7,8,10,16,12,17,0,2,4] 0 0) (.split 13 3 c460 (.split 13 12 c503 (.split 13 14 c509 (.split 13 16 c513 (.split 13 17 c526 c527)))))))))))))))
noncomputable def c529 : Cert := (.leaf [1,0,4,5,7,15,9,10] [3,6,8,11,2,14] 0 0)
noncomputable def c530 : Cert := (.leaf [1,0,4,5,7,15,9,10] [3,6,8,11,13,2,14] 0 0)
noncomputable def c531 : Cert := (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,11,14] 0 0)
noncomputable def c532 : Cert := (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,11,16] 0 3)
noncomputable def c533 : Cert := (.split 11 0 c301 (.split 11 2 c529 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 c530 (.split 11 14 c531 (.split 11 15 c311 (.split 11 16 c532 c511))))))))))))))
noncomputable def c534 : Cert := (.leaf [1,13,2,4,5,7,15,9,10] [3,6,8,12,17,0] 0 0)
noncomputable def c535 : Cert := (.leaf [1,13,2,4,5,7,15,9,10] [3,6,8,12,17,0,11] 0 3)
noncomputable def c536 : Cert := (.leaf [1,13,2,4,7,15,9,10] [3,5,6,8,12,17,0] 0 1)
noncomputable def c537 : Cert := (.leaf [1,13,2,4,9,10] [3,5,6,7,8,12,17,0] 0 1)
noncomputable def c538 : Cert := (.leaf [1,13,2,4,15,9,10] [3,5,6,7,8,12,17,0] 0 1)
noncomputable def c539 : Cert := (.split 4 0 c323 (.split 4 1 c324 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6,8,10] [3,5,7,15,9,11,2,14] 0 0) (.split 4 7 c536 (.split 4 8 (.leaf [1,0,4,8,10] [3,5,6,7,15,9,11,2,14] 0 0) (.split 4 9 c537 (.split 4 10 c327 (.split 4 11 c328 (.split 4 12 c329 (.split 4 13 c330 (.split 4 14 c13 (.split 4 15 c538 c331)))))))))))))
noncomputable def c540 : Cert := (.leaf [1,0,7,8,9,10] [3,5,2,4] 0 0)
noncomputable def c541 : Cert := (.leaf [1,0,7,8,9,10] [3,5,14] 0 0)
noncomputable def c542 : Cert := (.split 5 0 c334 (.split 5 1 c6 (.split 5 2 c540 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 (.leaf [1,0,4,5,8,10] [3,6,7,15,9,11,2,14] 0 0) (.split 5 9 (.leaf [1,0,7,8,10] [3,5,9,11,2,4] 0 0) (.split 5 10 c339 (.split 5 11 (.leaf [1,0,7,8,9,10] [3,5,11,2,4] 0 0) (.split 5 12 c341 (.split 5 13 c342 (.split 5 14 c541 (.split 5 15 (.leaf [1,0,7,8,10] [3,5,15,9,11,2,4] 0 0) c343)))))))))))))
noncomputable def c543 : Cert := (.leaf [1,0,15,8,9,10] [3,5,6,7,2,4] 0 0)
noncomputable def c544 : Cert := (.leaf [1,0,15,8,9,10] [3,5,6,7,14] 0 0)
noncomputable def c545 : Cert := (.split 7 0 c375 (.split 7 1 c376 (.split 7 2 c543 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10] [3,5,6,7,9,11,2,4] 0 0) (.split 7 10 c382 (.split 7 11 (.leaf [1,0,15,8,9,10] [3,5,6,7,11,2,4] 0 0) (.split 7 12 c384 (.split 7 13 c385 (.split 7 14 c544 c386)))))))))))))
noncomputable def c546 : Cert := (.split 0 1 c314 (.split 0 3 c534 (.split 0 6 (.leaf [1,0,6,8,10] [3,5,7,15,9,11,2,4] 0 0) (.split 0 8 (.leaf [1,0,8,10] [3,5,6,7,15,9,11,2,4] 0 0) (.split 0 10 c317 (.split 0 11 c535 (.split 0 12 c318 (.split 0 13 c319 (.split 0 14 c320 (.split 0 16 c321 (.split 0 17 c322 (.split 0 5 c539 (.split 0 7 c542 (.split 0 9 c362 (.split 0 15 c545 c16)))))))))))))))
noncomputable def c547 : Cert := (.leaf [1,0,12] [3,5,6,7,8,9,10,11,14] 0 0)
noncomputable def c548 : Cert := (.leaf [1,0,17] [3,5,6,7,8,9,10,11,14] 1 0)
noncomputable def c549 : Cert := (.split 4 17 c414 c14)
noncomputable def c550 : Cert := (.split 4 0 c406 (.split 4 1 c407 (.split 4 2 c408 (.split 4 6 (.leaf [1,0,2,4,6,8,10] [3,5,7,15,9,11,14] 0 0) (.split 4 7 c536 (.split 4 8 (.leaf [1,0,2,4,8,10] [3,5,6,7,15,9,11,14] 0 0) (.split 4 9 c537 (.split 4 10 c411 (.split 4 11 c328 (.split 4 12 c412 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 c538 (.split 4 16 (.leaf [1,0,2,4,16,12] [3,5,6,7,8,9,10,11,14] 0 0) c549))))))))))))))
noncomputable def c551 : Cert := (.split 5 0 c415 (.split 5 1 c8 (.split 5 2 c416 (.split 5 3 c335 (.split 5 4 c418 (.split 5 8 (.leaf [1,0,2,4,5,8,10] [3,6,7,15,9,11,14] 0 0) (.split 5 9 (.leaf [1,0,7,8,10] [3,5,9,11,14] 0 0) (.split 5 10 c421 (.split 5 11 (.leaf [1,0,7,8,9,10] [3,5,11,14] 0 0) (.split 5 12 c422 (.split 5 13 c423 (.split 5 14 c541 (.split 5 15 (.leaf [1,0,7,8,10] [3,5,15,9,11,14] 0 0) (.split 5 16 (.leaf [1,0,2,4,5,16,12] [3,6,7,8,9,10,11,14] 0 0) c424))))))))))))))
noncomputable def c552 : Cert := (.split 15 0 c428 (.split 15 1 c429 (.split 15 2 c430 (.split 15 3 c350 (.split 15 4 c431 (.split 15 5 c432 (.split 15 6 c353 (.split 15 7 c433 (.split 15 10 c434 (.split 15 11 (.leaf [1,0,9,10] [3,5,6,7,15,11,14] 0 0) (.split 15 12 c435 (.split 15 13 c436 (.split 15 14 c359 (.split 15 16 (.leaf [1,0,2,4,5,7,15,16,12] [3,6,8,9,10,11,14] 0 0) c437))))))))))))))
noncomputable def c553 : Cert := (.split 7 0 c443 (.split 7 1 c444 (.split 7 2 c543 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10] [3,5,6,7,9,11,14] 0 0) (.split 7 10 c450 (.split 7 11 (.leaf [1,0,15,8,9,10] [3,5,6,7,11,14] 0 0) (.split 7 12 c451 (.split 7 13 c452 (.split 7 14 c544 (.split 7 16 (.leaf [1,0,2,4,5,7,16,12] [3,6,8,9,10,11,14] 0 0) c453))))))))))))))
noncomputable def c554 : Cert := (.split 0 1 c440 (.split 0 3 c534 (.split 0 6 (.leaf [1,0,6,8,10] [3,5,7,15,9,11,14] 0 0) (.split 0 8 (.leaf [1,0,8,10] [3,5,6,7,15,9,11,14] 0 0) (.split 0 10 (.leaf [1,0,10] [3,5,6,7,8,9,11,14] 0 0) (.split 0 11 c535 (.split 0 12 c547 (.split 0 13 c441 (.split 0 14 (.leaf [1,13,2,4,5,7,15,9,10] [3,6,8,12,17,0,14] 0 0) (.split 0 16 (.leaf [1,0,16,12] [3,5,6,7,8,9,10,11,14] 0 0) (.split 0 17 c548 (.split 0 5 c550 (.split 0 7 c551 (.split 0 9 c552 (.split 0 15 c553 c16)))))))))))))))
noncomputable def c555 : Cert := (.split 11 0 c301 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 c310 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 2 c546 (.split 11 14 c554 c9)))))))))))))))
noncomputable def c556 : Cert := (.split 4 0 c198 (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6,8,9,10] [3,5,7,15,13,2,14] 0 0) (.split 4 7 c487 (.split 4 8 (.leaf [1,0,4,8,9,10] [3,5,6,7,15,13,2,14] 0 0) c489))))))
noncomputable def c557 : Cert := (.split 5 0 c491 (.split 5 1 c7 (.split 5 2 c540 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 (.leaf [1,0,4,5,8,9,10] [3,6,7,15,13,2,14] 0 0) (.split 5 9 c492 (.split 5 10 c493 (.split 5 11 c22 (.split 5 12 c210 (.split 5 13 (.leaf [1,0,7,8,9,10] [3,5,13,2,4] 0 0) (.split 5 14 c541 (.split 5 15 (.leaf [1,0,7,8,9,10] [3,5,15,13,2,4] 0 0) c212)))))))))))))
noncomputable def c558 : Cert := (.split 17 2 (.leaf [1,0,4,5,7,15,9,10] [3,6,8,12,17,2,14] 0 0) (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,12,17,13] 0 3) (.split 17 14 (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,12,17,14] 0 0) (.split 17 15 c226 (.split 17 16 (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,12,17,16] 0 3) c3)))))))))))))))
noncomputable def c559 : Cert := (.split 7 0 c496 (.split 7 1 c230 (.split 7 2 c543 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10] [3,5,6,7,9,11,13,2,4] 0 0) (.split 7 10 c497 (.split 7 11 c234 (.split 7 12 c235 (.split 7 13 (.leaf [1,0,15,8,9,10] [3,5,6,7,13,2,4] 0 0) (.split 7 14 c544 c237)))))))))))))
noncomputable def c560 : Cert := (.split 0 1 c189 (.split 0 3 c481 (.split 0 6 (.leaf [1,0,6,8,9,10] [3,5,7,15,13,2,4] 0 0) (.split 0 8 (.leaf [1,0,8,9,10] [3,5,6,7,15,13,2,4] 0 0) (.split 0 9 c483 (.split 0 10 c484 (.split 0 11 c194 (.split 0 12 c195 (.split 0 14 c485 (.split 0 16 c196 (.split 0 17 c197 (.split 0 5 c556 (.split 0 7 c557 (.split 0 13 c558 (.split 0 15 c559 c16)))))))))))))))
noncomputable def c561 : Cert := (.split 15 0 c216 (.split 15 1 c217 (.split 15 2 c478 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 (.split 15 10 c479 (.split 15 11 c219 (.split 15 12 c220 (.split 15 14 c480 (.split 15 16 c222 (.split 15 17 c223 (.split 15 13 c560 c19)))))))))))))))
noncomputable def c562 : Cert := (.split 9 0 c472 (.split 9 1 c80 (.split 9 2 c473 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c474 (.split 9 14 c475 (.split 9 15 c372 (.split 9 16 c476 (.split 9 17 c477 (.split 9 13 c561 c24)))))))))))))))
noncomputable def c563 : Cert := (.split 1 2 c464 (.split 1 4 (.leaf [1,4,5,7,15,9,10] [3,6,8,12,17,0,2,14] 0 0) (.split 1 5 (.leaf [1,5,7,15,9,10] [3,6,8,12,17,0,2,4] 0 0) (.split 1 6 (.leaf [1,6,8,10] [3,5,7,15,9,11,12,17,0,2,4] 0 0) (.split 1 7 (.leaf [1,7,15,9,10] [3,5,6,8,12,17,0,2,4] 0 0) (.split 1 8 (.leaf [1,8,10] [3,5,6,7,15,9,11,12,17,0,2,4] 0 0) (.split 1 9 (.leaf [1,9,10] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 10 c467 (.split 1 11 c173 (.split 1 12 c468 (.split 1 14 c469 (.split 1 15 (.leaf [1,15,9,10] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 16 (.leaf [1,16,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 17 c471 (.split 1 3 c562 c247)))))))))))))))
noncomputable def c564 : Cert := (.split 11 0 c461 (.split 11 2 c462 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 14 c463 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 13 c563 c9)))))))))))))))
noncomputable def c565 : Cert := (.split 2 0 (.leaf [1,13,14,4,5,7,15,9,10] [3,6,8,12,17,0,2] 0 5) (.split 2 1 c504 (.split 2 3 (.leaf [1,13,14,4,5,7,15,9,10] [3,6,8,12,17,0,2] 0 0) (.split 2 5 (.leaf [1,13,2,5,7,15,9,10] [3,6,8,12,17,0,4] 0 0) (.split 2 6 (.leaf [1,13,2,6,8,10] [3,5,7,15,9,11,12,17,0,4] 0 0) (.split 2 7 (.leaf [1,13,2,7,15,9,10] [3,5,6,8,12,17,0,4] 0 0) (.split 2 8 (.leaf [1,13,2,8,10] [3,5,6,7,15,9,11,12,17,0,4] 0 0) (.split 2 9 (.leaf [1,13,2,9,10] [3,5,6,7,8,12,17,0,4] 0 0) (.split 2 10 c507 (.split 2 11 c395 (.split 2 12 (.leaf [1,13,14,4,5,7,15,9,10] [3,6,8,12,17,0,2] 0 3) (.split 2 13 c508 (.split 2 15 (.leaf [1,13,2,15,9,10] [3,5,6,7,8,12,17,0,4] 0 0) (.split 2 16 (.leaf [1,13,2,16,11] [3,5,6,7,8,12,17,0,4] 0 0) (.split 2 17 (.leaf [1,13,14,4,5,7,15,9,10] [3,6,8,12,17,0,2] 0 4) c282)))))))))))))))
noncomputable def c566 : Cert := (.split 12 0 c514 (.split 12 2 c515 (.split 12 3 c516 (.split 12 4 c517 (.split 12 5 c518 (.split 12 6 c519 (.split 12 7 c520 (.split 12 8 c521 (.split 12 9 c522 (.split 12 10 c523 (.split 12 11 c524 (.split 12 13 (.leaf [1,0,4,5,7,15,9,10] [3,6,8,12,13,2,14] 0 0) c525))))))))))))
noncomputable def c567 : Cert := (.split 13 1 c296 (.split 13 4 (.leaf [1,13,4,5,7,15,9,10] [3,6,8,12,17,0,2,14] 0 0) (.split 13 5 (.leaf [1,13,5,7,15,9,10] [3,6,8,12,17,0,2,4] 0 0) (.split 13 6 (.leaf [1,13,6,8,10] [3,5,7,15,9,11,12,17,0,2,4] 0 0) (.split 13 7 (.leaf [1,13,7,15,9,10] [3,5,6,8,12,17,0,2,4] 0 0) (.split 13 8 (.leaf [1,13,8,10] [3,5,6,7,15,9,11,12,17,0,2,4] 0 0) (.split 13 9 (.leaf [1,13,9,10] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 10 c299 (.split 13 11 c300 (.split 13 15 (.leaf [1,13,15,9,10] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 16 (.leaf [1,13,16,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 3 c555 (.split 13 12 c564 (.split 13 14 c565 (.split 13 17 c566 c527)))))))))))))))
noncomputable def c568 : Cert := (.leaf [1,0,4,5,7,15,9,10] [3,6,8,16,11,2,14] 0 0)
noncomputable def c569 : Cert := (.leaf [1,0,4,5,7,15,9,10] [3,6,8,16,11,13,2,14] 0 0)
noncomputable def c570 : Cert := (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,16,11,14] 0 0)
noncomputable def c571 : Cert := (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,16,11] 0 3)
noncomputable def c572 : Cert := (.split 11 0 c301 (.split 11 2 c568 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 c569 (.split 11 14 c570 (.split 11 15 c311 (.split 11 16 c571 c511))))))))))))))
noncomputable def c573 : Cert := (.split 8 0 c288 (.split 8 2 (.leaf [1,0,4,5,7,15,9,10] [3,6,8,2,14] 0 0) (.split 8 3 c289 (.split 8 4 c290 (.split 8 5 c291 (.split 8 6 c292 (.split 8 7 c293 (.split 8 13 (.leaf [1,0,4,5,7,15,9,10] [3,6,8,13,2,14] 0 0) (.split 8 14 (.leaf [1,0,2,4,5,7,15,9,10] [3,6,8,14] 0 0) (.split 8 15 c294 (.split 8 17 c295 (.split 8 1 c528 (.split 8 11 c533 (.split 8 12 c567 (.split 8 16 c572 c244)))))))))))))))
noncomputable def c574 : Cert := (.leaf [1,13,11] [3,5,6,7,8,9,10,12,17,0,2,4] 0 0)
noncomputable def c575 : Cert := (.leaf [1,0,10,12] [3,5,6,7,8,9,11,2,4] 0 0)
noncomputable def c576 : Cert := (.leaf [1,0,4,10,12] [3,5,6,7,8,9,11,2,14] 0 0)
noncomputable def c577 : Cert := (.leaf [1,13,2,4,11] [3,5,6,7,8,9,10,12,17,0] 0 1)
noncomputable def c578 : Cert := (.split 4 0 c323 (.split 4 1 c324 (.split 4 2 c12 (.split 4 6 c325 (.split 4 7 (.leaf [1,13,2,4,7,15,9,11] [3,5,6,8,10,12,17,0] 0 1) (.split 4 8 c326 (.split 4 9 (.leaf [1,13,2,4,9,11] [3,5,6,7,8,10,12,17,0] 0 1) (.split 4 10 c576 (.split 4 11 c577 (.split 4 12 c329 (.split 4 13 c330 (.split 4 14 c13 (.split 4 15 (.leaf [1,13,2,4,15,9,11] [3,5,6,7,8,10,12,17,0] 0 1) c331)))))))))))))
noncomputable def c579 : Cert := (.leaf [1,0,4,5,10,12] [3,6,7,8,9,11,2,14] 0 0)
noncomputable def c580 : Cert := (.split 5 0 c334 (.split 5 1 c6 (.split 5 2 c207 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 c337 (.split 5 9 c338 (.split 5 10 c579 c345))))))))
noncomputable def c581 : Cert := (.split 15 0 c347 (.split 15 1 c348 (.split 15 2 c153 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 (.split 15 10 (.leaf [1,0,4,5,7,15,10,12] [3,6,8,9,11,2,14] 0 0) (.split 15 11 (.leaf [1,0,9,10,12] [3,5,6,7,15,11,2,4] 0 0) (.split 15 12 c357 (.split 15 13 c358 (.split 15 14 c159 c360)))))))))))))
noncomputable def c582 : Cert := (.leaf [1,0,4,5,7,10,12] [3,6,8,9,11,2,14] 0 0)
noncomputable def c583 : Cert := (.split 7 0 c375 (.split 7 1 c376 (.split 7 2 c231 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 c381 (.split 7 10 c582 c388)))))))))
noncomputable def c584 : Cert := (.split 0 1 c314 (.split 0 3 (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,12,17,0] 0 0) (.split 0 6 c315 (.split 0 8 c316 (.split 0 10 c575 (.split 0 12 c318 (.split 0 13 c319 (.split 0 14 c320 (.split 0 16 c321 (.split 0 17 c322 (.split 0 5 c578 (.split 0 7 c580 (.split 0 9 c581 (.split 0 11 c374 (.split 0 15 c583 c16)))))))))))))))
noncomputable def c585 : Cert := (.leaf [1,13,2,5,7,15,9,11] [3,6,8,10,12,17,0,4] 0 0)
noncomputable def c586 : Cert := (.leaf [1,13,2,7,15,9,11] [3,5,6,8,10,12,17,0,4] 0 0)
noncomputable def c587 : Cert := (.leaf [1,13,2,9,11] [3,5,6,7,8,10,12,17,0,4] 0 0)
noncomputable def c588 : Cert := (.leaf [1,0,2,10,12] [3,5,6,7,8,9,11,14] 0 0)
noncomputable def c589 : Cert := (.leaf [1,13,2,11] [3,5,6,7,8,9,10,12,17,0,4] 0 0)
noncomputable def c590 : Cert := (.leaf [1,13,2,15,9,11] [3,5,6,7,8,10,12,17,0,4] 0 0)
noncomputable def c591 : Cert := (.split 5 0 c415 (.split 5 1 c8 (.split 5 2 c416 (.split 5 3 c417 (.split 5 4 c418 (.split 5 8 c419 (.split 5 9 c420 (.split 5 10 c254 c426))))))))
noncomputable def c592 : Cert := (.split 15 0 c428 (.split 15 1 c429 (.split 15 2 c430 (.split 15 3 c257 (.split 15 4 c431 (.split 15 5 c432 (.split 15 6 c258 (.split 15 7 c433 (.split 15 10 c259 (.split 15 11 c260 (.split 15 12 c435 (.split 15 13 c436 (.split 15 14 c261 c438)))))))))))))
noncomputable def c593 : Cert := (.split 0 1 c440 (.split 0 3 c264 (.split 0 5 c13 (.split 0 6 c265 (.split 0 7 c266 (.split 0 8 c267 (.split 0 9 c268 (.split 0 10 c269 (.split 0 11 c270 (.split 0 12 c271 (.split 0 13 c441 (.split 0 14 (.leaf [1,13,2,4,5,7,15,9,11] [3,6,8,10,12,17,0,14] 0 0) c274))))))))))))
noncomputable def c594 : Cert := (.split 7 0 c443 (.split 7 1 c444 (.split 7 2 c445 (.split 7 3 c446 (.split 7 4 c378 (.split 7 5 c447 (.split 7 6 c448 (.split 7 9 c449 (.split 7 10 c277 c455)))))))))
noncomputable def c595 : Cert := (.split 4 0 c406 (.split 4 1 c407 (.split 4 2 c408 (.split 4 6 c409 (.split 4 8 c410 (.split 4 10 c118 (.split 4 11 c253 (.split 4 12 c412 (.split 4 13 c413 (.split 4 16 c119 (.split 4 17 c414 (.split 4 7 c591 (.split 4 9 c592 (.split 4 14 c593 (.split 4 15 c594 c14)))))))))))))))
noncomputable def c596 : Cert := (.split 9 0 c400 (.split 9 1 c81 (.split 9 2 c401 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c402 (.split 9 13 c176 (.split 9 15 c403 (.split 9 16 c404 (.split 9 17 c405 (.split 9 14 c595 c24)))))))))))))))
noncomputable def c597 : Cert := (.split 2 0 c391 (.split 2 1 c392 (.split 2 5 c585 (.split 2 6 c393 (.split 2 7 c586 (.split 2 8 c394 (.split 2 9 c587 (.split 2 10 c588 (.split 2 11 c589 (.split 2 12 c396 (.split 2 13 c397 (.split 2 15 c590 (.split 2 16 c398 (.split 2 17 c399 (.split 2 3 c596 c282)))))))))))))))
noncomputable def c598 : Cert := (.split 11 0 c301 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 c310 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 2 c584 (.split 11 14 c597 c9)))))))))))))))
noncomputable def c599 : Cert := (.split 11 0 c301 (.split 11 2 (.leaf [1,13,10,12] [3,5,6,7,8,9,11,2,4] 0 0) (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13] 0 6) (.split 11 14 (.leaf [1,13,10,12] [3,5,6,7,8,9,11,14] 0 0) c512))))))))))))
noncomputable def c600 : Cert := (.leaf [1,11] [3,5,6,7,8,9,10,12,17,0,2,4] 0 0)
noncomputable def c601 : Cert := (.leaf [1,16,11] [3,5,6,7,8,9,10,12,17,0,2,4] 0 0)
noncomputable def c602 : Cert := (.split 4 0 c198 (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 c486 (.split 4 7 c487 (.split 4 8 c200 (.split 4 9 (.leaf [1,0,4,9,10,11] [3,5,6,7,15,13,2,14] 0 0) (.split 4 10 c112 c488))))))))
noncomputable def c603 : Cert := (.split 5 0 c491 (.split 5 1 c7 (.split 5 2 c207 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 c208 (.split 5 9 c18 c214)))))))
noncomputable def c604 : Cert := (.split 17 2 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,12,17,2,14] 0 0) (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,12,17,13] 0 4) (.split 17 14 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,12,17,14] 0 0) (.split 17 15 c226 (.split 17 16 (.leaf [1,0,2,4,5,7,15,9,11] [3,6,8,10,12,17,16] 0 4) c3)))))))))))))))
noncomputable def c605 : Cert := (.split 7 0 c496 (.split 7 1 c230 (.split 7 2 c231 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 c239)))))))
noncomputable def c606 : Cert := (.split 0 1 c189 (.split 0 3 c481 (.split 0 6 c482 (.split 0 8 c192 (.split 0 9 c221 (.split 0 10 c193 (.split 0 11 c194 (.split 0 12 c195 (.split 0 14 c485 (.split 0 16 c196 (.split 0 17 c197 (.split 0 5 c602 (.split 0 7 c603 (.split 0 13 c604 (.split 0 15 c605 c16)))))))))))))))
noncomputable def c607 : Cert := (.split 15 0 c216 (.split 15 1 c217 (.split 15 2 c478 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 (.split 15 10 c218 (.split 15 11 c219 (.split 15 12 c220 (.split 15 14 c480 (.split 15 16 c222 (.split 15 17 c223 (.split 15 13 c606 c19)))))))))))))))
noncomputable def c608 : Cert := (.split 9 0 c472 (.split 9 1 c80 (.split 9 2 c473 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c474 (.split 9 14 c475 (.split 9 15 c372 (.split 9 16 c476 (.split 9 17 c477 (.split 9 13 c607 c24)))))))))))))))
noncomputable def c609 : Cert := (.split 1 2 c464 (.split 1 4 (.leaf [1,4,5,7,15,9,11] [3,6,8,10,12,17,0,2,14] 0 0) (.split 1 5 (.leaf [1,5,7,15,9,11] [3,6,8,10,12,17,0,2,4] 0 0) (.split 1 6 c465 (.split 1 7 (.leaf [1,7,15,9,11] [3,5,6,8,10,12,17,0,2,4] 0 0) (.split 1 8 c466 (.split 1 9 (.leaf [1,9,11] [3,5,6,7,8,10,12,17,0,2,4] 0 0) (.split 1 10 (.leaf [1,10,12] [3,5,6,7,8,9,11,13,0,2,4] 0 0) (.split 1 11 c600 (.split 1 12 c468 (.split 1 14 c469 (.split 1 15 (.leaf [1,15,9,11] [3,5,6,7,8,10,12,17,0,2,4] 0 0) (.split 1 16 c601 (.split 1 17 c471 (.split 1 3 c608 c247)))))))))))))))
noncomputable def c610 : Cert := (.split 11 0 c461 (.split 11 2 c462 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 14 c463 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 13 c609 c9)))))))))))))))
noncomputable def c611 : Cert := (.split 2 0 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,12,17,0,2] 0 6) (.split 2 1 c504 (.split 2 3 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,12,17,0,2] 0 0) (.split 2 5 c585 (.split 2 6 c505 (.split 2 7 c586 (.split 2 8 c506 (.split 2 9 c587 (.split 2 10 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,12,17,0,2] 0 3) (.split 2 11 c589 (.split 2 12 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,12,17,0,2] 0 4) (.split 2 13 c508 (.split 2 15 c590 (.split 2 16 (.leaf [1,13,2,16,11] [3,5,6,7,8,9,10,12,17,0,4] 0 0) (.split 2 17 (.leaf [1,13,14,4,5,7,15,9,11] [3,6,8,10,12,17,0,2] 0 5) c282)))))))))))))))
noncomputable def c612 : Cert := (.split 12 0 c514 (.split 12 2 c515 (.split 12 3 c516 (.split 12 4 c517 (.split 12 5 c518 (.split 12 6 c519 (.split 12 7 c520 (.split 12 8 c521 (.split 12 9 c522 (.split 12 10 c523 (.split 12 11 c524 (.split 12 13 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,12,13,2,14] 0 0) c525))))))))))))
noncomputable def c613 : Cert := (.split 13 1 c296 (.split 13 4 (.leaf [1,13,4,5,7,15,9,11] [3,6,8,10,12,17,0,2,14] 0 0) (.split 13 5 (.leaf [1,13,5,7,15,9,11] [3,6,8,10,12,17,0,2,4] 0 0) (.split 13 6 c297 (.split 13 7 (.leaf [1,13,7,15,9,11] [3,5,6,8,10,12,17,0,2,4] 0 0) (.split 13 8 c298 (.split 13 9 (.leaf [1,13,9,11] [3,5,6,7,8,10,12,17,0,2,4] 0 0) (.split 13 11 c574 (.split 13 15 (.leaf [1,13,15,9,11] [3,5,6,7,8,10,12,17,0,2,4] 0 0) (.split 13 16 (.leaf [1,13,16,11] [3,5,6,7,8,9,10,12,17,0,2,4] 0 0) (.split 13 3 c598 (.split 13 10 c599 (.split 13 12 c610 (.split 13 14 c611 (.split 13 17 c612 c527)))))))))))))))
noncomputable def c614 : Cert := (.split 11 0 c301 (.split 11 2 (.leaf [1,0,4,5,7,15,9,10,12] [3,6,8,11,2,14] 0 0) (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 (.leaf [1,0,4,5,7,15,9,10,12] [3,6,8,11,13,2,14] 0 0) (.split 11 14 (.leaf [1,0,2,4,5,7,15,9,10,12] [3,6,8,11,14] 0 0) (.split 11 15 c311 (.split 11 16 (.leaf [1,0,2,4,5,7,15,9,10,12] [3,6,8,11,16] 0 3) c511))))))))))))))
noncomputable def c615 : Cert := (.leaf [1,13,2,4,5,7,15,9,10,11] [3,6,8,12,17,0] 0 0)
noncomputable def c616 : Cert := (.leaf [1,13,2,4,7,15,9,10,11] [3,5,6,8,12,17,0] 0 1)
noncomputable def c617 : Cert := (.leaf [1,13,2,4,9,10,11] [3,5,6,7,8,12,17,0] 0 1)
noncomputable def c618 : Cert := (.leaf [1,13,2,4,15,9,10,11] [3,5,6,7,8,12,17,0] 0 1)
noncomputable def c619 : Cert := (.split 4 0 c323 (.split 4 1 c324 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6,8,10,12] [3,5,7,15,9,11,2,14] 0 0) (.split 4 7 c616 (.split 4 8 (.leaf [1,0,4,8,10,12] [3,5,6,7,15,9,11,2,14] 0 0) (.split 4 9 c617 (.split 4 10 c576 (.split 4 11 c577 (.split 4 12 c329 (.split 4 13 c330 (.split 4 14 c13 (.split 4 15 c618 c331)))))))))))))
noncomputable def c620 : Cert := (.split 5 0 c334 (.split 5 1 c6 (.split 5 2 c11 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 (.leaf [1,0,4,5,8,10,12] [3,6,7,15,9,11,2,14] 0 0) (.split 5 9 (.leaf [1,0,7,8,10,12] [3,5,9,11,2,4] 0 0) (.split 5 10 c579 (.split 5 11 (.leaf [1,0,7,8,9,10,12] [3,5,11,2,4] 0 0) (.split 5 12 c341 (.split 5 13 c342 (.split 5 14 c43 (.split 5 15 (.leaf [1,0,7,8,10,12] [3,5,15,9,11,2,4] 0 0) c343)))))))))))))
noncomputable def c621 : Cert := (.split 7 0 c375 (.split 7 1 c376 (.split 7 2 c161 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10,12] [3,5,6,7,9,11,2,4] 0 0) (.split 7 10 c582 (.split 7 11 (.leaf [1,0,15,8,9,10,12] [3,5,6,7,11,2,4] 0 0) (.split 7 12 c384 (.split 7 13 c385 (.split 7 14 c166 c386)))))))))))))
noncomputable def c622 : Cert := (.split 0 1 c314 (.split 0 3 c615 (.split 0 6 (.leaf [1,0,6,8,10,12] [3,5,7,15,9,11,2,4] 0 0) (.split 0 8 (.leaf [1,0,8,10,12] [3,5,6,7,15,9,11,2,4] 0 0) (.split 0 10 c575 (.split 0 12 c318 (.split 0 13 c319 (.split 0 14 c320 (.split 0 16 c321 (.split 0 17 c322 (.split 0 5 c619 (.split 0 7 c620 (.split 0 9 c581 (.split 0 11 c374 (.split 0 15 c621 c16)))))))))))))))
noncomputable def c623 : Cert := (.split 13 1 (.leaf [1,13] [3,5,6,7,8,9,10,11,2,4] 0 0) (.split 13 4 (.leaf [1,13,4,5,7,15,9,10,11] [3,6,8,12,17,0,2,14] 0 0) (.split 13 5 (.leaf [1,13,5,7,15,9,10,11] [3,6,8,12,17,0,2,4] 0 0) (.split 13 6 (.leaf [1,13,6,8,10,12] [3,5,7,15,9,11,2,4] 0 0) (.split 13 7 (.leaf [1,13,7,15,9,10,11] [3,5,6,8,12,17,0,2,4] 0 0) (.split 13 8 (.leaf [1,13,8,10,12] [3,5,6,7,15,9,11,2,4] 0 0) (.split 13 9 (.leaf [1,13,9,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 10 (.leaf [1,13,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 11 c574 (.split 13 12 c462 (.split 13 14 (.leaf [1,13,14,12] [3,5,6,7,8,9,10,11,2,4] 0 0) (.split 13 15 (.leaf [1,13,15,9,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 13 16 c510 (.split 13 17 (.leaf [1,13,17] [3,5,6,7,8,9,10,11,2,4] 0 0) (.split 13 3 c622 c527)))))))))))))))
noncomputable def c624 : Cert := (.leaf [1,0,4,5,7,15,9] [3,6,8,10,11,13,2,14] 1 0)
noncomputable def c625 : Cert := (.leaf [1,13] [3,5,6,7,8,9,2,4] 0 0)
noncomputable def c626 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,13] 2 0)
noncomputable def c627 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,13] 2 1)
noncomputable def c628 : Cert := (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,13] 2 2)
noncomputable def c629 : Cert := (.leaf [1,13,10,11] [3,5,6,7,8,9,2,4] 0 0)
noncomputable def c630 : Cert := (.leaf [1,13,11] [3,5,6,7,8,9,2,4] 0 0)
noncomputable def c631 : Cert := (.split 13 16 (.leaf [1,13,16,11] [3,5,6,7,8,9,2,4] 0 0) (.split 13 17 (.leaf [1,13,17] [3,5,6,7,8,9,2,4] 0 0) c527))
noncomputable def c632 : Cert := (.split 13 1 c625 (.split 13 3 c626 (.split 13 4 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13,4] 0 0) (.split 13 5 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13] 0 1) (.split 13 6 c627 (.split 13 7 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13] 0 3) (.split 13 8 c628 (.split 13 9 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13] 0 5) (.split 13 10 c629 (.split 13 11 c630 (.split 13 12 c473 (.split 13 14 (.leaf [1,13,14,12] [3,5,6,7,8,9,2,4] 0 0) (.split 13 15 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,11,13,15] 0 4) c631)))))))))))))
noncomputable def c633 : Cert := (.split 4 0 c198 (.split 4 1 c27 (.split 4 2 c12 (.split 4 6 c108 (.split 4 7 c199 (.split 4 8 c110 c204))))))
noncomputable def c634 : Cert := (.split 5 0 c206 (.split 5 1 c7 (.split 5 2 c11 (.split 5 3 c335 (.split 5 4 c336 (.split 5 8 c124 (.split 5 9 (.leaf [1,0,7,8,10,11] [3,5,9,13,2,4] 0 0) (.split 5 10 c209 (.split 5 11 c22 (.split 5 12 c210 (.split 5 13 c26 (.split 5 14 c43 (.split 5 15 (.leaf [1,0,7,8,10,11] [3,5,15,9,13,2,4] 0 0) c212)))))))))))))
noncomputable def c635 : Cert := (.split 15 0 c216 (.split 15 1 c217 (.split 15 2 c153 (.split 15 3 c350 (.split 15 4 c351 (.split 15 5 c352 (.split 15 6 c353 (.split 15 7 c354 c224))))))))
noncomputable def c636 : Cert := (.split 17 2 (.leaf [1,0,4,5,7,15,9,10,11] [3,6,8,12,17,2,14] 0 0) (.split 17 3 c30 (.split 17 4 c31 (.split 17 5 c32 (.split 17 6 c33 (.split 17 7 c34 (.split 17 8 c35 (.split 17 9 c36 (.split 17 10 c37 (.split 17 11 c38 (.split 17 12 c39 (.split 17 13 (.leaf [1,0,4,5,7,15,9,10,11] [3,6,8,12,17,13,2,14] 0 0) (.split 17 14 (.leaf [1,0,2,4,5,7,15,9,10,11] [3,6,8,12,17,14] 0 0) (.split 17 15 c226 (.split 17 16 (.leaf [1,0,2,4,5,7,15,9,10,11] [3,6,8,12,17,16] 0 3) c3)))))))))))))))
noncomputable def c637 : Cert := (.split 7 0 c229 (.split 7 1 c230 (.split 7 2 c161 (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10,11] [3,5,6,7,9,13,2,4] 0 0) (.split 7 10 c233 (.split 7 11 c234 (.split 7 12 c235 (.split 7 13 (.leaf [1,0,15,8,9,10,11] [3,5,6,7,13,2,4] 0 0) (.split 7 14 c166 c237)))))))))))))
noncomputable def c638 : Cert := (.split 0 1 c189 (.split 0 3 c190 (.split 0 6 (.leaf [1,0,6,8,10,11] [3,5,7,15,9,13,2,4] 0 0) (.split 0 8 (.leaf [1,0,8,10,11] [3,5,6,7,15,9,13,2,4] 0 0) (.split 0 10 c193 (.split 0 11 c194 (.split 0 12 c195 (.split 0 14 c485 (.split 0 16 c196 (.split 0 17 c197 (.split 0 5 c633 (.split 0 7 c634 (.split 0 9 c635 (.split 0 13 c636 (.split 0 15 c637 c16)))))))))))))))
noncomputable def c639 : Cert := (.leaf [1,0,6,8,10,11] [3,5,7,15,9,14] 0 0)
noncomputable def c640 : Cert := (.leaf [1,0,8,10,11] [3,5,6,7,15,9,14] 0 0)
noncomputable def c641 : Cert := (.leaf [1,0,10,11] [3,5,6,7,8,9,14] 0 0)
noncomputable def c642 : Cert := (.split 0 17 c197 c16)
noncomputable def c643 : Cert := (.split 0 16 c273 c642)
noncomputable def c644 : Cert := (.split 0 1 c189 (.split 0 3 c615 (.split 0 5 (.leaf [1,0,5,7,15,9,14,12] [3,6,8,10,11,13,2,4] 0 0) (.split 0 6 c639 (.split 0 7 (.leaf [1,0,7,15,9,14,12] [3,5,6,8,10,11,13,2,4] 0 0) (.split 0 8 c640 (.split 0 9 (.leaf [1,0,9,14,12] [3,5,6,7,8,10,11,13,2,4] 0 0) (.split 0 10 c641 (.split 0 11 c371 (.split 0 12 c195 (.split 0 13 c272 (.split 0 14 c485 (.split 0 15 (.leaf [1,0,15,9,14,12] [3,5,6,7,8,10,11,13,2,4] 0 0) c643)))))))))))))
noncomputable def c645 : Cert := (.split 9 0 c624 (.split 9 1 c80 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c474 (.split 9 15 c372 (.split 9 16 c476 (.split 9 17 c477 (.split 9 2 c632 (.split 9 13 c638 (.split 9 14 c644 c24)))))))))))))))
noncomputable def c646 : Cert := (.split 1 2 c464 (.split 1 4 (.leaf [1,4,5,7,15,9,10,11] [3,6,8,12,17,0,2,14] 0 0) (.split 1 5 (.leaf [1,5,7,15,9,10,11] [3,6,8,12,17,0,2,4] 0 0) (.split 1 6 (.leaf [1,6,8,10,12] [3,5,7,15,9,11,13,0,2,4] 0 0) (.split 1 7 (.leaf [1,7,15,9,10,11] [3,5,6,8,12,17,0,2,4] 0 0) (.split 1 8 (.leaf [1,8,10,12] [3,5,6,7,15,9,11,13,0,2,4] 0 0) (.split 1 9 (.leaf [1,9,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 10 (.leaf [1,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 11 c600 (.split 1 12 c468 (.split 1 14 c469 (.split 1 15 (.leaf [1,15,9,10,11] [3,5,6,7,8,12,17,0,2,4] 0 0) (.split 1 16 c601 (.split 1 17 c471 (.split 1 3 c645 c247)))))))))))))))
noncomputable def c647 : Cert := (.split 4 0 c406 (.split 4 1 c407 (.split 4 2 c408 (.split 4 6 c116 (.split 4 7 c616 (.split 4 8 c117 (.split 4 9 c617 (.split 4 10 c118 (.split 4 11 c253 (.split 4 12 c412 (.split 4 13 c28 (.split 4 14 c13 (.split 4 15 c618 (.split 4 16 c119 c549))))))))))))))
noncomputable def c648 : Cert := (.split 5 0 c415 (.split 5 1 c8 (.split 5 2 c416 (.split 5 3 c335 (.split 5 4 c418 (.split 5 8 c125 (.split 5 9 (.leaf [1,0,7,8,10,11] [3,5,9,14] 0 0) (.split 5 10 c254 (.split 5 11 c23 (.split 5 12 c422 (.split 5 13 c423 (.split 5 14 c43 (.split 5 15 (.leaf [1,0,7,8,10,11] [3,5,15,9,14] 0 0) c425)))))))))))))
noncomputable def c649 : Cert := (.split 15 0 c428 (.split 15 1 c429 (.split 15 2 c430 (.split 15 3 c350 (.split 15 4 c431 (.split 15 5 c432 (.split 15 6 c353 (.split 15 7 c433 (.split 15 10 c259 (.split 15 11 c260 (.split 15 12 c435 (.split 15 13 c436 (.split 15 14 c159 c438)))))))))))))
noncomputable def c650 : Cert := (.split 7 0 c443 (.split 7 1 c444 (.split 7 2 (.leaf [1,0,15,8,9,10,11] [3,5,6,7,2] 0 0) (.split 7 3 c377 (.split 7 4 c378 (.split 7 5 c379 (.split 7 6 c380 (.split 7 9 (.leaf [1,0,15,8,10,11] [3,5,6,7,9,14] 0 0) (.split 7 10 c277 (.split 7 11 c278 (.split 7 12 c451 (.split 7 13 c452 (.split 7 14 c166 c454)))))))))))))
noncomputable def c651 : Cert := (.split 0 1 c440 (.split 0 3 c615 (.split 0 6 c639 (.split 0 8 c640 (.split 0 10 c641 (.split 0 11 c371 (.split 0 12 c547 (.split 0 13 c441 (.split 0 14 (.leaf [1,13,2,4,5,7,15,9,10,11] [3,6,8,12,17,0,14] 0 0) (.split 0 16 c273 (.split 0 17 c548 (.split 0 5 c647 (.split 0 7 c648 (.split 0 9 c649 (.split 0 15 c650 c16)))))))))))))))
noncomputable def c652 : Cert := (.split 9 0 c400 (.split 9 1 c81 (.split 9 2 c401 (.split 9 3 c364 (.split 9 4 c365 (.split 9 5 c366 (.split 9 6 c367 (.split 9 7 c368 (.split 9 8 c369 (.split 9 12 c402 (.split 9 13 c176 (.split 9 15 c403 (.split 9 16 c404 (.split 9 17 c405 (.split 9 14 c651 c24)))))))))))))))
noncomputable def c653 : Cert := (.split 2 0 c391 (.split 2 1 c392 (.split 2 5 (.leaf [1,13,2,5,7,15,9,10,11] [3,6,8,12,17,0,4] 0 0) (.split 2 6 (.leaf [1,0,2,6,8,10,12] [3,5,7,15,9,11,14] 0 0) (.split 2 7 (.leaf [1,13,2,7,15,9,10,11] [3,5,6,8,12,17,0,4] 0 0) (.split 2 8 (.leaf [1,0,2,8,10,12] [3,5,6,7,15,9,11,14] 0 0) (.split 2 9 (.leaf [1,13,2,9,10,11] [3,5,6,7,8,12,17,0,4] 0 0) (.split 2 10 c588 (.split 2 11 c589 (.split 2 12 c396 (.split 2 13 c397 (.split 2 15 (.leaf [1,13,2,15,9,10,11] [3,5,6,7,8,12,17,0,4] 0 0) (.split 2 16 c398 (.split 2 17 c399 (.split 2 3 c652 c282)))))))))))))))
noncomputable def c654 : Cert := (.split 11 0 c301 (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 15 c311 (.split 11 16 c312 (.split 11 17 c313 (.split 11 2 c623 (.split 11 13 c646 (.split 11 14 c653 c9)))))))))))))))
noncomputable def c655 : Cert := (.split 11 0 c301 (.split 11 2 (.leaf [1,0,4,5,7,15,9,10,12] [3,6,8,16,11,2,14] 0 0) (.split 11 3 c302 (.split 11 4 c303 (.split 11 5 c304 (.split 11 6 c305 (.split 11 7 c306 (.split 11 8 c307 (.split 11 9 c308 (.split 11 10 c309 (.split 11 13 (.leaf [1,0,4,5,7,15,9,10,12] [3,6,8,16,11,13,2,14] 0 0) (.split 11 14 (.leaf [1,0,2,4,5,7,15,9,10,12] [3,6,8,16,11,14] 0 0) (.split 11 15 c311 (.split 11 16 (.leaf [1,0,2,4,5,7,15,9,10,12] [3,6,8,16,11] 0 3) c511))))))))))))))
noncomputable def c656 : Cert := (.split 8 0 c288 (.split 8 2 c178 (.split 8 3 c289 (.split 8 4 c290 (.split 8 5 c291 (.split 8 6 c292 (.split 8 7 c293 (.split 8 13 c179 (.split 8 14 c180 (.split 8 15 c294 (.split 8 17 c295 (.split 8 1 c613 (.split 8 11 c614 (.split 8 12 c654 (.split 8 16 c655 c244)))))))))))))))
noncomputable def c657 : Cert := (.dead 10)
noncomputable def c658 : Cert := (.split 10 0 (.leaf [1,13,2,14,12] [3,5,6,7,8,9,10,0,4] 0 0) (.split 10 2 c285 (.split 10 3 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 0) (.split 10 4 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,4] 0 0) (.split 10 5 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 1) (.split 10 6 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 2) (.split 10 7 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 3) (.split 10 8 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 4) (.split 10 9 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10] 0 5) (.split 10 13 c286 (.split 10 14 c287 (.split 10 15 (.leaf [1,0,2,14,12] [3,5,6,7,8,9,10,15] 0 4) (.split 10 17 (.leaf [1,13,2,14,12] [3,5,6,7,8,9,10,17,0,4] 0 0) (.split 10 1 c573 (.split 10 12 c656 c657)))))))))))))))
noncomputable def c659 : Cert := (.leaf [1,13,2,14,16,12] [3,5,6,7,8,9,10,11,0,4] 0 0)
noncomputable def c660 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 0)
noncomputable def c661 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,4] 0 0)
noncomputable def c662 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 1)
noncomputable def c663 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 2)
noncomputable def c664 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 3)
noncomputable def c665 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 4)
noncomputable def c666 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 5)
noncomputable def c667 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11] 0 6)
noncomputable def c668 : Cert := (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,15] 0 4)
noncomputable def c669 : Cert := (.leaf [1,13,2,14,16,12] [3,5,6,7,8,9,10,11,17,0,4] 0 0)
noncomputable def c670 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,0,4] 0 0)
noncomputable def c671 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6] 0 0)
noncomputable def c672 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,4] 0 0)
noncomputable def c673 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6] 0 1)
noncomputable def c674 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,12,17,0,4] 0 0)
noncomputable def c675 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,17,0,4] 0 0)
noncomputable def c676 : Cert := (.leaf [1,13,2,14,16,11] [3,0,4] 0 0)
noncomputable def c677 : Cert := (.leaf [1,0,4,5,6] [3,2,14] 0 0)
noncomputable def c678 : Cert := (.leaf [1,0,2,14,16,11] [3,4] 0 0)
noncomputable def c679 : Cert := (.leaf [1,13,2,14,16,11] [3,12,17,0,4] 0 0)
noncomputable def c680 : Cert := (.leaf [1,0,4,5,6] [3,13,2,14] 0 0)
noncomputable def c681 : Cert := (.leaf [1,13,0,2,4,5,6] [3,14] 0 0)
noncomputable def c682 : Cert := (.leaf [1,13,2,14,16,11] [3,17,0,4] 0 0)
noncomputable def c683 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,7,8,9,10,0,4] 0 0)
noncomputable def c684 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 0)
noncomputable def c685 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10,4] 0 0)
noncomputable def c686 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 1)
noncomputable def c687 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 2)
noncomputable def c688 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 3)
noncomputable def c689 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 4)
noncomputable def c690 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10] 0 5)
noncomputable def c691 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,7,8,9,10,12,17,0,4] 0 0)
noncomputable def c692 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,10,15] 0 4)
noncomputable def c693 : Cert := (.leaf [1,13,2,14,16,11] [3,5,6,7,8,9,10,17,0,4] 0 0)
noncomputable def c694 : Cert := (.split 4 0 c323 (.split 4 1 c324 (.split 4 2 c12 (.split 4 6 (.leaf [1,0,4,6] [3,5,7,8,9,10,11,2,14] 0 0) c332))))
noncomputable def c695 : Cert := (.split 5 0 c334 (.split 5 1 c6 (.split 5 2 c207 (.split 5 3 (.leaf [1,0,2,14,16,11] [3,5] 0 0) (.split 5 4 (.leaf [1,0,2,14,16,11] [3,5,4] 0 0) (.split 5 8 c337 (.split 5 9 c338 (.split 5 10 c339 (.split 5 11 c340 (.split 5 12 c341 (.split 5 13 (.leaf [1,0,4,5,13] [3,6,7,8,9,10,11,2,14] 1 0) c344)))))))))))
noncomputable def c696 : Cert := (.split 15 0 c347 (.split 15 1 c348 (.split 15 2 c349 (.split 15 3 (.leaf [1,0,2,14,16,11] [3,5,6,7,15] 0 0) (.split 15 4 (.leaf [1,0,2,14,16,11] [3,5,6,7,15,4] 0 0) (.split 15 5 (.leaf [1,0,2,14,16,11] [3,5,6,7,15] 0 1) (.split 15 6 (.leaf [1,0,2,14,16,11] [3,5,6,7,15] 0 2) (.split 15 7 (.leaf [1,0,2,14,16,11] [3,5,6,7,15] 0 3) (.split 15 10 c355 (.split 15 11 c356 (.split 15 12 c357 (.split 15 13 (.leaf [1,0,4,5,7,15,13] [3,6,8,9,10,11,2,14] 1 0) c361))))))))))))
noncomputable def c697 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9] 0 0)
noncomputable def c698 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,4] 0 0)
noncomputable def c699 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9] 0 1)
noncomputable def c700 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9] 0 2)
noncomputable def c701 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9] 0 3)
noncomputable def c702 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9] 0 4)
noncomputable def c703 : Cert := (.leaf [1,0,2,14,16,11] [3,5,6,7,8,9,15] 0 4)
noncomputable def c704 : Cert := (.split 9 0 c363 (.split 9 1 c73 (.split 9 2 c148 (.split 9 3 c697 (.split 9 4 c698 (.split 9 5 c699 (.split 9 6 c700 (.split 9 7 c701 (.split 9 8 c702 (.split 9 12 c370 (.split 9 13 c175 (.split 9 14 c371 (.split 9 15 c703 c373)))))))))))))
noncomputable def c705 : Cert := (.split 7 0 c375 (.split 7 1 c376 (.split 7 2 c231 (.split 7 3 (.leaf [1,0,2,14,16,11] [3,5,6,7] 0 0) (.split 7 4 (.leaf [1,0,2,14,16,11] [3,5,6,7,4] 0 0) (.split 7 5 (.leaf [1,0,2,14,16,11] [3,5,6,7] 0 1) (.split 7 6 (.leaf [1,0,2,14,16,11] [3,5,6,7] 0 2) (.split 7 9 c381 (.split 7 10 c382 (.split 7 11 c383 (.split 7 12 c384 (.split 7 13 (.leaf [1,0,4,5,7,13] [3,6,8,9,10,11,2,14] 1 0) c387))))))))))))
noncomputable def c706 : Cert := (.split 0 1 c314 (.split 0 3 c42 (.split 0 6 (.leaf [1,0,6] [3,5,7,8,9,10,11,2,4] 0 0) (.split 0 8 c316 (.split 0 10 c317 (.split 0 12 c318 (.split 0 13 c319 (.split 0 14 (.leaf [1,0,14,16,12] [3,5,6,7,8,9,10,11,2,4] 0 0) (.split 0 16 c321 (.split 0 17 c322 (.split 0 5 c694 (.split 0 7 c695 (.split 0 9 c696 (.split 0 11 c704 (.split 0 15 c705 c16)))))))))))))))
noncomputable def c707 : Cert := (.split 10 0 c683 (.split 10 2 c285 (.split 10 3 c684 (.split 10 4 c685 (.split 10 5 c686 (.split 10 6 c687 (.split 10 7 c688 (.split 10 8 c689 (.split 10 9 c690 (.split 10 12 c691 (.split 10 13 c286 (.split 10 14 c287 (.split 10 15 c692 (.split 10 17 c693 (.split 10 1 c706 c657)))))))))))))))
noncomputable def c708 : Cert := (.dead 3)
noncomputable def c709 : Cert := (.split 3 0 c676 (.split 3 2 c677 (.split 3 4 c678 (.split 3 7 (.leaf [1,0,4,5,6] [3,7,8,9,10,11,2,14] 0 0) (.split 3 8 (.leaf [1,0,4,5,6] [3,8,9,10,11,2,14] 0 0) (.split 3 9 (.leaf [1,0,4,5,6] [3,9,10,11,2,14] 0 0) (.split 3 10 (.leaf [1,0,4,5,6] [3,10,11,2,14] 0 0) (.split 3 11 (.leaf [1,0,4,5,6] [3,11,2,14] 0 0) (.split 3 12 c679 (.split 3 13 c680 (.split 3 14 c681 (.split 3 15 (.leaf [1,0,4,5,6] [3,15,8,9,10,11,2,14] 0 0) (.split 3 16 (.leaf [1,0,4,5,6] [3,16,11,2,14] 0 0) (.split 3 17 c682 (.split 3 1 c707 c708)))))))))))))))
noncomputable def c710 : Cert := (.split 6 0 c670 (.split 6 2 c181 (.split 6 3 c671 (.split 6 4 c672 (.split 6 5 c673 (.split 6 9 (.leaf [1,0,4,5,7,8] [3,6,9,10,11,2,14] 0 0) (.split 6 10 (.leaf [1,0,4,5,7,8] [3,6,10,11,2,14] 0 0) (.split 6 11 (.leaf [1,0,4,5,7,8] [3,6,11,2,14] 0 0) (.split 6 12 c674 (.split 6 13 c185 (.split 6 14 c186 (.split 6 15 (.leaf [1,0,4,5,7,8] [3,6,15,9,10,11,2,14] 0 0) (.split 6 16 (.leaf [1,0,4,5,7,8] [3,6,16,11,2,14] 0 0) (.split 6 17 c675 (.split 6 1 c709 c242)))))))))))))))
noncomputable def c711 : Cert := (.split 13 1 c625 (.split 13 3 c626 (.split 13 4 (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,13,4] 0 0) (.split 13 5 (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,13] 0 1) (.split 13 6 c627 (.split 13 7 (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,13] 0 3) (.split 13 8 c628 (.split 13 9 (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,13] 0 5) (.split 13 10 c629 (.split 13 11 c630 (.split 13 12 c473 (.split 13 14 (.leaf [1,13,14,16,11] [3,5,6,7,8,9,2,4] 0 0) (.split 13 15 (.leaf [1,0,2,14,16,12] [3,5,6,7,8,9,10,11,13,15] 0 4) c631)))))))))))))
noncomputable def c712 : Cert := (.leaf [1,13,2,14,16] [3,5,6,7,8,9,10,11,12,17,0,4] 0 0)
noncomputable def c713 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 0)
noncomputable def c714 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17,4] 1 0)
noncomputable def c715 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 1)
noncomputable def c716 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 2)
noncomputable def c717 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 3)
noncomputable def c718 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 4)
noncomputable def c719 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 5)
noncomputable def c720 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 6)
noncomputable def c721 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 7)
noncomputable def c722 : Cert := (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17] 1 8)
noncomputable def c723 : Cert := (.split 17 14 c2 (.split 17 15 (.leaf [1,0,2,14,16] [3,5,6,7,8,9,10,11,12,17,15] 1 4) c4))
noncomputable def c724 : Cert := (.split 17 2 c0 (.split 17 3 c713 (.split 17 4 c714 (.split 17 5 c715 (.split 17 6 c716 (.split 17 7 c717 (.split 17 8 c718 (.split 17 9 c719 (.split 17 10 c720 (.split 17 11 c721 (.split 17 12 c722 (.split 17 13 c1 c723))))))))))))
noncomputable def c725 : Cert := (.split 0 1 c189 (.split 0 3 c190 (.split 0 5 c60 (.split 0 6 c191 (.split 0 7 c62 (.split 0 8 c192 (.split 0 9 c64 (.split 0 10 c193 (.split 0 11 c66 (.split 0 12 c195 (.split 0 13 c67 (.split 0 14 (.leaf [1,0,14,16,11] [3,5,6,7,8,9,13,2,4] 0 0) (.split 0 15 c68 (.split 0 16 c196 c642))))))))))))))
noncomputable def c726 : Cert := (.leaf [1,13,2,14,16,17] [3,5,6,7,8,9,10,11,12,0,4] 0 0)
noncomputable def c727 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 0)
noncomputable def c728 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12,4] 1 0)
noncomputable def c729 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 1)
noncomputable def c730 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 2)
noncomputable def c731 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 3)
noncomputable def c732 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 4)
noncomputable def c733 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 5)
noncomputable def c734 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 6)
noncomputable def c735 : Cert := (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12] 1 7)
noncomputable def c736 : Cert := (.split 12 14 c134 (.split 12 15 (.leaf [1,0,2,14,16,17] [3,5,6,7,8,9,10,11,12,15] 1 4) c136))
noncomputable def c737 : Cert := (.split 12 0 c726 (.split 12 2 c132 (.split 12 3 c727 (.split 12 4 c728 (.split 12 5 c729 (.split 12 6 c730 (.split 12 7 c731 (.split 12 8 c732 (.split 12 9 c733 (.split 12 10 c734 (.split 12 11 c735 (.split 12 13 c133 c736))))))))))))
noncomputable def c738 : Cert := (.split 16 17 c737 c138)
noncomputable def c739 : Cert := (.split 16 1 c712 (.split 16 2 c52 (.split 16 3 c53 (.split 16 5 (.leaf [1,13,2,14,16,5,7,15,9] [3,6,8,10,11,12,17,0,4] 1 0) (.split 16 6 c54 (.split 16 7 (.leaf [1,13,2,14,16,7,15,9] [3,5,6,8,10,11,12,17,0,4] 1 0) (.split 16 8 c55 (.split 16 9 (.leaf [1,13,2,14,16,9] [3,5,6,7,8,10,11,12,17,0,4] 1 0) (.split 16 10 c56 (.split 16 13 c57 (.split 16 14 c58 (.split 16 15 (.leaf [1,13,2,14,16,15,9] [3,5,6,7,8,10,11,12,17,0,4] 1 0) (.split 16 0 c724 (.split 16 4 c725 c738))))))))))))))
noncomputable def c740 : Cert := (.split 0 1 c189 (.split 0 3 c42 (.split 0 5 (.leaf [1,0,5,7,15,9,14,16,12] [3,6,8,10,11,13,2,4] 0 0) (.split 0 6 c191 (.split 0 7 (.leaf [1,0,7,15,9,14,16,12] [3,5,6,8,10,11,13,2,4] 0 0) (.split 0 8 c192 (.split 0 9 (.leaf [1,0,9,14,16,12] [3,5,6,7,8,10,11,13,2,4] 0 0) (.split 0 10 c641 (.split 0 11 c371 (.split 0 12 c195 (.split 0 13 c272 (.split 0 14 (.leaf [1,0,14,16,12] [3,5,6,7,8,9,10,11,13,2,4] 0 0) (.split 0 15 (.leaf [1,0,15,9,14,16,12] [3,5,6,7,8,10,11,13,2,4] 0 0) c643)))))))))))))
noncomputable def c741 : Cert := (.split 9 0 c624 (.split 9 1 c80 (.split 9 3 c697 (.split 9 4 c698 (.split 9 5 c699 (.split 9 6 c700 (.split 9 7 c701 (.split 9 8 c702 (.split 9 12 c474 (.split 9 15 c703 (.split 9 16 c476 (.split 9 17 c477 (.split 9 2 c711 (.split 9 13 c739 (.split 9 14 c740 c24)))))))))))))))
noncomputable def c742 : Cert := (.split 3 0 c676 (.split 3 2 c677 (.split 3 4 c678 (.split 3 7 (.leaf [1,0,4,5,6] [3,7,8,9,10,11,13,2,14] 0 0) (.split 3 8 (.leaf [1,0,4,5,6] [3,8,9,10,11,13,2,14] 0 0) (.split 3 9 (.leaf [1,0,4,5,6] [3,9,10,11,13,2,14] 0 0) (.split 3 10 (.leaf [1,0,4,5,6] [3,10,11,13,2,14] 0 0) (.split 3 11 (.leaf [1,0,4,5,6] [3,11,13,2,14] 0 0) (.split 3 12 c679 (.split 3 13 c680 (.split 3 14 (.leaf [1,0,2,4,5,6] [3,14] 0 0) (.split 3 15 (.leaf [1,0,4,5,6] [3,15,8,9,10,11,13,2,14] 0 0) (.split 3 16 (.leaf [1,0,4,5,6] [3,16,11,13,2,14] 0 0) (.split 3 17 c682 (.split 3 1 c741 c708)))))))))))))))
noncomputable def c743 : Cert := (.split 6 0 c670 (.split 6 2 c181 (.split 6 3 c671 (.split 6 4 c672 (.split 6 5 c673 (.split 6 9 c182 (.split 6 10 c183 (.split 6 11 c184 (.split 6 12 c674 (.split 6 13 c185 (.split 6 14 c186 (.split 6 15 c187 (.split 6 16 c188 (.split 6 17 c675 (.split 6 1 c742 c242)))))))))))))))
noncomputable def c744 : Cert := (.split 1 2 (.leaf [1,2,14,16,12] [3,5,6,7,8,9,10,11,13,0,4] 0 0) (.split 1 4 c169 (.split 1 5 c170 (.split 1 6 c465 (.split 1 7 c171 (.split 1 8 c466 (.split 1 9 c172 (.split 1 10 (.leaf [1,10,16,12] [3,5,6,7,8,9,11,13,0,2,4] 0 0) (.split 1 11 c173 (.split 1 12 c468 (.split 1 14 (.leaf [1,14,16,12] [3,5,6,7,8,9,10,11,13,0,2,4] 0 0) (.split 1 15 c174 (.split 1 16 c470 (.split 1 17 c471 (.split 1 3 c743 c247)))))))))))))))
noncomputable def c745 : Cert := (.split 17 2 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,17,2] 0 0) (.split 17 3 c713 (.split 17 4 c714 (.split 17 5 c715 (.split 17 6 c716 (.split 17 7 c717 (.split 17 8 c718 (.split 17 9 c719 (.split 17 10 c720 (.split 17 11 c721 (.split 17 12 c722 (.split 17 13 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,17,13,2] 0 0) c723))))))))))))
noncomputable def c746 : Cert := (.split 0 1 c440 (.split 0 3 c42 (.split 0 5 c60 (.split 0 6 (.leaf [1,0,6] [3,5,7,8,9,10,11,14] 0 0) (.split 0 7 c62 (.split 0 8 (.leaf [1,0,8] [3,5,6,7,15,9,10,11,14] 0 0) (.split 0 9 c64 (.split 0 10 c641 (.split 0 11 c66 (.split 0 12 c547 (.split 0 13 c441 (.split 0 14 c44 (.split 0 15 c68 (.split 0 16 c273 (.split 0 17 c548 c16)))))))))))))))
noncomputable def c747 : Cert := (.split 12 0 c726 (.split 12 2 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,2] 0 0) (.split 12 3 c727 (.split 12 4 c728 (.split 12 5 c729 (.split 12 6 c730 (.split 12 7 c731 (.split 12 8 c732 (.split 12 9 c733 (.split 12 10 c734 (.split 12 11 c735 (.split 12 13 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,12,13,2] 0 0) c736))))))))))))
noncomputable def c748 : Cert := (.split 16 1 c712 (.split 16 2 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,2] 0 0) (.split 16 3 c53 (.split 16 5 (.leaf [1,13,2,14,16,5,7,15,9] [3,6,8,10,11,12,17,0,4] 3 0) (.split 16 6 c54 (.split 16 7 (.leaf [1,13,2,14,16,7,15,9] [3,5,6,8,10,11,12,17,0,4] 3 0) (.split 16 8 c55 (.split 16 9 (.leaf [1,13,2,14,16,9] [3,5,6,7,8,10,11,12,17,0,4] 3 0) (.split 16 10 c56 (.split 16 13 (.leaf [1,0,4,5,7,15,9,11] [3,6,8,10,16,13,2] 0 0) (.split 16 14 c58 (.split 16 15 (.leaf [1,13,2,14,16,15,9] [3,5,6,7,8,10,11,12,17,0,4] 3 0) (.split 16 0 c745 (.split 16 4 c746 (.split 16 17 c747 c138)))))))))))))))
noncomputable def c749 : Cert := (.split 9 0 c400 (.split 9 1 c81 (.split 9 2 c401 (.split 9 3 c697 (.split 9 4 c698 (.split 9 5 c699 (.split 9 6 c700 (.split 9 7 c701 (.split 9 8 c702 (.split 9 12 c402 (.split 9 13 c176 (.split 9 15 c403 (.split 9 16 c404 (.split 9 17 c405 (.split 9 14 c748 c24)))))))))))))))
noncomputable def c750 : Cert := (.split 3 0 c676 (.split 3 2 (.leaf [1,0,4,5,6] [3,2] 0 0) (.split 3 4 c678 (.split 3 7 (.leaf [1,13,0,2,4,5,6] [3,7,8,9,10,11,14] 0 0) (.split 3 8 (.leaf [1,13,0,2,4,5,6] [3,8,9,10,11,14] 0 0) (.split 3 9 (.leaf [1,13,0,2,4,5,6] [3,9,10,11,14] 0 0) (.split 3 10 (.leaf [1,13,0,2,4,5,6] [3,10,11,14] 0 0) (.split 3 11 (.leaf [1,13,0,2,4,5,6] [3,11,14] 0 0) (.split 3 12 c679 (.split 3 13 (.leaf [1,0,4,5,6] [3,13,2] 0 0) (.split 3 14 c681 (.split 3 15 (.leaf [1,13,0,2,4,5,6] [3,15,8,9,10,11,14] 0 0) (.split 3 16 (.leaf [1,13,0,2,4,5,6] [3,16,11,14] 0 0) (.split 3 17 c682 (.split 3 1 c749 c708)))))))))))))))
noncomputable def c751 : Cert := (.split 6 0 c670 (.split 6 2 (.leaf [1,0,4,5,7,8] [3,6,2] 0 0) (.split 6 3 c671 (.split 6 4 c672 (.split 6 5 c673 (.split 6 9 (.leaf [1,0,2,4,5,7,8] [3,6,9,10,11,14] 0 0) (.split 6 10 (.leaf [1,0,2,4,5,7,8] [3,6,10,11,14] 0 0) (.split 6 11 (.leaf [1,0,2,4,5,7,8] [3,6,11,14] 0 0) (.split 6 12 c674 (.split 6 13 (.leaf [1,0,4,5,7,8] [3,6,13,2] 0 0) (.split 6 14 c186 (.split 6 15 (.leaf [1,0,2,4,5,7,8] [3,6,15,9,10,11,14] 0 0) (.split 6 16 (.leaf [1,0,2,4,5,7,8] [3,6,16,11,14] 0 0) (.split 6 17 c675 (.split 6 1 c750 c242)))))))))))))))
noncomputable def c752 : Cert := (.split 2 0 c391 (.split 2 1 c392 (.split 2 5 c249 (.split 2 6 c393 (.split 2 7 c250 (.split 2 8 c394 (.split 2 9 c251 (.split 2 10 (.leaf [1,0,2,10,16,12] [3,5,6,7,8,9,11,14] 0 0) (.split 2 11 c395 (.split 2 12 c396 (.split 2 13 c397 (.split 2 15 c252 (.split 2 16 c398 (.split 2 17 c399 (.split 2 3 c751 c282)))))))))))))))
noncomputable def c753 : Cert := (.split 0 1 (.leaf [1,13,0] [3,5,6,7,8,9,10,11,16] 0 7) (.split 0 3 c42 (.split 0 5 c60 (.split 0 6 (.leaf [1,0,6] [3,5,7,8,9,10,11,16] 0 6) (.split 0 7 c62 (.split 0 8 (.leaf [1,0,8] [3,5,6,7,15,9,10,11,16] 0 7) (.split 0 9 c64 (.split 0 10 (.leaf [1,0,10,11] [3,5,6,7,8,9,16,4] 0 0) (.split 0 11 c66 (.split 0 12 (.leaf [1,0,12] [3,5,6,7,8,9,10,11,16] 0 7) (.split 0 13 (.leaf [1,0,13] [3,5,6,7,8,9,10,11,16] 1 7) (.split 0 14 c44 (.split 0 15 c68 (.split 0 16 c69 (.split 0 17 (.leaf [1,0,17] [3,5,6,7,8,9,10,11,16] 1 7) c16)))))))))))))))
noncomputable def c754 : Cert := (.split 16 1 c712 (.split 16 2 c52 (.split 16 3 c53 (.split 16 5 (.leaf [1,13,2,14,16,5,7,15,9] [3,6,8,10,11,12,17,0,4] 4 0) (.split 16 6 c54 (.split 16 7 (.leaf [1,13,2,14,16,7,15,9] [3,5,6,8,10,11,12,17,0,4] 4 0) (.split 16 8 c55 (.split 16 9 (.leaf [1,13,2,14,16,9] [3,5,6,7,8,10,11,12,17,0,4] 4 0) (.split 16 10 c56 (.split 16 13 c57 (.split 16 14 c58 (.split 16 15 (.leaf [1,13,2,14,16,15,9] [3,5,6,7,8,10,11,12,17,0,4] 4 0) (.split 16 0 c724 (.split 16 4 c753 c738))))))))))))))
noncomputable def c755 : Cert := (.split 9 0 (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,16] 1 4) (.split 9 1 c82 (.split 9 2 (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,16] 2 4) (.split 9 3 c697 (.split 9 4 c698 (.split 9 5 c699 (.split 9 6 c700 (.split 9 7 c701 (.split 9 8 c702 (.split 9 12 (.leaf [1,0,2,4,5,7,15,9,12] [3,6,8,10,11,16] 0 4) (.split 9 13 c177 (.split 9 14 (.leaf [1,0,2,4,5,7,15,9,14] [3,6,8,10,11,16] 3 4) (.split 9 15 (.leaf [1,0,2,4,5,7,15,9] [3,6,8,10,11,16] 6 4) (.split 9 17 (.leaf [1,0,2,4,5,7,15,9,17] [3,6,8,10,11,16] 1 4) (.split 9 16 c754 c24)))))))))))))))
noncomputable def c756 : Cert := (.split 3 0 c676 (.split 3 2 c677 (.split 3 4 c678 (.split 3 7 (.leaf [1,13,0,2,4,5,6] [3,7,8,9,10,11,16] 0 5) (.split 3 8 (.leaf [1,13,0,2,4,5,6] [3,8,9,10,11,16] 0 4) (.split 3 9 (.leaf [1,13,0,2,4,5,6] [3,9,10,11,16] 0 3) (.split 3 10 (.leaf [1,13,0,2,4,5,6] [3,10,11,16] 0 2) (.split 3 11 (.leaf [1,13,0,2,4,5,6] [3,11,16] 0 1) (.split 3 12 c679 (.split 3 13 c680 (.split 3 14 c681 (.split 3 15 (.leaf [1,13,0,2,4,5,6] [3,15,8,9,10,11,16] 0 5) (.split 3 16 (.leaf [1,13,0,2,4,5,6] [3,16,11] 0 1) (.split 3 17 c682 (.split 3 1 c755 c708)))))))))))))))
noncomputable def c757 : Cert := (.split 6 0 c670 (.split 6 2 c181 (.split 6 3 c671 (.split 6 4 c672 (.split 6 5 c673 (.split 6 9 (.leaf [1,0,2,4,5,7,8] [3,6,9,10,11,16] 0 4) (.split 6 10 (.leaf [1,0,2,4,5,7,8] [3,6,10,11,16] 0 3) (.split 6 11 (.leaf [1,0,2,4,5,7,8] [3,6,11,16] 0 2) (.split 6 12 c674 (.split 6 13 c185 (.split 6 14 c186 (.split 6 15 (.leaf [1,0,2,4,5,7,8] [3,6,15,9,10,11,16] 0 5) (.split 6 16 (.leaf [1,0,2,4,5,7,8] [3,6,16,11] 0 2) (.split 6 17 c675 (.split 6 1 c756 c242)))))))))))))))
noncomputable def c758 : Cert := (.split 11 0 c659 (.split 11 3 c660 (.split 11 4 c661 (.split 11 5 c662 (.split 11 6 c663 (.split 11 7 c664 (.split 11 8 c665 (.split 11 9 c666 (.split 11 10 c667 (.split 11 15 c668 (.split 11 17 c669 (.split 11 2 c710 (.split 11 13 c744 (.split 11 14 c752 (.split 11 16 c757 c9)))))))))))))))
noncomputable def c759 : Cert := (.split 11 17 c669 c9)
noncomputable def c760 : Cert := (.split 11 0 c659 (.split 11 2 c529 (.split 11 3 c660 (.split 11 4 c661 (.split 11 5 c662 (.split 11 6 c663 (.split 11 7 c664 (.split 11 8 c665 (.split 11 9 c666 (.split 11 10 c667 (.split 11 13 c530 (.split 11 14 c531 (.split 11 15 c668 (.split 11 16 c532 c759))))))))))))))
noncomputable def c761 : Cert := (.split 10 0 c683 (.split 10 2 c285 (.split 10 3 c684 (.split 10 4 c685 (.split 10 5 c686 (.split 10 6 c687 (.split 10 7 c688 (.split 10 8 c689 (.split 10 9 c690 (.split 10 12 c691 (.split 10 13 c286 (.split 10 14 c287 (.split 10 15 c692 (.split 10 17 c693 (.split 10 1 c760 c657)))))))))))))))
noncomputable def c762 : Cert := (.split 11 0 c659 (.split 11 2 c568 (.split 11 3 c660 (.split 11 4 c661 (.split 11 5 c662 (.split 11 6 c663 (.split 11 7 c664 (.split 11 8 c665 (.split 11 9 c666 (.split 11 10 c667 (.split 11 13 c569 (.split 11 14 c570 (.split 11 15 c668 (.split 11 16 c571 c759))))))))))))))
noncomputable def c763 : Cert := (.split 10 0 c683 (.split 10 2 c285 (.split 10 3 c684 (.split 10 4 c685 (.split 10 5 c686 (.split 10 6 c687 (.split 10 7 c688 (.split 10 8 c689 (.split 10 9 c690 (.split 10 12 c691 (.split 10 13 c286 (.split 10 14 c287 (.split 10 15 c692 (.split 10 17 c693 (.split 10 1 c762 c657)))))))))))))))
noncomputable def c764 : Cert := (.split 8 0 (.leaf [1,13,2,14,16,11] [3,5,6,7,8,0,4] 0 0) (.split 8 2 c178 (.split 8 3 (.leaf [1,0,2,14,16,11] [3,5,6,7,8] 0 0) (.split 8 4 (.leaf [1,0,2,14,16,11] [3,5,6,7,8,4] 0 0) (.split 8 5 (.leaf [1,0,2,14,16,11] [3,5,6,7,8] 0 1) (.split 8 6 (.leaf [1,0,2,14,16,11] [3,5,6,7,8] 0 2) (.split 8 7 (.leaf [1,0,2,14,16,11] [3,5,6,7,8] 0 3) (.split 8 12 (.leaf [1,13,2,14,16,11] [3,5,6,7,8,12,17,0,4] 0 0) (.split 8 13 c179 (.split 8 14 c180 (.split 8 15 (.leaf [1,0,2,14,16,11] [3,5,6,7,8,15] 0 4) (.split 8 17 (.leaf [1,13,2,14,16,11] [3,5,6,7,8,17,0,4] 0 0) (.split 8 1 c758 (.split 8 11 c761 (.split 8 16 c763 c244)))))))))))))))
noncomputable def c765 : Cert := (.split 12 0 (.leaf [1,13,2,14,17] [3,5,6,7,8,9,10,11,12,0,4] 0 0) (.split 12 2 c132 (.split 12 3 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 0) (.split 12 4 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12,4] 1 0) (.split 12 5 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 1) (.split 12 6 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 2) (.split 12 7 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 3) (.split 12 8 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 4) (.split 12 9 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 5) (.split 12 10 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 6) (.split 12 11 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12] 1 7) (.split 12 13 c133 (.split 12 14 c134 (.split 12 15 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12,15] 1 4) (.split 12 16 (.leaf [1,0,2,14,17] [3,5,6,7,8,9,10,11,12,16] 1 7) c135)))))))))))))))
noncomputable def c766 : Cert := (.split 14 1 (.leaf [1,13,2,14] [3,5,6,7,8,9,10,11,12,17,0,4] 0 0) (.split 14 2 (.leaf [1,13,2,14] [3,5,6,7,8,9,10,11,12,17,0,4] 2 0) (.split 14 5 (.leaf [1,13,2,14,5,7,15,9,11] [3,6,8,10,16,12,17,0,4] 0 0) (.split 14 7 (.leaf [1,13,2,14,7,15,9,11] [3,5,6,8,10,16,12,17,0,4] 0 0) (.split 14 9 (.leaf [1,13,2,14,9,11] [3,5,6,7,8,10,16,12,17,0,4] 0 0) (.split 14 11 (.leaf [1,13,2,14,11] [3,5,6,7,8,9,10,16,12,17,0,4] 0 0) (.split 14 13 (.leaf [1,13,2,14] [3,5,6,7,8,9,10,11,12,17,0,4] 1 0) (.split 14 15 (.leaf [1,13,2,14,15,9,11] [3,5,6,7,8,10,16,12,17,0,4] 0 0) (.split 14 0 c5 (.split 14 6 c51 (.split 14 8 c139 (.split 14 10 c284 (.split 14 12 c658 (.split 14 16 c764 (.split 14 17 c765 (.dead 14))))))))))))))))
noncomputable def cert : Cert := c766

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem ok : chkTop 18 NN 1 3 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30811_aux

theorem PEqualNP.Outside.L_lib_30811 : (
let N : List (List ℕ) := [[2, 4], [0, 13], [4, 14], [5, 6], [3, 5], [6, 7], [7, 8], [8, 15], [9, 10], [10, 11], [11, 16], [1, 12], [1, 17], [0, 2], [3, 4], [8, 9], [11, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N
  exact PEqualNP.Outside.L_lib_30811_aux.sound 18 PEqualNP.Outside.L_lib_30811_aux.NN 1 3 PEqualNP.Outside.L_lib_30811_aux.arcs PEqualNP.Outside.L_lib_30811_aux.cert (by decide) PEqualNP.Outside.L_lib_30811_aux.ok
