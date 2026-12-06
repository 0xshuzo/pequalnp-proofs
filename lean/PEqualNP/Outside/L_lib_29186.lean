import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29186_aux

inductive Cert where
  | leaf (A B nxt : List ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def hasArc (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  decide (u < n) && ((N.getD u []).any (fun x => x == w) || K.any (fun e => e.1 == u && e.2 == w))

def closedOK (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (nxt A : List ℕ) : Bool :=
  A.all (fun v => A.any (fun x => x == nxt.getD v 0) && hasArc n N K v (nxt.getD v 0))

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf A B nxt, K, _ =>
      A.any (fun x => x == a) && B.any (fun x => x == b) && closedOK n N K nxt A && closedOK n N K nxt B
        && A.all (fun v => B.all (fun x => !(x == v)))
  | .dead v, _, X =>
      decide (v < n) && decide ((N.getD v []).length ≤ 2)
        && (List.range n).all (fun w => w == v || (N.getD v []).any (fun x => x == w) || X.any (fun e => e.1 == v && e.2 == w))
  | .split v w y no, K, X => chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (c : Cert) (h : chk n N a b c [] [] = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let P := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  suffices aux : ∀ (d : Cert) (K X : List (ℕ × ℕ)),
      (∀ e ∈ K, e.2 ∈ M.getD e.1 []) →
      (∀ e ∈ X, e.2 ∉ M.getD e.1 []) →
      chk n N a b d K X = true → P by
    exact aux c [] [] (by simp) (by simp) h
  intro d
  induction d with
  | leaf A B nxt =>
    intro K X hK _ hc
    simp only [chk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    obtain ⟨⟨⟨⟨ha, hb⟩, hA⟩, hB⟩, hd⟩ := hc
    let f := fun v : ℕ => nxt.getD v 0
    have step (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (u : ℕ) (hu : u ∈ S) : f u ∈ S ∧ f u ∈ M.getD u [] := by
      simp only [closedOK, List.all_eq_true, Bool.and_eq_true, hasArc,
        decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨_, hx, rfl⟩, hlt, harc⟩ := hs u hu
      refine ⟨hx, ?_⟩
      rcases harc with ⟨_, hm, rfl⟩ | ⟨⟨v, w⟩, he, hv, hw⟩
      · exact (hM u hlt).1 _ hm
      · change v = u at hv
        change w = f u at hw
        subst v
        subst w
        exact hK _ he
    have stays (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (z : ℕ) (hz : z ∈ S) (i : ℕ) : f^[i] z ∈ S := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (step S hs _ ih).1
    have pa := stays A hA a (by simpa using ha)
    have qb := stays B hB b (by simpa using hb)
    refine ⟨fun i => f^[i] a, fun i => f^[i] b, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨(step A hA _ (pa i)).2, (step B hB _ (qb i)).2⟩
    · intro i j he
      exact hd _ (pa i) _ (qb j) he.symm
  | dead v =>
    intro K X _ hX hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hv, hlen⟩, cover⟩ := hc
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      rcases cover w hlt with (he | ⟨_, hn, rfl⟩) | ⟨⟨x, y⟩, hx, hxv, hyw⟩
      · exact (hne he).elim
      · exact List.mem_toFinset.mpr hn
      · change x = v at hxv
        change y = w at hyw
        subst x
        subst y
        exact (hX _ hx hm).elim
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro K X hK hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨hy, hn⟩ := hc
    by_cases hm : w ∈ M.getD v []
    · apply iy ((v, w) :: K) X _ hX hy
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hK e he
    · apply ino K ((v, w) :: X) hK _ hn
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hX e he

def NN : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]

def l0 : Cert := (.leaf [1,6,12] [0,2,4,5,7,8,11] [7,6,4,0,5,11,12,8,2,0,0,0,1])
def l1 : Cert := (.leaf [1,6,10,12] [0,2,4,5,7,8,11] [7,10,4,0,5,11,12,8,2,0,6,0,1])
def l2 : Cert := (.leaf [1,12] [0,2,4,5,6,7,8] [7,12,4,0,5,6,0,8,2,0,0,0,1])
def l3 : Cert := (.leaf [1,3,9] [0,2,4,5,6,7,8] [7,9,4,1,5,6,0,8,2,3])
def l4 : Cert := (.leaf [1,3,6,9,12] [0,2,4,5,7,8,11] [7,9,4,6,5,11,12,8,2,3,0,0,1])
def l5 : Cert := (.leaf [1,3,9] [0,2,4,5,6,7,8] [7,9,4,9,5,6,0,8,2,3])
def l6 : Cert := (.leaf [1,3,6,9,10,12] [0,2,4,5,7,8,11] [7,9,4,10,5,11,12,8,2,3,6,0,1])
def l7 : Cert := (.leaf [1,3,9,12] [0,2,4,5,6,7,8] [7,9,4,12,5,6,0,8,2,3,0,0,1])
def l8 : Cert := (.leaf [1,3,5,6,9,12] [0,2,4,7,8] [7,9,4,5,0,6,12,8,2,3,0,0,1])
def l9 : Cert := (.leaf [0,1,3,5,6,9] [2,4] [1,9,4,5,2,6,0,0,0,3])
def l10 : Cert := (.leaf [0,1,3,5,6,9] [2,4,7,8] [1,9,4,5,7,6,0,8,2,3])
def l11 : Cert := (.leaf [0,1,3,5,6,9] [2,4,8] [1,9,4,5,8,6,0,0,2,3])
def l12 : Cert := (.leaf [1,3,5,6,9,12] [0,2,4,7,8,11] [7,9,4,5,11,6,12,8,2,3,0,0,1])
def l13 : Cert := (.leaf [1,3,5,9] [0,2,4,6,7,8,10] [7,9,4,5,10,1,0,8,2,3,6])
def l14 : Cert := (.leaf [1,3,5,9] [0,2,4,6,7,8,10] [7,9,4,5,10,3,0,8,2,3,6])
def l15 : Cert := (.leaf [1,3,5,9] [0,2,4,6,7,8,10] [7,9,4,5,10,9,0,8,2,3,6])
def l16 : Cert := (.leaf [1,3,5,9,12] [0,2,4,6,7,8,10] [7,9,4,5,10,12,0,8,2,3,6,0,1])
def l17 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,10] [1,9,4,5,10,11,2,0,0,3,6,0])
def l18 : Cert := (.leaf [0,1,2,3,5,11] [4,6,10] [1,2,3,5,10,11,4,0,0,0,6,0])
def l19 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,7,8,10] [1,9,4,5,10,11,7,8,2,3,6,0])
def l20 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,8,10] [1,9,4,5,10,11,8,0,2,3,6,0])
def l21 : Cert := (.leaf [0,1,2,3,5,11] [4,6,10] [1,2,3,5,10,11,10,0,0,0,6,0])
def l22 : Cert := (.leaf [1,9] [0,2,4,5,6,7,8] [7,9,4,0,5,6,0,8,2,1])
def l23 : Cert := (.leaf [1,6,9,12] [0,2,4,5,7,8,11] [7,9,4,0,5,11,12,8,2,6,0,0,1])
def l24 : Cert := (.leaf [1,6,9,10,12] [0,2,4,5,7,8,11] [7,9,4,0,5,11,12,8,2,10,6,0,1])
def l25 : Cert := (.leaf [1,9,12] [0,2,4,5,6,7,8] [7,9,4,0,5,6,0,8,2,12,0,0,1])
def l32 : Cert := (.leaf [1,3,5,9,11] [0,2,4,6,7,8,10] [7,9,4,5,10,11,0,8,2,3,6,1])
def l33 : Cert := (.leaf [1,3,5,9,11] [0,2,4,6,7,8,10] [7,9,4,5,10,11,0,8,2,3,6,3])
def l34 : Cert := (.leaf [1,3,5,9,11] [0,2,4,6,7,8,10] [7,9,4,5,10,11,0,8,2,3,6,5])
def l35 : Cert := (.leaf [1,3,5,9,11] [0,2,4,6,7,8,10] [7,9,4,5,10,11,0,8,2,3,6,9])
def l36 : Cert := (.leaf [1,3,5,9,11,12] [0,2,4,6,7,8,10] [7,9,4,5,10,11,0,8,2,3,6,12,1])
def l37 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,10,12] [1,9,4,5,10,11,12,0,0,3,6,0,2])
def l38 : Cert := (.leaf [0,1,2,3,5,11] [4,6,10,12] [1,2,3,5,10,11,12,0,0,0,6,0,4])
def l39 : Cert := (.leaf [0,1,2,3,5,11] [4,6,10,12] [1,2,3,5,10,11,12,0,0,0,6,0,6])
def l40 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,7,8,10,12] [1,9,4,5,10,11,12,8,2,3,6,0,7])
def l41 : Cert := (.leaf [0,1,3,5,9,11] [2,4,6,8,10,12] [1,9,4,5,10,11,12,0,2,3,6,0,8])
def l42 : Cert := (.leaf [0,1,2,3,5,11] [4,6,10,12] [1,2,3,5,10,11,12,0,0,0,6,0,10])
def l48 : Cert := (.leaf [0,1,2] [3,4,5,6,12] [1,2,0,4,5,6,12,0,0,0,0,0,3])
def l49 : Cert := (.leaf [1,2] [3,4,5,6,12] [0,2,1,4,5,6,12,0,0,0,0,0,3])
def l50 : Cert := (.leaf [0,1,2,5,11] [3,4,6,10,12] [1,2,5,4,10,11,12,0,0,0,6,0,3])
def l51 : Cert := (.leaf [1,2,7] [3,4,5,6,12] [0,2,7,4,5,6,12,1,0,0,0,0,3])
def l52 : Cert := (.leaf [1,2,8] [3,4,5,6,12] [0,2,8,4,5,6,12,0,1,0,0,0,3])
def l53 : Cert := (.leaf [1,2,9] [3,4,5,6,12] [0,2,9,4,5,6,12,0,0,2,0,0,3])
def l54 : Cert := (.leaf [1,2,10] [3,4,5,6,12] [0,2,10,4,5,6,12,0,0,0,1,0,3])
def l55 : Cert := (.leaf [0,1,2,11] [3,4,5,6,12] [1,2,11,4,5,6,12,0,0,0,0,0,3])
def l57 : Cert := (.leaf [0,1,5,9,11] [3,4,6,10,12] [1,9,0,4,10,11,12,0,0,5,6,0,3])
def l61 : Cert := (.leaf [0,1,2,3,5,6] [4,9] [1,2,3,5,9,6,0,0,0,4])
def l62 : Cert := (.leaf [0,1,2,3,5,11] [4,6,9,10] [1,2,3,5,10,11,9,0,0,4,6,0])
def l63 : Cert := (.leaf [1,2,6,12] [0,3,4,5,11] [3,2,6,4,5,11,12,0,0,0,0,0,1])
def l64 : Cert := (.leaf [1,2,6,12] [0,4,5,11] [4,2,6,0,5,11,12,0,0,0,0,0,1])
def l65 : Cert := (.leaf [1,2,6,12] [0,4,5,11] [5,2,6,0,5,11,12,0,0,0,0,0,1])
def l66 : Cert := (.leaf [1,2,6,12] [0,4,5,9,11] [9,2,6,0,5,11,12,0,0,4,0,0,1])
def l67 : Cert := (.leaf [1,2,6,12] [0,4,5,10,11] [10,2,6,0,5,11,12,0,0,0,5,0,1])
def l68 : Cert := (.leaf [1,2,6,12] [0,4,5,11] [11,2,6,0,5,11,12,0,0,0,0,0,1])
def l69 : Cert := (.leaf [0,1,2,6] [3,4] [1,2,6,4,3,0,0])
def l70 : Cert := (.leaf [0,1,2,6] [3,4,12] [1,2,6,4,12,0,0,0,0,0,0,0,3])
def l73 : Cert := (.leaf [1,2,6,12] [0,4,5,7,11] [7,2,6,0,5,11,12,0,0,0,0,0,1])
def l74 : Cert := (.leaf [1,2,6,12] [0,3,4,5,7,11] [7,2,6,4,5,11,12,3,0,0,0,0,1])
def l75 : Cert := (.leaf [1,2,6,12] [0,4,5,7,11] [7,2,6,0,5,11,12,4,0,0,0,0,1])
def l76 : Cert := (.leaf [1,2,6,12] [0,4,5,7,11] [7,2,6,0,5,11,12,5,0,0,0,0,1])
def l77 : Cert := (.leaf [1,2,6,12] [0,4,5,7,9,11] [7,2,6,0,5,11,12,9,0,4,0,0,1])
def l78 : Cert := (.leaf [1,2,6,12] [0,4,5,7,10,11] [7,2,6,0,5,11,12,10,0,0,5,0,1])
def l79 : Cert := (.leaf [1,2,6,12] [0,4,5,7,11] [7,2,6,0,5,11,12,11,0,0,0,0,1])
def l80 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,11] [7,2,6,0,5,11,12,8,0,0,0,0,1])
def l81 : Cert := (.leaf [1,2,6,12] [0,3,4,5,7,8,11] [7,2,6,4,5,11,12,8,3,0,0,0,1])
def l82 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,11] [7,2,6,0,5,11,12,8,4,0,0,0,1])
def l83 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,11] [7,2,6,0,5,11,12,8,5,0,0,0,1])
def l84 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,11] [7,2,6,0,5,11,12,8,7,0,0,0,1])
def l85 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,9,11] [7,2,6,0,5,11,12,8,9,4,0,0,1])
def l86 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,10,11] [7,2,6,0,5,11,12,8,10,0,5,0,1])
def l87 : Cert := (.leaf [1,2,6,12] [0,4,5,7,8,11] [7,2,6,0,5,11,12,8,11,0,0,0,1])
def l88 : Cert := (.leaf [0,1,2,6] [4,5,11] [1,2,6,0,5,11,0,0,0,0,0,4])
def l89 : Cert := (.leaf [0,1,2,6] [4,5,10,11] [1,2,6,0,5,11,0,0,0,0,5,10])
def l90 : Cert := (.leaf [1,2,3] [0,4,5,6,7,8] [7,2,3,2,5,6,0,8,6])
def l92 : Cert := (.leaf [1,2,3,5,11] [0,4,6,7,8,10] [7,2,3,5,10,11,0,8,6,0,6,2])
def l93 : Cert := (.leaf [1,3,5,7,11] [0,2,4,6,10] [2,3,4,5,10,11,0,1,0,0,6,7])
def l94 : Cert := (.leaf [1,3,5,7,11] [0,4,6,10] [6,3,0,5,10,11,0,1,0,0,6,7])
def l95 : Cert := (.leaf [1,3,5,7,11] [0,4,6,8,10] [8,3,0,5,10,11,0,1,6,0,6,7])
def l96 : Cert := (.leaf [1,3,5,7,11] [0,4,6,10,12] [12,3,0,5,10,11,0,1,0,0,6,7,0])
def l104 : Cert := (.leaf [1,3,5,8,11] [0,2,4,6,7,10] [7,3,4,5,10,11,0,2,1,0,6,8])
def l105 : Cert := (.leaf [1,3,5,8,11] [0,4,6,7,10] [7,3,0,5,10,11,0,6,1,0,6,8])
def l106 : Cert := (.leaf [1,3,5,8,11] [0,4,6,7,10,12] [7,3,0,5,10,11,0,12,1,0,6,8,0])
def l107 : Cert := (.leaf [1,2,3] [0,4,5,6,7,8,12] [7,2,3,2,5,6,0,8,12,0,0,0,0])
def l112 : Cert := (.leaf [1,2,3,5,11] [0,4,6,7,8,10,12] [7,2,3,5,10,11,0,8,12,0,6,2,0])
def l113 : Cert := (.leaf [0,1,2,6] [3,4,5,7,8,11,12] [1,2,6,4,5,11,0,8,12,0,0,7,3])
def l114 : Cert := (.leaf [0,1,2,6] [3,4,5,8,11,12] [1,2,6,4,5,11,0,0,12,0,0,8,3])
def l115 : Cert := (.leaf [1,2,12] [0,3,4,5,6] [3,2,12,4,5,6,0,0,0,0,0,0,1])
def l116 : Cert := (.leaf [1,2,12] [0,4,5,6] [4,2,12,0,5,6,0,0,0,0,0,0,1])
def l117 : Cert := (.leaf [1,2,12] [0,4,5,6] [5,2,12,0,5,6,0,0,0,0,0,0,1])
def l118 : Cert := (.leaf [1,2,12] [0,4,5,6] [6,2,12,0,5,6,0,0,0,0,0,0,1])
def l119 : Cert := (.leaf [1,2,12] [0,4,5,6,9] [9,2,12,0,5,6,0,0,0,4,0,0,1])
def l120 : Cert := (.leaf [1,2,12] [0,4,6,10] [10,2,12,0,10,0,0,0,0,0,6,0,1])
def l121 : Cert := (.leaf [1,2,12] [0,4,5,11] [11,2,12,0,5,11,0,0,0,0,0,0,1])
def l122 : Cert := (.leaf [1,2,12] [3,4] [0,2,12,4,3,0,0,0,0,0,0,0,1])
def l125 : Cert := (.leaf [1,2,12] [3,4,5,6] [0,2,12,4,5,6,3,0,0,0,0,0,1])
def l126 : Cert := (.leaf [1,2,12] [4,5,6] [0,2,12,0,5,6,5,0,0,0,0,0,1])
def l127 : Cert := (.leaf [1,2,12] [4,5,6,11] [0,2,12,0,5,6,11,0,0,0,0,6,1])
def l128 : Cert := (.leaf [1,2,12] [0,4,5,6,7] [7,2,12,0,5,6,0,0,0,0,0,0,1])
def l129 : Cert := (.leaf [1,2,12] [0,3,4,5,6,7] [7,2,12,4,5,6,0,3,0,0,0,0,1])
def l130 : Cert := (.leaf [1,2,12] [0,4,5,6,7] [7,2,12,0,5,6,0,4,0,0,0,0,1])
def l131 : Cert := (.leaf [1,2,12] [0,4,5,6,7] [7,2,12,0,5,6,0,5,0,0,0,0,1])
def l132 : Cert := (.leaf [1,2,12] [0,4,5,6,7] [7,2,12,0,5,6,0,6,0,0,0,0,1])
def l133 : Cert := (.leaf [1,2,12] [0,4,5,6,7,9] [7,2,12,0,5,6,0,9,0,4,0,0,1])
def l134 : Cert := (.leaf [1,2,12] [0,4,6,7,10] [7,2,12,0,10,0,0,10,0,0,6,0,1])
def l135 : Cert := (.leaf [1,2,12] [0,4,5,7,11] [7,2,12,0,5,11,0,11,0,0,0,0,1])
def l136 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8] [7,2,12,0,5,6,0,8,0,0,0,0,1])
def l137 : Cert := (.leaf [1,2,12] [0,3,4,5,6,7,8] [7,2,12,4,5,6,0,8,3,0,0,0,1])
def l138 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8] [7,2,12,0,5,6,0,8,4,0,0,0,1])
def l139 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8] [7,2,12,0,5,6,0,8,5,0,0,0,1])
def l140 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8] [7,2,12,0,5,6,0,8,6,0,0,0,1])
def l141 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8] [7,2,12,0,5,6,0,8,7,0,0,0,1])
def l142 : Cert := (.leaf [1,2,12] [0,4,5,6,7,8,9] [7,2,12,0,5,6,0,8,9,4,0,0,1])
def l143 : Cert := (.leaf [1,2,12] [0,4,6,7,8,10] [7,2,12,0,10,0,0,8,10,0,6,0,1])
def l144 : Cert := (.leaf [1,2,12] [0,4,5,7,8,11] [7,2,12,0,5,11,0,8,11,0,0,0,1])
def l145 : Cert := (.leaf [1,2,12] [4,5,11] [0,2,12,0,5,11,0,0,0,0,0,4,1])
def l146 : Cert := (.leaf [1,2,12] [4,5,10,11] [0,2,12,0,5,11,0,0,0,0,5,10,1])
def l150 : Cert := (.leaf [1,3,5,7,11] [0,2,4,6,8,10] [8,3,4,5,10,11,0,1,2,0,6,7])
def l153 : Cert := (.leaf [1,3,5,7,9,11] [0,2,4,6,10] [2,9,4,5,10,11,0,1,0,3,6,7])
def l154 : Cert := (.leaf [1,2,3,5,7,11] [0,4,6,10] [6,2,3,5,10,11,0,1,0,0,6,7])
def l155 : Cert := (.leaf [1,2,3,5,7,11] [0,4,6,8,10] [8,2,3,5,10,11,0,1,6,0,6,7])
def l156 : Cert := (.leaf [1,2,3,5,7,11] [0,4,6,10,12] [12,2,3,5,10,11,0,1,0,0,6,7,0])
def l158 : Cert := (.leaf [1,3,5,8,9,11] [0,2,4,6,10] [2,9,4,5,10,11,0,0,1,3,6,8])
def l163 : Cert := (.leaf [1,3,5,8,9,11] [0,2,4,6,7,10] [7,9,4,5,10,11,0,2,1,3,6,8])
def l164 : Cert := (.leaf [1,2,3,5,8,11] [0,4,6,7,10] [7,2,3,5,10,11,0,6,1,0,6,8])
def l165 : Cert := (.leaf [1,2,3,5,8,11] [0,4,6,7,10,12] [7,2,3,5,10,11,0,12,1,0,6,8,0])
def l166 : Cert := (.leaf [1,3,5,6,9] [0,2,4,7,8,12] [7,9,4,5,12,6,1,8,2,3,0,0,0])
def l167 : Cert := (.leaf [1,3,8,9] [0,2,4,5,6,7] [7,9,4,8,5,6,0,2,1,3])
def l168 : Cert := (.leaf [1,3,5,8,9] [0,2,4,6,7,10] [7,9,4,5,10,8,0,2,1,3,6])
def l169 : Cert := (.leaf [1,2,3,5,7,11] [0,4,6,8,10,12] [8,2,3,5,10,11,0,1,12,0,6,7,0])
def l183 : Cert := (.leaf [0,1,2,3] [4,5,6,12] [1,2,3,0,5,6,12,0,0,0,0,0,5])
def l184 : Cert := (.leaf [1,2,3] [4,5,6,12] [0,2,3,2,5,6,12,0,0,0,0,0,5])
def l185 : Cert := (.leaf [1,2,3,7] [4,5,6,12] [0,2,3,7,5,6,12,1,0,0,0,0,5])
def l186 : Cert := (.leaf [1,2,3,8] [4,5,6,12] [0,2,3,8,5,6,12,0,1,0,0,0,5])
def l187 : Cert := (.leaf [0,1,2,3,11] [4,5,6,12] [1,2,3,11,5,6,12,0,0,0,0,0,5])
def l205 : Cert := (.leaf [0,1,2,3,5,11] [4,6,9,10,12] [1,2,3,5,10,11,12,0,0,4,6,0,9])
def l206 : Cert := (.leaf [1,2,6,12] [0,3,4,5,9,11] [9,2,6,4,5,11,12,0,0,3,0,0,1])
def l209 : Cert := (.leaf [1,2,6,12] [0,3,4,5,7,9,11] [7,2,6,4,5,11,12,9,0,3,0,0,1])
def l210 : Cert := (.leaf [1,2,6,12] [0,3,4,5,7,8,9,11] [7,2,6,4,5,11,12,8,9,3,0,0,1])
def l214 : Cert := (.leaf [0,1,9] [2,4,5,7,8,11] [1,9,4,0,5,11,0,8,2,0,0,7])
def l215 : Cert := (.leaf [0,1,9] [2,4,5,8,11] [1,9,4,0,5,11,0,0,2,0,0,8])
def l221 : Cert := (.leaf [0,1,2,6] [3,4,5,7,8,9,11,12] [1,2,6,4,5,11,0,8,12,3,0,7,9])
def l222 : Cert := (.leaf [0,1,2,6] [3,4,5,8,9,11,12] [1,2,6,4,5,11,0,0,12,3,0,8,9])
def l223 : Cert := (.leaf [1,2,9] [0,3,4,5,6] [3,2,9,4,5,6,0,0,0,2])
def l224 : Cert := (.leaf [1,2,9] [0,4,5,6] [4,2,9,0,5,6,0,0,0,2])
def l225 : Cert := (.leaf [1,2,9] [0,4,5,6] [5,2,9,0,5,6,0,0,0,2])
def l226 : Cert := (.leaf [1,2,9] [0,4,5,6] [6,2,9,0,5,6,0,0,0,2])
def l227 : Cert := (.leaf [1,2,9] [0,4,6,10] [10,2,9,0,10,0,0,0,0,2,6])
def l228 : Cert := (.leaf [1,2,9] [0,4,5,11] [11,2,9,0,5,11,0,0,0,2,0,0])
def l229 : Cert := (.leaf [1,2,9] [0,4,5,6,12] [12,2,9,0,5,6,0,0,0,2,0,0,0])
def l230 : Cert := (.leaf [1,2,9] [3,4] [0,2,9,4,3,0,0,0,0,2])
def l231 : Cert := (.leaf [1,2,9] [4,5] [0,2,9,0,5,4,0,0,0,2])
def l232 : Cert := (.leaf [1,2,9] [4,5,10] [0,2,9,0,5,10,0,0,0,2,5])
def l236 : Cert := (.leaf [1,2,9] [0,4,5,6,7] [7,2,9,0,5,6,0,0,0,2])
def l237 : Cert := (.leaf [1,2,9] [0,3,4,5,6,7] [7,2,9,4,5,6,0,3,0,2])
def l238 : Cert := (.leaf [1,2,9] [0,4,5,6,7] [7,2,9,0,5,6,0,4,0,2])
def l239 : Cert := (.leaf [1,2,9] [0,4,5,6,7] [7,2,9,0,5,6,0,5,0,2])
def l240 : Cert := (.leaf [1,2,9] [0,4,5,6,7] [7,2,9,0,5,6,0,6,0,2])
def l241 : Cert := (.leaf [1,2,9] [0,4,6,7,10] [7,2,9,0,10,0,0,10,0,2,6])
def l242 : Cert := (.leaf [1,2,9] [0,4,5,7,11] [7,2,9,0,5,11,0,11,0,2,0,0])
def l243 : Cert := (.leaf [1,2,9] [0,4,5,6,7,12] [7,2,9,0,5,6,0,12,0,2,0,0,0])
def l244 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8] [7,2,9,0,5,6,0,8,0,2])
def l245 : Cert := (.leaf [1,2,9] [0,3,4,5,6,7,8] [7,2,9,4,5,6,0,8,3,2])
def l246 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8] [7,2,9,0,5,6,0,8,4,2])
def l247 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8] [7,2,9,0,5,6,0,8,5,2])
def l248 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8] [7,2,9,0,5,6,0,8,6,2])
def l249 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8] [7,2,9,0,5,6,0,8,7,2])
def l250 : Cert := (.leaf [1,2,9] [0,4,6,7,8,10] [7,2,9,0,10,0,0,8,10,2,6])
def l251 : Cert := (.leaf [1,2,9] [0,4,5,7,8,11] [7,2,9,0,5,11,0,8,11,2,0,0])
def l252 : Cert := (.leaf [1,2,9] [0,4,5,6,7,8,12] [7,2,9,0,5,6,0,8,12,2,0,0,0])
def l253 : Cert := (.leaf [1,2,9] [4,5,11] [0,2,9,0,5,11,0,0,0,2,0,4])
def l254 : Cert := (.leaf [1,2,9] [4,5,10,11] [0,2,9,0,5,11,0,0,0,2,5,10])
def l255 : Cert := (.leaf [0,1,2,3,5,11] [4,6,7,8,9,10,12] [1,2,3,5,10,11,12,8,9,7,6,0,9])
def l256 : Cert := (.leaf [0,1,2,3,5,11] [4,6,8,9,10,12] [1,2,3,5,10,11,12,0,9,8,6,0,9])
def l257 : Cert := (.leaf [0,1,3,9] [2,4,5,11] [1,9,4,0,5,11,0,0,0,3,0,2])
def l258 : Cert := (.leaf [1,3,7,9] [2,4,5,11] [0,9,4,7,5,11,0,1,0,3,0,2])
def l259 : Cert := (.leaf [0,1,9] [2,4,5,11] [1,9,4,0,5,11,0,0,0,0,0,2])
def l260 : Cert := (.leaf [1,2,3] [4,5,6,9,12] [0,2,3,2,5,6,12,0,0,5,0,0,9])
def l261 : Cert := (.leaf [1,2,3] [4,5,6,9,11,12] [0,2,3,2,5,6,12,0,0,11,0,6,9])
def l263 : Cert := (.leaf [0,1,3,9,11] [2,4,5] [1,9,4,11,5,2,0,0,0,3,0,0])
def l264 : Cert := (.leaf [0,1,3,9,11] [2,4,5,7] [1,9,4,11,5,7,0,2,0,3,0,0])
def l266 : Cert := (.leaf [1,3,5,7,9,11] [0,2,4,6,8,10] [8,9,4,5,10,11,0,1,2,3,6,7])
def l267 : Cert := (.leaf [1,2,3,7] [0,4,5,6,9] [9,2,3,7,5,6,0,1,0,5])
def l268 : Cert := (.leaf [0,1,2,3,11] [4,5,6,9,12] [1,2,3,11,5,6,12,0,0,5,0,0,9])
def l274 : Cert := (.leaf [1,3,7,9] [0,2,4,5,6] [2,9,4,7,5,6,0,1,0,3])
def l276 : Cert := (.leaf [1,3,5,7,9] [0,2,4,6,10] [2,9,4,5,10,7,0,1,0,3,6])
def l279 : Cert := (.leaf [1,3,7,9] [0,2,4,5,6,8] [8,9,4,7,5,6,0,1,2,3])
def l280 : Cert := (.leaf [1,3,5,7,9] [0,2,4,6,8,10] [8,9,4,5,10,7,0,1,2,3,6])
def l281 : Cert := (.leaf [1,3,8,9] [2,4,5,11] [0,9,4,8,5,11,0,0,1,3,0,2])
def l283 : Cert := (.leaf [0,1,3,9,11] [2,4,5,8] [1,9,4,11,5,8,0,0,2,3,0,0])
def l284 : Cert := (.leaf [1,2,3,8] [4,5,6,9,12] [0,2,3,8,5,6,12,0,1,5,0,0,9])
def l288 : Cert := (.leaf [1,2,3,5] [4,6,9,10,11,12] [0,2,3,5,10,2,12,0,0,11,6,6,9])
def l289 : Cert := (.leaf [0,1,9,11] [2,4,5,8] [1,9,4,0,5,8,0,0,2,11,0,0])
def l296 : Cert := (.leaf [0,1,2,3] [4,5,6,9,12] [1,2,3,0,5,6,12,0,0,5,0,0,9])
def l298 : Cert := (.leaf [1,6,9,11] [0,2,4,5,7,8] [7,9,4,0,5,0,1,8,2,11,0,6])
def l299 : Cert := (.leaf [0,1,9,11] [2,4,5,7,8] [1,9,4,0,5,7,0,8,2,11,0,0])
def l301 : Cert := (.leaf [1,3,5,6,9] [0,2,4,7,8,12] [7,9,4,5,12,6,9,8,2,3,0,0,0])
def l309 : Cert := (.leaf [1,6,9,11] [0,2,4,5,7,8] [7,9,4,0,5,0,9,8,2,11,0,6])
def l312 : Cert := (.leaf [1,2,12] [0,3,4,5,6,9] [9,2,12,4,5,6,0,0,0,3,0,0,1])
def l315 : Cert := (.leaf [1,2,12] [0,3,4,5,6,7,9] [7,2,12,4,5,6,0,9,0,3,0,0,1])
def l330 : Cert := (.leaf [0,1,2,3,5] [4,6,10,11,12] [1,2,3,5,10,0,12,0,0,0,6,6,11])
def l331 : Cert := (.leaf [1,2,3,5] [4,6,10,11,12] [0,2,3,5,10,2,12,0,0,0,6,6,11])
def l332 : Cert := (.leaf [1,2,3,5,7] [4,6,10,11,12] [0,2,3,5,10,7,12,1,0,0,6,6,11])
def l333 : Cert := (.leaf [1,2,3,5,8] [4,6,10,11,12] [0,2,3,5,10,8,12,0,1,0,6,6,11])
def l338 : Cert := (.leaf [0,1,2,3,11] [4,5,10] [1,2,3,11,5,10,0,0,0,0,5,0])
def l339 : Cert := (.leaf [0,1,2,3,11] [4,5,6] [1,2,3,11,5,6,5,0,0,0,0,0])
def l360 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,11] [3,2,10,4,5,11,12,0,0,0,6,0,1])
def l361 : Cert := (.leaf [1,2,6,10,12] [0,4,5,11] [4,2,10,0,5,11,12,0,0,0,6,0,1])
def l362 : Cert := (.leaf [1,2,6,10,12] [0,4,5,11] [5,2,10,0,5,11,12,0,0,0,6,0,1])
def l363 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,9,11] [9,2,10,4,5,11,12,0,0,3,6,0,1])
def l364 : Cert := (.leaf [1,2,6,10,12] [0,4,5,11] [11,2,10,0,5,11,12,0,0,0,6,0,1])
def l365 : Cert := (.leaf [0,1,2,6,10] [3,4] [1,2,10,4,3,0,0,0,0,0,6])
def l366 : Cert := (.leaf [0,1,2,6,10] [3,4,9] [1,2,10,4,9,0,0,0,0,3,6])
def l367 : Cert := (.leaf [0,1,2,6,10] [4,5] [1,2,10,0,5,4,0,0,0,0,6])
def l368 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,11] [7,2,10,0,5,11,12,0,0,0,6,0,1])
def l369 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,7,11] [7,2,10,4,5,11,12,3,0,0,6,0,1])
def l370 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,11] [7,2,10,0,5,11,12,4,0,0,6,0,1])
def l371 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,11] [7,2,10,0,5,11,12,5,0,0,6,0,1])
def l372 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,7,9,11] [7,2,10,4,5,11,12,9,0,3,6,0,1])
def l373 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,11] [7,2,10,0,5,11,12,11,0,0,6,0,1])
def l374 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,8,11] [7,2,10,0,5,11,12,8,0,0,6,0,1])
def l375 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,7,8,11] [7,2,10,4,5,11,12,8,3,0,6,0,1])
def l376 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,8,11] [7,2,10,0,5,11,12,8,4,0,6,0,1])
def l377 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,8,11] [7,2,10,0,5,11,12,8,5,0,6,0,1])
def l378 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,8,11] [7,2,10,0,5,11,12,8,7,0,6,0,1])
def l379 : Cert := (.leaf [1,2,6,10,12] [0,3,4,5,7,8,9,11] [7,2,10,4,5,11,12,8,9,3,6,0,1])
def l380 : Cert := (.leaf [1,2,6,10,12] [0,4,5,7,8,11] [7,2,10,0,5,11,12,8,11,0,6,0,1])
def l381 : Cert := (.leaf [0,1,2,6,10] [4,5,11] [1,2,10,0,5,11,0,0,0,0,6,4])
def l382 : Cert := (.leaf [1,3,5,7,11] [0,4,6,10] [10,3,0,5,10,11,0,1,0,0,6,7])
def l384 : Cert := (.leaf [1,3,5,8,11] [0,4,6,7,10] [7,3,0,5,10,11,0,10,1,0,6,8])
def l385 : Cert := (.leaf [0,1,3] [4,5,10,11] [1,3,0,0,5,11,0,0,0,0,5,10])
def l386 : Cert := (.leaf [1,3,7] [4,5,10,11] [0,3,0,7,5,11,0,1,0,0,5,10])
def l387 : Cert := (.leaf [1,3,8] [4,5,10,11] [0,3,0,8,5,11,0,0,1,0,5,10])
def l389 : Cert := (.leaf [1,2,3] [0,4,6,7,8,10] [7,2,3,2,10,0,0,8,10,0,6])
def l391 : Cert := (.leaf [1,2,3,5,11] [0,4,6,7,8,10] [7,2,3,5,10,11,0,8,10,0,6,2])
def l392 : Cert := (.leaf [1,3,10,11] [0,2,4,5,6,7,8] [7,3,4,11,5,6,0,8,2,0,3,10])
def l393 : Cert := (.leaf [1,2,6,10] [0,4,5,7,8,11,12] [7,2,10,0,5,11,1,8,12,0,6,0,0])
def l412 : Cert := (.leaf [0,1,2,5,10,11] [3,4,6,12] [1,2,10,4,6,11,12,0,0,0,5,0,3])
def l419 : Cert := (.leaf [1,2,3,5,7,11] [0,4,6,10] [10,2,3,5,10,11,0,1,0,0,6,7])
def l421 : Cert := (.leaf [1,2,3,5,8,11] [0,4,6,7,10] [7,2,3,5,10,11,0,10,1,0,6,8])
def l422 : Cert := (.leaf [0,1,2,3] [4,5,10,11] [1,2,3,0,5,11,0,0,0,0,5,10])
def l423 : Cert := (.leaf [1,2,3,7] [4,5,10,11] [0,2,3,7,5,11,0,1,0,0,5,10])
def l424 : Cert := (.leaf [1,2,3,8] [4,5,10,11] [0,2,3,8,5,11,0,0,1,0,5,10])
def l426 : Cert := (.leaf [1,3,9,10,11] [0,2,4,5,6,7,8] [7,9,4,11,5,6,0,8,2,3,3,10])
def l457 : Cert := (.leaf [0,1,2,3,5,6] [4,9,10] [1,2,3,5,10,6,0,0,0,4,9])
def l463 : Cert := (.leaf [1,2,3,7] [4,5,6,9,12] [0,2,3,7,5,6,12,1,0,5,0,0,9])
def d28 : Cert := (.split 0 2 l93 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l94 (.split 0 8 l95 (.split 0 9 l66 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l96 (.dead 0)))))))))))
def d39 : Cert := (.split 7 0 l73 (.split 7 2 l104 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l105 (.split 7 9 l77 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l106 (.dead 7)))))))))))
def d43 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d28 (.split 11 8 d39 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d58 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l113 (.split 11 8 l114 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d59 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d43 (.split 8 7 l84 (.split 8 9 l85 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d58 (.dead 8)))))))))))
def d81 : Cert := (.split 0 2 l93 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l94 (.split 0 8 l95 (.split 0 9 l66 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l96 (.dead 0)))))))))))
def d92 : Cert := (.split 7 0 l73 (.split 7 2 l104 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l105 (.split 7 9 l77 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l106 (.dead 7)))))))))))
def d96 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d81 (.split 11 8 d92 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d111 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l113 (.split 11 8 l114 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d112 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d96 (.split 8 7 l84 (.split 8 9 l85 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d111 (.dead 8)))))))))))
def d118 : Cert := (.split 4 0 l8 (.split 4 1 d59 (.split 4 2 l9 (.split 4 3 l69 (.split 4 6 d112 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l61 (.split 4 11 l12 (.split 4 12 l70 (.dead 4)))))))))))
def d150 : Cert := (.split 0 2 l93 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l118 (.split 0 8 l150 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l96 (.dead 0)))))))))))
def d155 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d150 (.split 11 8 l104 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d178 : Cert := (.split 0 2 l93 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l118 (.split 0 8 l150 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l96 (.dead 0)))))))))))
def d183 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d178 (.split 11 8 l106 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d184 : Cert := (.split 7 0 l128 (.split 7 2 d155 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l133 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d183 (.dead 7)))))))))))
def d203 : Cert := (.split 0 2 l93 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l118 (.split 0 8 l150 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l96 (.dead 0)))))))))))
def d208 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d203 (.split 11 8 l104 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d231 : Cert := (.split 0 2 l93 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l118 (.split 0 8 l150 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l96 (.dead 0)))))))))))
def d236 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d231 (.split 11 8 l106 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d237 : Cert := (.split 7 0 l128 (.split 7 2 d208 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l133 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d236 (.dead 7)))))))))))
def d243 : Cert := (.split 4 0 l8 (.split 4 1 d184 (.split 4 2 l9 (.split 4 3 l122 (.split 4 6 d237 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l61 (.split 4 11 l12 (.split 4 12 (.leaf [1,3,5,6] [0,2,4,7,8,12] [7,3,4,5,12,6,1,8,2,0,0,0,0]) (.dead 4)))))))))))
def d244 : Cert := (.split 8 0 l136 (.split 8 3 l137 (.split 8 4 l138 (.split 8 5 l139 (.split 8 6 l140 (.split 8 7 l141 (.split 8 9 l142 (.split 8 10 l143 (.split 8 11 l144 (.split 8 12 d243 (.dead 8)))))))))))
def d254 : Cert := (.split 6 1 d244 (.split 6 2 l17 (.split 6 3 l125 (.split 6 4 l18 (.split 6 5 l126 (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l62 (.split 6 10 l21 (.split 6 11 l127 (.dead 6)))))))))))
def d255 : Cert := (.split 2 0 l48 (.split 2 1 l49 (.split 2 5 l50 (.split 2 6 d118 (.split 2 7 l51 (.split 2 8 l52 (.split 2 9 l53 (.split 2 10 l54 (.split 2 11 l55 (.split 2 12 d254 (.dead 2)))))))))))
def d279 : Cert := (.split 0 2 l153 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l154 (.split 0 8 l155 (.split 0 9 l66 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l156 (.dead 0)))))))))))
def d290 : Cert := (.split 7 0 l73 (.split 7 2 l163 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l164 (.split 7 9 l77 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l165 (.dead 7)))))))))))
def d294 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d279 (.split 11 8 d290 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d309 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l113 (.split 11 8 l114 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d310 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d294 (.split 8 7 l84 (.split 8 9 l85 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d309 (.dead 8)))))))))))
def d332 : Cert := (.split 0 2 l153 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l154 (.split 0 8 l155 (.split 0 9 l66 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l156 (.dead 0)))))))))))
def d343 : Cert := (.split 7 0 l73 (.split 7 2 l163 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l164 (.split 7 9 l77 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l165 (.dead 7)))))))))))
def d347 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d332 (.split 11 8 d343 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d362 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l113 (.split 11 8 l114 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d363 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d347 (.split 8 7 l84 (.split 8 9 l85 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d362 (.dead 8)))))))))))
def d369 : Cert := (.split 4 0 l8 (.split 4 1 d310 (.split 4 2 l9 (.split 4 3 l69 (.split 4 6 d363 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l61 (.split 4 11 l12 (.split 4 12 l70 (.dead 4)))))))))))
def d401 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l169 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d406 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d401 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d429 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l169 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d434 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d429 (.split 11 8 l165 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d435 : Cert := (.split 7 0 l128 (.split 7 2 d406 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l133 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d434 (.dead 7)))))))))))
def d454 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l169 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d459 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d454 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d482 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l169 (.split 0 9 l119 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d487 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d482 (.split 11 8 l165 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d488 : Cert := (.split 7 0 l128 (.split 7 2 d459 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l133 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d487 (.dead 7)))))))))))
def d494 : Cert := (.split 4 0 l8 (.split 4 1 d435 (.split 4 2 l9 (.split 4 3 l122 (.split 4 6 d488 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l61 (.split 4 11 l12 (.split 4 12 l166 (.dead 4)))))))))))
def d495 : Cert := (.split 8 0 l136 (.split 8 3 l137 (.split 8 4 l138 (.split 8 5 l139 (.split 8 6 l140 (.split 8 7 l141 (.split 8 9 l142 (.split 8 10 l143 (.split 8 11 l144 (.split 8 12 d494 (.dead 8)))))))))))
def d505 : Cert := (.split 6 1 d495 (.split 6 2 l17 (.split 6 3 l125 (.split 6 4 l18 (.split 6 5 l126 (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l62 (.split 6 10 l21 (.split 6 11 l127 (.dead 6)))))))))))
def d506 : Cert := (.split 2 0 l48 (.split 2 1 l49 (.split 2 5 l50 (.split 2 6 d369 (.split 2 7 l51 (.split 2 8 l52 (.split 2 9 l53 (.split 2 10 l54 (.split 2 11 l55 (.split 2 12 d505 (.dead 2)))))))))))
def d514 : Cert := (.split 1 0 (.leaf [0,1] [3,4,5,6,12] [1,0,0,4,5,6,12,0,0,0,0,0,3]) (.split 1 3 d255 (.split 1 4 d506 (.split 1 5 (.leaf [0,1,5,11] [3,4,6,10,12] [1,5,0,4,10,11,12,0,0,0,6,0,3]) (.split 1 6 l0 (.split 1 7 (.leaf [1,7] [3,4,5,6,12] [0,7,0,4,5,6,12,1,0,0,0,0,3]) (.split 1 8 (.leaf [1,8] [3,4,5,6,12] [0,8,0,4,5,6,12,0,1,0,0,0,3]) (.split 1 10 l1 (.split 1 11 (.leaf [0,1,11] [3,4,5,6,12] [1,11,0,4,5,6,12,0,0,0,0,0,3]) (.split 1 12 l2 (.dead 1)))))))))))
def d522 : Cert := (.split 9 0 (.leaf [0,1,9] [3,4,5,6,12] [1,9,0,4,5,6,12,0,0,0,0,0,3]) (.split 9 1 l22 (.split 9 4 d514 (.split 9 5 l57 (.split 9 6 l23 (.split 9 7 (.leaf [1,7,9] [3,4,5,6,12] [0,9,0,4,5,6,12,1,0,7,0,0,3]) (.split 9 8 (.leaf [1,8,9] [3,4,5,6,12] [0,9,0,4,5,6,12,0,1,8,0,0,3]) (.split 9 10 l24 (.split 9 11 (.leaf [0,1,9,11] [3,4,5,6,12] [1,9,0,4,5,6,12,0,0,11,0,0,3]) (.split 9 12 l25 (.dead 9)))))))))))
def d534 : Cert := (.split 3 0 l183 (.split 3 1 l3 (.split 3 2 l184 (.split 3 6 l4 (.split 3 7 l185 (.split 3 8 l186 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l187 (.split 3 12 l7 (.dead 3)))))))))))
def d563 : Cert := (.split 0 2 l153 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l154 (.split 0 8 l155 (.split 0 9 l206 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l156 (.dead 0)))))))))))
def d574 : Cert := (.split 7 0 l73 (.split 7 2 l163 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l164 (.split 7 9 l209 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l165 (.dead 7)))))))))))
def d578 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d563 (.split 11 8 d574 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d593 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l221 (.split 11 8 l222 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d594 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d578 (.split 8 7 l84 (.split 8 9 l210 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d593 (.dead 8)))))))))))
def d616 : Cert := (.split 0 2 l153 (.split 0 3 l63 (.split 0 4 l64 (.split 0 5 l65 (.split 0 6 l154 (.split 0 8 l155 (.split 0 9 l206 (.split 0 10 l67 (.split 0 11 l68 (.split 0 12 l156 (.dead 0)))))))))))
def d627 : Cert := (.split 7 0 l73 (.split 7 2 l163 (.split 7 3 l74 (.split 7 4 l75 (.split 7 5 l76 (.split 7 6 l164 (.split 7 9 l209 (.split 7 10 l78 (.split 7 11 l79 (.split 7 12 l165 (.dead 7)))))))))))
def d631 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 d616 (.split 11 8 d627 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d646 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l88 (.split 11 5 l34 (.split 11 7 l221 (.split 11 8 l222 (.split 11 9 l35 (.split 11 10 l89 (.split 11 12 l36 (.dead 11)))))))))))
def d647 : Cert := (.split 8 0 l80 (.split 8 3 l81 (.split 8 4 l82 (.split 8 5 l83 (.split 8 6 d631 (.split 8 7 l84 (.split 8 9 l210 (.split 8 10 l86 (.split 8 11 l87 (.split 8 12 d646 (.dead 8)))))))))))
def d653 : Cert := (.split 4 0 l8 (.split 4 1 d594 (.split 4 2 l9 (.split 4 3 l69 (.split 4 6 d647 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 (.leaf [0,1,2,6] [3,4,9] [1,2,6,4,9,0,0,0,0,3]) (.split 4 11 l12 (.split 4 12 (.leaf [0,1,2,6] [3,4,9,12] [1,2,6,4,12,0,0,0,0,3,0,0,9]) (.dead 4)))))))))))
def d676 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d692 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5,7] [7,9,4,11,5,0,1,2,0,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l264 (.split 5 8 l168 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d694 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d676 (.split 3 6 l4 (.split 3 7 l258 (.split 3 8 l167 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d692 (.split 3 12 l7 (.dead 3)))))))))))
def d717 : Cert := (.split 3 0 (.leaf [0,1,3,9] [2,4,5,7,8,11] [1,9,4,0,5,11,0,8,2,3,0,7]) (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l167 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d732 : Cert := (.split 5 0 (.leaf [1,6,9,11] [0,2,4,5,7] [7,9,4,0,5,0,1,2,0,11,0,6]) (.split 5 1 l13 (.split 5 2 (.leaf [1,2,3,5] [0,4,6,9,10,11] [9,2,3,5,10,2,0,0,0,11,6,0]) (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 (.leaf [0,1,9,11] [2,4,5,7] [1,9,4,0,5,7,0,2,0,11,0,0]) (.split 5 8 l168 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d734 : Cert := (.split 9 0 l214 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d717 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d732 (.split 9 12 l25 (.dead 9)))))))))))
def d738 : Cert := (.split 0 2 l153 (.split 0 3 l223 (.split 0 4 l224 (.split 0 5 l225 (.split 0 6 l226 (.split 0 8 l266 (.split 0 9 d734 (.split 0 10 l227 (.split 0 11 l228 (.split 0 12 l229 (.dead 0)))))))))))
def d743 : Cert := (.split 11 1 l32 (.split 11 2 d694 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 d738 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d761 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d777 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5] [2,9,4,11,5,0,1,0,0,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l276 (.split 5 8 (.leaf [1,3,5,8,9] [0,2,4,6,10] [2,9,4,5,10,8,0,0,1,3,6]) (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d779 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d761 (.split 3 6 l4 (.split 3 7 l274 (.split 3 8 (.leaf [1,3,8,9] [0,2,4,5,6] [2,9,4,8,5,6,0,0,1,3]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d777 (.split 3 12 l7 (.dead 3)))))))))))
def d788 : Cert := (.split 11 1 l32 (.split 11 2 d779 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l153 (.split 11 8 l158 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d806 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d822 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5,8] [8,9,4,11,5,0,1,0,2,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l280 (.split 5 8 l283 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d824 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d806 (.split 3 6 l4 (.split 3 7 l279 (.split 3 8 l281 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d822 (.split 3 12 l7 (.dead 3)))))))))))
def d842 : Cert := (.split 3 0 (.leaf [0,1,3,9] [2,4,5,8,11] [1,9,4,0,5,11,0,0,2,3,0,8]) (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l279 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d857 : Cert := (.split 5 0 (.leaf [1,6,9,11] [0,2,4,5,8] [8,9,4,0,5,0,1,0,2,11,0,6]) (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l280 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d859 : Cert := (.split 9 0 l215 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d842 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d857 (.split 9 12 l25 (.dead 9)))))))))))
def d863 : Cert := (.split 11 1 l32 (.split 11 2 d824 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l266 (.split 11 8 d859 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d875 : Cert := (.split 11 1 l32 (.split 11 2 l259 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l214 (.split 11 8 l215 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d888 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d903 : Cert := (.split 5 0 l298 (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d905 : Cert := (.split 9 0 d875 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d888 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d903 (.split 9 12 l25 (.dead 9)))))))))))
def d918 : Cert := (.split 11 1 l32 (.split 11 2 l259 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l214 (.split 11 8 l215 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d931 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d946 : Cert := (.split 5 0 l298 (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d948 : Cert := (.split 9 0 d918 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d931 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d946 (.split 9 12 l25 (.dead 9)))))))))))
def d964 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d971 : Cert := (.split 9 0 (.leaf [1,2,3,5,6] [0,4,9] [9,2,3,5,9,6,1,0,0,0]) (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d964 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 (.leaf [1,2,3,5,6] [0,4,9,11] [9,2,3,5,9,6,1,0,0,11,0,0]) (.split 9 12 l25 (.dead 9)))))))))))
def d974 : Cert := (.split 4 0 l8 (.split 4 1 d905 (.split 4 2 l9 (.split 4 3 l230 (.split 4 6 d948 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 d971 (.split 4 11 l12 (.split 4 12 l166 (.dead 4)))))))))))
def d978 : Cert := (.split 0 2 d788 (.split 0 3 l223 (.split 0 4 l224 (.split 0 5 l225 (.split 0 6 l226 (.split 0 8 d863 (.split 0 9 d974 (.split 0 10 l227 (.split 0 11 l228 (.split 0 12 l229 (.dead 0)))))))))))
def d982 : Cert := (.split 7 0 l236 (.split 7 2 d743 (.split 7 3 l237 (.split 7 4 l238 (.split 7 5 l239 (.split 7 6 l240 (.split 7 9 d978 (.split 7 10 l241 (.split 7 11 l242 (.split 7 12 l243 (.dead 7)))))))))))
def d1003 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d1019 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5,7] [7,9,4,11,5,0,9,2,0,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l264 (.split 5 8 l283 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1021 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d1003 (.split 3 6 l4 (.split 3 7 l258 (.split 3 8 l281 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1019 (.split 3 12 l7 (.dead 3)))))))))))
def d1044 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1059 : Cert := (.split 5 0 (.leaf [1,6,9,11] [0,2,4,5,7] [7,9,4,0,5,0,9,2,0,11,0,6]) (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1061 : Cert := (.split 9 0 l214 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d1044 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d1059 (.split 9 12 l25 (.dead 9)))))))))))
def d1065 : Cert := (.split 0 2 l153 (.split 0 3 l223 (.split 0 4 l224 (.split 0 5 l225 (.split 0 6 l226 (.split 0 8 l266 (.split 0 9 d1061 (.split 0 10 l227 (.split 0 11 l228 (.split 0 12 l229 (.dead 0)))))))))))
def d1070 : Cert := (.split 11 1 l32 (.split 11 2 d1021 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 d1065 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d1088 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d1104 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5] [2,9,4,11,5,0,9,0,0,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l276 (.split 5 8 l283 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1106 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d1088 (.split 3 6 l4 (.split 3 7 l274 (.split 3 8 l281 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1104 (.split 3 12 l7 (.dead 3)))))))))))
def d1115 : Cert := (.split 11 1 l32 (.split 11 2 d1106 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l153 (.split 11 8 l158 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d1133 : Cert := (.split 9 0 l259 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 l260 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 l261 (.split 9 12 l25 (.dead 9)))))))))))
def d1149 : Cert := (.split 5 0 (.leaf [1,3,6,9,11] [0,2,4,5,8] [8,9,4,11,5,0,9,0,2,3,0,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l280 (.split 5 8 l283 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1151 : Cert := (.split 3 0 l257 (.split 3 1 l3 (.split 3 2 d1133 (.split 3 6 l4 (.split 3 7 l279 (.split 3 8 l281 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1149 (.split 3 12 l7 (.dead 3)))))))))))
def d1169 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l279 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1184 : Cert := (.split 5 0 (.leaf [1,6,9,11] [0,2,4,5,8] [8,9,4,0,5,0,9,0,2,11,0,6]) (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1186 : Cert := (.split 9 0 l215 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d1169 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d1184 (.split 9 12 l25 (.dead 9)))))))))))
def d1190 : Cert := (.split 11 1 l32 (.split 11 2 d1151 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l266 (.split 11 8 d1186 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d1202 : Cert := (.split 11 1 l32 (.split 11 2 l259 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l214 (.split 11 8 l215 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d1215 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1230 : Cert := (.split 5 0 l309 (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1232 : Cert := (.split 9 0 d1202 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d1215 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d1230 (.split 9 12 l25 (.dead 9)))))))))))
def d1245 : Cert := (.split 11 1 l32 (.split 11 2 l259 (.split 11 3 l33 (.split 11 4 l253 (.split 11 5 l34 (.split 11 7 l214 (.split 11 8 l215 (.split 11 9 l35 (.split 11 10 l254 (.split 11 12 l36 (.dead 11)))))))))))
def d1258 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1273 : Cert := (.split 5 0 l309 (.split 5 1 l13 (.split 5 2 l288 (.split 5 3 l14 (.split 5 4 l231 (.split 5 7 l299 (.split 5 8 l289 (.split 5 9 l15 (.split 5 10 l232 (.split 5 12 l16 (.dead 5)))))))))))
def d1275 : Cert := (.split 9 0 d1245 (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d1258 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 d1273 (.split 9 12 l25 (.dead 9)))))))))))
def d1291 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l260 (.split 3 6 l4 (.split 3 7 l267 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1298 : Cert := (.split 9 0 (.leaf [1,2,3,5,6,12] [0,4,9] [9,2,3,5,9,6,12,0,0,0,0,0,1]) (.split 9 1 l22 (.split 9 4 l205 (.split 9 5 d1291 (.split 9 6 l23 (.split 9 7 l255 (.split 9 8 l256 (.split 9 10 l24 (.split 9 11 (.leaf [1,2,3,5,6,12] [0,4,9,11] [9,2,3,5,9,6,12,0,0,11,0,0,1]) (.split 9 12 l25 (.dead 9)))))))))))
def d1301 : Cert := (.split 4 0 l8 (.split 4 1 d1232 (.split 4 2 l9 (.split 4 3 l230 (.split 4 6 d1275 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 d1298 (.split 4 11 l12 (.split 4 12 l301 (.dead 4)))))))))))
def d1305 : Cert := (.split 0 2 d1115 (.split 0 3 l223 (.split 0 4 l224 (.split 0 5 l225 (.split 0 6 l226 (.split 0 8 d1190 (.split 0 9 d1301 (.split 0 10 l227 (.split 0 11 l228 (.split 0 12 l229 (.dead 0)))))))))))
def d1309 : Cert := (.split 7 0 l236 (.split 7 2 d1070 (.split 7 3 l237 (.split 7 4 l238 (.split 7 5 l239 (.split 7 6 l240 (.split 7 9 d1305 (.split 7 10 l241 (.split 7 11 l242 (.split 7 12 l243 (.dead 7)))))))))))
def d1312 : Cert := (.split 6 1 d982 (.split 6 2 l17 (.split 6 3 (.leaf [1,2,9] [3,4,5,6] [0,2,9,4,5,6,3,0,0,2]) (.split 6 4 l18 (.split 6 5 (.leaf [1,2,9] [4,5,6] [0,2,9,0,5,6,5,0,0,2]) (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 d1309 (.split 6 10 l21 (.split 6 11 (.leaf [1,2,9] [4,5,6,11] [0,2,9,0,5,6,11,0,0,2,0,6]) (.dead 6)))))))))))
def d1316 : Cert := (.split 8 0 l244 (.split 8 3 l245 (.split 8 4 l246 (.split 8 5 l247 (.split 8 6 l248 (.split 8 7 l249 (.split 8 9 d1312 (.split 8 10 l250 (.split 8 11 l251 (.split 8 12 l252 (.dead 8)))))))))))
def d1345 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l312 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d1350 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d1345 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d1373 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l312 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d1378 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d1373 (.split 11 8 l165 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d1379 : Cert := (.split 7 0 l128 (.split 7 2 d1350 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l315 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d1378 (.dead 7)))))))))))
def d1398 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l312 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d1403 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d1398 (.split 11 8 l163 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d1426 : Cert := (.split 0 2 l153 (.split 0 3 l115 (.split 0 4 l116 (.split 0 5 l117 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l312 (.split 0 10 l120 (.split 0 11 l121 (.split 0 12 l156 (.dead 0)))))))))))
def d1431 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l145 (.split 11 5 l34 (.split 11 7 d1426 (.split 11 8 l165 (.split 11 9 l35 (.split 11 10 l146 (.split 11 12 l36 (.dead 11)))))))))))
def d1432 : Cert := (.split 7 0 l128 (.split 7 2 d1403 (.split 7 3 l129 (.split 7 4 l130 (.split 7 5 l131 (.split 7 6 l132 (.split 7 9 l315 (.split 7 10 l134 (.split 7 11 l135 (.split 7 12 d1431 (.dead 7)))))))))))
def d1438 : Cert := (.split 4 0 l8 (.split 4 1 d1379 (.split 4 2 l9 (.split 4 3 l122 (.split 4 6 d1432 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 (.leaf [1,2,12] [3,4,9] [0,2,12,4,9,0,0,0,0,3,0,0,1]) (.split 4 11 l12 (.split 4 12 l166 (.dead 4)))))))))))
def d1439 : Cert := (.split 8 0 l136 (.split 8 3 l137 (.split 8 4 l138 (.split 8 5 l139 (.split 8 6 l140 (.split 8 7 l141 (.split 8 9 (.leaf [1,2,12] [0,3,4,5,6,7,8,9] [7,2,12,4,5,6,0,8,9,3,0,0,1]) (.split 8 10 l143 (.split 8 11 l144 (.split 8 12 d1438 (.dead 8)))))))))))
def d1449 : Cert := (.split 6 1 d1439 (.split 6 2 l17 (.split 6 3 l125 (.split 6 4 l18 (.split 6 5 l126 (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 (.leaf [1,2,12] [3,4,5,6,9] [0,2,12,4,5,6,9,0,0,3,0,0,1]) (.split 6 10 l21 (.split 6 11 l127 (.dead 6)))))))))))
def d1450 : Cert := (.split 2 0 (.leaf [0,1,2] [3,4,5,6,9,12] [1,2,0,4,5,6,12,0,0,3,0,0,9]) (.split 2 1 (.leaf [1,2] [3,4,5,6,9,12] [0,2,1,4,5,6,12,0,0,3,0,0,9]) (.split 2 5 (.leaf [0,1,2,5,11] [3,4,6,9,10,12] [1,2,5,4,10,11,12,0,0,3,6,0,9]) (.split 2 6 d653 (.split 2 7 (.leaf [1,2,7] [3,4,5,6,9,12] [0,2,7,4,5,6,12,1,0,3,0,0,9]) (.split 2 8 (.leaf [1,2,8] [3,4,5,6,9,12] [0,2,8,4,5,6,12,0,1,3,0,0,9]) (.split 2 9 d1316 (.split 2 10 (.leaf [1,2,10] [3,4,5,6,9,12] [0,2,10,4,5,6,12,0,0,3,1,0,9]) (.split 2 11 (.leaf [0,1,2,11] [3,4,5,6,9,12] [1,2,11,4,5,6,12,0,0,3,0,0,9]) (.split 2 12 d1449 (.dead 2)))))))))))
def d1458 : Cert := (.split 1 0 (.leaf [0,1] [2,4,5,6,9,12] [1,0,4,0,5,6,12,0,0,2,0,0,9]) (.split 1 3 (.leaf [0,1,3,5,11] [2,4,6,9,10,12] [1,3,4,5,10,11,12,0,0,2,6,0,9]) (.split 1 4 d1450 (.split 1 5 (.leaf [0,1,5,11] [2,4,6,9,10,12] [1,5,4,0,10,11,12,0,0,2,6,0,9]) (.split 1 6 l0 (.split 1 7 (.leaf [1,7] [2,4,5,6,9,12] [0,7,4,0,5,6,12,1,0,2,0,0,9]) (.split 1 8 (.leaf [1,8] [2,4,5,6,9,12] [0,8,4,0,5,6,12,0,1,2,0,0,9]) (.split 1 10 l1 (.split 1 11 (.leaf [0,1,11] [2,4,5,6,9,12] [1,11,4,0,5,6,12,0,0,2,0,0,9]) (.split 1 12 l2 (.dead 1)))))))))))
def d1478 : Cert := (.split 5 0 l330 (.split 5 1 l13 (.split 5 2 l331 (.split 5 3 l14 (.split 5 4 (.leaf [0,1,2,3,11] [4,5] [1,2,3,11,5,4,0,0,0,0,0,0]) (.split 5 7 l332 (.split 5 8 l333 (.split 5 9 l15 (.split 5 10 l338 (.split 5 12 l16 (.dead 5)))))))))))
def d1480 : Cert := (.split 3 0 (.leaf [0,1,2,3] [4,5,6,11,12] [1,2,3,0,5,6,12,0,0,0,0,6,11]) (.split 3 1 l3 (.split 3 2 (.leaf [1,2,3] [4,5,6,11,12] [0,2,3,2,5,6,12,0,0,0,0,6,11]) (.split 3 6 l4 (.split 3 7 (.leaf [1,2,3,7] [4,5,6,11,12] [0,2,3,7,5,6,12,1,0,0,0,6,11]) (.split 3 8 (.leaf [1,2,3,8] [4,5,6,11,12] [0,2,3,8,5,6,12,0,1,0,0,6,11]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1478 (.split 3 12 l7 (.dead 3)))))))))))
def d1481 : Cert := (.split 12 2 l37 (.split 12 3 d522 (.split 12 4 l38 (.split 12 5 d534 (.split 12 6 l39 (.split 12 7 l40 (.split 12 8 l41 (.split 12 9 d1458 (.split 12 10 l42 (.split 12 11 d1480 (.dead 12)))))))))))
def d1513 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l382 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1524 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l384 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1536 : Cert := (.split 3 0 l385 (.split 3 1 l3 (.split 3 2 l90 (.split 3 6 l4 (.split 3 7 l386 (.split 3 8 l387 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 (.leaf [1,3,10,11] [0,4,5,6,7,8] [7,3,0,11,5,6,0,8,6,0,3,10]) (.split 3 12 l7 (.dead 3)))))))))))
def d1538 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1513 (.split 11 8 d1524 (.split 11 9 l35 (.split 11 10 d1536 (.split 11 12 l36 (.dead 11)))))))))))
def d1556 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l382 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1567 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l384 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1579 : Cert := (.split 3 0 l385 (.split 3 1 l3 (.split 3 2 l389 (.split 3 6 l4 (.split 3 7 l386 (.split 3 8 l387 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l392 (.split 3 12 l7 (.dead 3)))))))))))
def d1581 : Cert := (.split 11 1 l32 (.split 11 2 l391 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1556 (.split 11 8 d1567 (.split 11 9 l35 (.split 11 10 d1579 (.split 11 12 l36 (.dead 11)))))))))))
def d1600 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l382 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1611 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l384 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1623 : Cert := (.split 3 0 l385 (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 l386 (.split 3 8 l387 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l392 (.split 3 12 l7 (.dead 3)))))))))))
def d1625 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1600 (.split 11 8 d1611 (.split 11 9 l35 (.split 11 10 d1623 (.split 11 12 l36 (.dead 11)))))))))))
def d1637 : Cert := (.split 3 0 (.leaf [0,1,3] [4,5,6] [1,3,0,0,5,6,5]) (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 (.leaf [1,3,7] [4,5,6] [0,3,0,7,5,6,5,1]) (.split 3 8 (.leaf [1,3,8] [4,5,6] [0,3,0,8,5,6,5,0,1]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l339 (.split 3 12 l7 (.dead 3)))))))))))
def d1660 : Cert := (.split 5 0 (.leaf [0,1,3,5] [4,6,10,11] [1,3,0,5,10,0,11,0,0,0,6,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l367 (.split 5 7 (.leaf [1,3,5,7] [4,6,10,11] [0,3,0,5,10,7,11,1,0,0,6,6]) (.split 5 8 (.leaf [1,3,5,8] [4,6,10,11] [0,3,0,5,10,8,11,0,1,0,6,6]) (.split 5 9 l15 (.split 5 10 l338 (.split 5 12 l16 (.dead 5)))))))))))
def d1662 : Cert := (.split 3 0 (.leaf [0,1,3] [4,5,6,11] [1,3,0,0,5,6,11,0,0,0,0,6]) (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 (.leaf [1,3,7] [4,5,6,11] [0,3,0,7,5,6,11,1,0,0,0,6]) (.split 3 8 (.leaf [1,3,8] [4,5,6,11] [0,3,0,8,5,6,11,0,1,0,0,6]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1660 (.split 3 12 l7 (.dead 3)))))))))))
def d1663 : Cert := (.split 6 1 l393 (.split 6 2 l17 (.split 6 3 d1625 (.split 6 4 l18 (.split 6 5 d1637 (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l62 (.split 6 10 l21 (.split 6 11 d1662 (.dead 6)))))))))))
def d1664 : Cert := (.split 8 0 l374 (.split 8 3 l375 (.split 8 4 l376 (.split 8 5 l377 (.split 8 6 d1538 (.split 8 7 l378 (.split 8 9 l379 (.split 8 10 d1581 (.split 8 11 l380 (.split 8 12 d1663 (.dead 8)))))))))))
def d1680 : Cert := (.split 3 0 l183 (.split 3 1 l3 (.split 3 2 l184 (.split 3 6 l4 (.split 3 7 l185 (.split 3 8 l186 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l187 (.split 3 12 l7 (.dead 3)))))))))))
def d1696 : Cert := (.split 5 0 l330 (.split 5 1 l13 (.split 5 2 l331 (.split 5 3 l14 (.split 5 4 l367 (.split 5 7 l332 (.split 5 8 l333 (.split 5 9 l15 (.split 5 10 (.leaf [1,3,5,10] [0,2,4,6,7,8] [7,3,4,5,6,10,0,8,2,0,3]) (.split 5 12 l16 (.dead 5)))))))))))
def d1697 : Cert := (.split 12 2 l37 (.split 12 3 l412 (.split 12 4 l38 (.split 12 5 d1680 (.split 12 6 l39 (.split 12 7 l40 (.split 12 8 l41 (.split 12 9 l205 (.split 12 10 l42 (.split 12 11 d1696 (.dead 12)))))))))))
def d1712 : Cert := (.split 6 1 l166 (.split 6 2 l17 (.split 6 3 (.leaf [1,3,5,6] [0,2,4,7,8,12] [7,3,4,5,12,6,3,8,2,0,0,0,0]) (.split 6 4 l18 (.split 6 5 (.leaf [1,3,5,6] [0,2,4,7,8,12] [7,3,4,5,12,6,5,8,2,0,0,0,0]) (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l301 (.split 6 10 l21 (.split 6 11 (.leaf [1,3,5,6,11] [0,2,4,7,8,12] [7,3,4,5,12,6,11,8,2,0,0,6,0]) (.dead 6)))))))))))
def d1713 : Cert := (.split 4 0 l8 (.split 4 1 d1664 (.split 4 2 l9 (.split 4 3 l365 (.split 4 6 d1697 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l366 (.split 4 11 l12 (.split 4 12 d1712 (.dead 4)))))))))))
def d1734 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l419 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1745 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l421 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1757 : Cert := (.split 3 0 l422 (.split 3 1 l3 (.split 3 2 l90 (.split 3 6 l4 (.split 3 7 l423 (.split 3 8 l424 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 (.leaf [1,2,3,10,11] [0,4,5,6,7,8] [7,2,3,11,5,6,0,8,6,0,3,10]) (.split 3 12 l7 (.dead 3)))))))))))
def d1759 : Cert := (.split 11 1 l32 (.split 11 2 l92 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1734 (.split 11 8 d1745 (.split 11 9 l35 (.split 11 10 d1757 (.split 11 12 l36 (.dead 11)))))))))))
def d1777 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l419 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1788 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l421 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1800 : Cert := (.split 3 0 l422 (.split 3 1 l3 (.split 3 2 l389 (.split 3 6 l4 (.split 3 7 l423 (.split 3 8 l424 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l426 (.split 3 12 l7 (.dead 3)))))))))))
def d1802 : Cert := (.split 11 1 l32 (.split 11 2 l391 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1777 (.split 11 8 d1788 (.split 11 9 l35 (.split 11 10 d1800 (.split 11 12 l36 (.dead 11)))))))))))
def d1821 : Cert := (.split 0 2 l153 (.split 0 3 l360 (.split 0 4 l361 (.split 0 5 l362 (.split 0 6 l154 (.split 0 8 l266 (.split 0 9 l363 (.split 0 10 l419 (.split 0 11 l364 (.split 0 12 l156 (.dead 0)))))))))))
def d1832 : Cert := (.split 7 0 l368 (.split 7 2 l163 (.split 7 3 l369 (.split 7 4 l370 (.split 7 5 l371 (.split 7 6 l164 (.split 7 9 l372 (.split 7 10 l421 (.split 7 11 l373 (.split 7 12 l165 (.dead 7)))))))))))
def d1844 : Cert := (.split 3 0 l422 (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 l423 (.split 3 8 l424 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l426 (.split 3 12 l7 (.dead 3)))))))))))
def d1846 : Cert := (.split 11 1 l32 (.split 11 2 l112 (.split 11 3 l33 (.split 11 4 l381 (.split 11 5 l34 (.split 11 7 d1821 (.split 11 8 d1832 (.split 11 9 l35 (.split 11 10 d1844 (.split 11 12 l36 (.dead 11)))))))))))
def d1858 : Cert := (.split 3 0 (.leaf [0,1,2,3] [4,5,6] [1,2,3,0,5,6,5]) (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 (.leaf [1,2,3,7] [4,5,6] [0,2,3,7,5,6,5,1]) (.split 3 8 (.leaf [1,2,3,8] [4,5,6] [0,2,3,8,5,6,5,0,1]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l339 (.split 3 12 l7 (.dead 3)))))))))))
def d1881 : Cert := (.split 5 0 (.leaf [0,1,2,3,5] [4,6,10,11] [1,2,3,5,10,0,11,0,0,0,6,6]) (.split 5 1 l13 (.split 5 2 l263 (.split 5 3 l14 (.split 5 4 l367 (.split 5 7 (.leaf [1,2,3,5,7] [4,6,10,11] [0,2,3,5,10,7,11,1,0,0,6,6]) (.split 5 8 (.leaf [1,2,3,5,8] [4,6,10,11] [0,2,3,5,10,8,11,0,1,0,6,6]) (.split 5 9 l15 (.split 5 10 l338 (.split 5 12 l16 (.dead 5)))))))))))
def d1883 : Cert := (.split 3 0 (.leaf [0,1,2,3] [4,5,6,11] [1,2,3,0,5,6,11,0,0,0,0,6]) (.split 3 1 l3 (.split 3 2 l107 (.split 3 6 l4 (.split 3 7 (.leaf [1,2,3,7] [4,5,6,11] [0,2,3,7,5,6,11,1,0,0,0,6]) (.split 3 8 (.leaf [1,2,3,8] [4,5,6,11] [0,2,3,8,5,6,11,0,1,0,0,6]) (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 d1881 (.split 3 12 l7 (.dead 3)))))))))))
def d1884 : Cert := (.split 6 1 l393 (.split 6 2 l17 (.split 6 3 d1846 (.split 6 4 l18 (.split 6 5 d1858 (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l62 (.split 6 10 l21 (.split 6 11 d1883 (.dead 6)))))))))))
def d1885 : Cert := (.split 8 0 l374 (.split 8 3 l375 (.split 8 4 l376 (.split 8 5 l377 (.split 8 6 d1759 (.split 8 7 l378 (.split 8 9 l379 (.split 8 10 d1802 (.split 8 11 l380 (.split 8 12 d1884 (.dead 8)))))))))))
def d1901 : Cert := (.split 3 0 l183 (.split 3 1 l3 (.split 3 2 l184 (.split 3 6 l4 (.split 3 7 l185 (.split 3 8 l186 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l187 (.split 3 12 l7 (.dead 3)))))))))))
def d1917 : Cert := (.split 5 0 l330 (.split 5 1 l13 (.split 5 2 l331 (.split 5 3 l14 (.split 5 4 l367 (.split 5 7 l332 (.split 5 8 l333 (.split 5 9 l15 (.split 5 10 (.leaf [1,3,5,9,10] [0,2,4,6,7,8] [7,9,4,5,6,10,0,8,2,3,3]) (.split 5 12 l16 (.dead 5)))))))))))
def d1918 : Cert := (.split 12 2 l37 (.split 12 3 l412 (.split 12 4 l38 (.split 12 5 d1901 (.split 12 6 l39 (.split 12 7 l40 (.split 12 8 l41 (.split 12 9 l205 (.split 12 10 l42 (.split 12 11 d1917 (.dead 12)))))))))))
def d1933 : Cert := (.split 6 1 l166 (.split 6 2 l17 (.split 6 3 (.leaf [1,3,5,6,9] [0,2,4,7,8,12] [7,9,4,5,12,6,3,8,2,3,0,0,0]) (.split 6 4 l18 (.split 6 5 (.leaf [1,3,5,6,9] [0,2,4,7,8,12] [7,9,4,5,12,6,5,8,2,3,0,0,0]) (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 l301 (.split 6 10 l21 (.split 6 11 (.leaf [1,3,5,6,9,11] [0,2,4,7,8,12] [7,9,4,5,12,6,11,8,2,3,0,6,0]) (.dead 6)))))))))))
def d1934 : Cert := (.split 4 0 l8 (.split 4 1 d1885 (.split 4 2 l9 (.split 4 3 l365 (.split 4 6 d1918 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l366 (.split 4 11 l12 (.split 4 12 d1933 (.dead 4)))))))))))
def d1942 : Cert := (.split 1 0 (.leaf [0,1] [3,4,10] [1,0,0,4,10,0,0,0,0,0,3]) (.split 1 3 d1713 (.split 1 4 d1934 (.split 1 5 (.leaf [0,1,5,6] [3,4,10] [1,5,0,4,10,6,0,0,0,0,3]) (.split 1 6 l0 (.split 1 7 (.leaf [1,7] [3,4,10] [0,7,0,4,10,0,0,1,0,0,3]) (.split 1 8 (.leaf [1,8] [3,4,10] [0,8,0,4,10,0,0,0,1,0,3]) (.split 1 10 l1 (.split 1 11 (.leaf [0,1,11] [3,4,10] [1,11,0,4,10,0,0,0,0,0,3,0]) (.split 1 12 l2 (.dead 1)))))))))))
def d1950 : Cert := (.split 9 0 (.leaf [0,1,9] [3,4,10] [1,9,0,4,10,0,0,0,0,0,3]) (.split 9 1 l22 (.split 9 4 d1942 (.split 9 5 (.leaf [0,1,5,6,9] [3,4,10] [1,9,0,4,10,6,0,0,0,5,3]) (.split 9 6 l23 (.split 9 7 (.leaf [1,7,9] [3,4,10] [0,9,0,4,10,0,0,1,0,7,3]) (.split 9 8 (.leaf [1,8,9] [3,4,10] [0,9,0,4,10,0,0,0,1,8,3]) (.split 9 10 l24 (.split 9 11 (.leaf [0,1,9,11] [3,4,10] [1,9,0,4,10,0,0,0,0,11,3,0]) (.split 9 12 l25 (.dead 9)))))))))))
def d1953 : Cert := (.split 2 0 (.leaf [0,1,2] [3,4,10] [1,2,0,4,10,0,0,0,0,0,3]) (.split 2 1 (.leaf [1,2] [3,4,10] [0,2,1,4,10,0,0,0,0,0,3]) (.split 2 5 (.leaf [0,1,2,5,6] [3,4,10] [1,2,5,4,10,6,0,0,0,0,3]) (.split 2 6 (.leaf [0,1,2,6] [3,4,10] [1,2,6,4,10,0,0,0,0,0,3]) (.split 2 7 (.leaf [1,2,7] [3,4,10] [0,2,7,4,10,0,0,1,0,0,3]) (.split 2 8 (.leaf [1,2,8] [3,4,10] [0,2,8,4,10,0,0,0,1,0,3]) (.split 2 9 (.leaf [1,2,9] [3,4,10] [0,2,9,4,10,0,0,0,0,2,3]) (.split 2 10 d1950 (.split 2 11 (.leaf [0,1,2,11] [3,4,10] [1,2,11,4,10,0,0,0,0,0,3,0]) (.split 2 12 (.leaf [1,2,12] [3,4,10] [0,2,12,4,10,0,0,0,0,0,3,0,1]) (.dead 2)))))))))))
def d1991 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 (.leaf [1,2,3] [0,4,5,6,7,8,9] [7,2,3,2,5,6,0,8,9,5]) (.split 3 6 l4 (.split 3 7 l463 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d1994 : Cert := (.split 12 2 l37 (.split 12 3 l57 (.split 12 4 l38 (.split 12 5 (.leaf [1,2,9] [4,5,6,12] [0,2,9,0,5,6,12,0,0,2,0,0,5]) (.split 12 6 l39 (.split 12 7 l40 (.split 12 8 l41 (.split 12 9 d1991 (.split 12 10 l42 (.split 12 11 (.leaf [1,2,9] [4,5,6,11,12] [0,2,9,0,5,6,12,0,0,2,0,6,11]) (.dead 12)))))))))))
def d2001 : Cert := (.split 9 0 (.leaf [1,2,3,5,6,12] [0,4,7,8,9,10] [7,2,3,5,10,6,12,8,9,0,9,0,1]) (.split 9 1 l22 (.split 9 4 l457 (.split 9 5 d1994 (.split 9 6 l23 (.split 9 7 (.leaf [0,1,2,3,5,6] [4,7,8,9,10] [1,2,3,5,10,6,0,8,9,7,9]) (.split 9 8 (.leaf [0,1,2,3,5,6] [4,8,9,10] [1,2,3,5,10,6,0,0,9,8,9]) (.split 9 10 l24 (.split 9 11 (.leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11] [7,2,3,5,10,6,12,8,9,11,9,0,1]) (.split 9 12 l25 (.dead 9)))))))))))
def d2005 : Cert := (.split 8 0 l244 (.split 8 3 l245 (.split 8 4 l246 (.split 8 5 l247 (.split 8 6 l248 (.split 8 7 l249 (.split 8 9 d2001 (.split 8 10 l250 (.split 8 11 l251 (.split 8 12 l252 (.dead 8)))))))))))
def d2033 : Cert := (.split 3 0 l296 (.split 3 1 l3 (.split 3 2 l389 (.split 3 6 l4 (.split 3 7 l463 (.split 3 8 l284 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l268 (.split 3 12 l7 (.dead 3)))))))))))
def d2036 : Cert := (.split 12 2 l37 (.split 12 3 (.leaf [1,2,9,10] [3,4,5,6,12] [0,2,10,4,5,6,12,0,0,2,9,0,3]) (.split 12 4 l38 (.split 12 5 (.leaf [1,2,9,10] [4,5,6,12] [0,2,10,0,5,6,12,0,0,2,9,0,5]) (.split 12 6 l39 (.split 12 7 l40 (.split 12 8 l41 (.split 12 9 d2033 (.split 12 10 l42 (.split 12 11 (.leaf [1,2,9,10] [4,5,6,11,12] [0,2,10,0,5,6,12,0,0,2,9,6,11]) (.dead 12)))))))))))
def d2043 : Cert := (.split 9 0 (.leaf [1,2,3,5,6,12] [0,4,7,8,9,10] [7,2,3,5,10,6,12,8,10,0,9,0,1]) (.split 9 1 l22 (.split 9 4 l457 (.split 9 5 d2036 (.split 9 6 l23 (.split 9 7 (.leaf [0,1,2,3,5,6] [4,7,8,9,10] [1,2,3,5,10,6,0,8,10,7,9]) (.split 9 8 (.leaf [0,1,2,3,5,6] [4,8,9,10] [1,2,3,5,10,6,0,0,10,8,9]) (.split 9 10 l24 (.split 9 11 (.leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11] [7,2,3,5,10,6,12,8,10,11,9,0,1]) (.split 9 12 l25 (.dead 9)))))))))))
def d2046 : Cert := (.split 8 0 l374 (.split 8 3 l375 (.split 8 4 l376 (.split 8 5 l377 (.split 8 6 (.leaf [1,2,9,10] [0,4,5,6,7,8] [7,2,10,0,5,6,0,8,6,2,9]) (.split 8 7 l378 (.split 8 9 l379 (.split 8 10 d2043 (.split 8 11 l380 (.split 8 12 (.leaf [1,2,9,10] [0,4,5,6,7,8,12] [7,2,10,0,5,6,0,8,12,2,9,0,0]) (.dead 8)))))))))))
def d2049 : Cert := (.split 2 0 (.leaf [0,1,2] [3,4,9,10] [1,2,0,4,10,0,0,0,0,3,9]) (.split 2 1 (.leaf [1,2] [3,4,9,10] [0,2,1,4,10,0,0,0,0,3,9]) (.split 2 5 (.leaf [0,1,2,5,6] [3,4,9,10] [1,2,5,4,10,6,0,0,0,3,9]) (.split 2 6 (.leaf [0,1,2,6] [3,4,9,10] [1,2,6,4,10,0,0,0,0,3,9]) (.split 2 7 (.leaf [1,2,7] [3,4,9,10] [0,2,7,4,10,0,0,1,0,3,9]) (.split 2 8 (.leaf [1,2,8] [3,4,9,10] [0,2,8,4,10,0,0,0,1,3,9]) (.split 2 9 d2005 (.split 2 10 d2046 (.split 2 11 (.leaf [0,1,2,11] [3,4,9,10] [1,2,11,4,10,0,0,0,0,3,9,0]) (.split 2 12 (.leaf [1,2,12] [3,4,9,10] [0,2,12,4,10,0,0,0,0,3,9,0,1]) (.dead 2)))))))))))
def d2057 : Cert := (.split 1 0 (.leaf [0,1] [2,4,9,10] [1,0,4,0,10,0,0,0,0,2,9]) (.split 1 3 (.leaf [0,1,3,5,6] [2,4,9,10] [1,3,4,5,10,6,0,0,0,2,9]) (.split 1 4 d2049 (.split 1 5 (.leaf [0,1,5,6] [2,4,9,10] [1,5,4,0,10,6,0,0,0,2,9]) (.split 1 6 l0 (.split 1 7 (.leaf [1,7] [2,4,9,10] [0,7,4,0,10,0,0,1,0,2,9]) (.split 1 8 (.leaf [1,8] [2,4,9,10] [0,8,4,0,10,0,0,0,1,2,9]) (.split 1 10 l1 (.split 1 11 (.leaf [0,1,11] [2,4,9,10] [1,11,4,0,10,0,0,0,0,2,9,0]) (.split 1 12 l2 (.dead 1)))))))))))
def d2069 : Cert := (.split 6 1 (.leaf [1,3,5,6,9] [0,2,4,7,8,10,12] [7,9,4,5,10,6,1,8,2,3,12,0,0]) (.split 6 2 l17 (.split 6 3 (.leaf [1,3,5,6,9] [0,2,4,7,8,10,12] [7,9,4,5,10,6,3,8,2,3,12,0,0]) (.split 6 4 l18 (.split 6 5 (.leaf [1,3,5,6,9] [0,2,4,7,8,10,12] [7,9,4,5,10,6,5,8,2,3,12,0,0]) (.split 6 7 l19 (.split 6 8 l20 (.split 6 9 (.leaf [1,3,5,6,9] [0,2,4,7,8,10,12] [7,9,4,5,10,6,9,8,2,3,12,0,0]) (.split 6 10 l21 (.split 6 11 (.leaf [1,3,5,6,9,11] [0,2,4,7,8,10,12] [7,9,4,5,10,6,11,8,2,3,12,6,0]) (.dead 6)))))))))))
def d2070 : Cert := (.split 10 0 (.leaf [1,3,5,6,9,12] [0,2,4,7,8,10] [7,9,4,5,10,6,12,8,2,3,0,0,1]) (.split 10 1 d1481 (.split 10 2 (.leaf [0,1,3,5,6,9] [2,4,10] [1,9,4,5,10,6,0,0,0,3,2]) (.split 10 3 d1953 (.split 10 4 (.leaf [0,1,2,3,5,6] [4,10] [1,2,3,5,10,6,0,0,0,0,4]) (.split 10 7 (.leaf [0,1,3,5,6,9] [2,4,7,8,10] [1,9,4,5,10,6,0,8,2,3,7]) (.split 10 8 (.leaf [0,1,3,5,6,9] [2,4,8,10] [1,9,4,5,10,6,0,0,2,3,8]) (.split 10 9 d2057 (.split 10 11 (.leaf [1,3,5,6,9,12] [0,2,4,7,8,10,11] [7,9,4,5,10,6,12,8,2,3,11,0,1]) (.split 10 12 d2069 (.dead 10)))))))))))
def cert : Cert := d2070

set_option maxRecDepth 100000 in
theorem ok : chk 13 NN 1 4 cert [] [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_29186_aux

theorem PEqualNP.Outside.L_lib_29186 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29186_aux.sound 13 PEqualNP.Outside.L_lib_29186_aux.NN 1 4 PEqualNP.Outside.L_lib_29186_aux.cert PEqualNP.Outside.L_lib_29186_aux.ok
