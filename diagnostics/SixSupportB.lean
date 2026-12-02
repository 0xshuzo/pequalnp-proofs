import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18948.SixSupport

abbrev V := Fin 26
structure Row where
  sites : List V
  delta : Nat
  ex : Nat
deriving DecidableEq

def tests : List Row := [⟨[0,1],2,5⟩,
  ⟨[0,12],2,5⟩,
  ⟨[1,12],2,5⟩,
  ⟨[0,1,12],3,6⟩,
  ⟨[21],1,3⟩,
  ⟨[1,21],2,6⟩,
  ⟨[0,12,21],3,8⟩,
  ⟨[22],1,3⟩,
  ⟨[0,22],2,6⟩,
  ⟨[12,21,22],3,8⟩,
  ⟨[23],1,3⟩,
  ⟨[12,23],2,6⟩,
  ⟨[0,21,23],3,8⟩,
  ⟨[1,22,23],3,8⟩]

def one (b : Bool) : Nat := if b then 1 else 0
abbrev hit (a b c : Nat) : Nat := (if 0<a then 1 else 0)+(if 0<b then 1 else 0)+(if 0<c then 1 else 0)
abbrev good (n d e a b c : Nat) : Prop :=
  d ≤ hit a b c ∧ e+(a-1)≤2*n+hit a b c ∧ e+(b-1)≤2*n+hit a b c ∧ e+(c-1)≤2*n+hit a b c

def count (W : Finset V) (xs : List V) : Nat := (W ∩ xs.toFinset).card

private theorem count_cons (W : Finset V) (a : V) (xs : List V) (ha : a ∉ xs) :
    count W (a::xs) = one (decide (a ∈ W)) + count W xs := by
  by_cases hw : a ∈ W
  · have eq : W ∩ (a::xs).toFinset = insert a (W ∩ xs.toFinset) := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,e|hin⟩
        · exact Or.inl e
        · exact Or.inr ⟨hk,hin⟩
      · rintro (rfl|⟨hk,hin⟩)
        · exact ⟨hw,Or.inl rfl⟩
        · exact ⟨hk,Or.inr hin⟩
    have ne : a ∉ W ∩ xs.toFinset := by simp [ha]
    unfold count
    rw [eq,Finset.card_insert_of_notMem ne]
    simp [hw,one,Nat.add_comm]
  · have eq : W ∩ (a::xs).toFinset = W ∩ xs.toFinset := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,rfl|hin⟩
        · exact (hw hk).elim
        · exact ⟨hk,hin⟩
      · exact fun ⟨hk,hin⟩ => ⟨hk,Or.inr hin⟩
    unfold count
    rw [eq]
    simp [hw,one]

private theorem count_nil (W : Finset V) : count W []=0 := by simp [count]

private theorem core1d1e3 : ∀ p0v0 p1v0 p2v0 : Bool,
    good 1 1 3 (one p0v0) (one p1v0) (one p2v0) →
    ((p0v0 || p1v0 || p2v0)) = true := by decide +kernel

private theorem core2d2e5 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 5 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true := by decide +kernel

private theorem core2d2e6 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 6 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1) && (!p0v0 || !p0v1 || p1v0 || p1v1) && (!p0v0 || !p0v1 || p2v0 || p2v1) && (!p1v0 || !p1v1 || p0v0 || p0v1) && (!p1v0 || !p1v1 || p2v0 || p2v1) && (!p2v0 || !p2v1 || p0v0 || p0v1) && (!p2v0 || !p2v1 || p1v0 || p1v1)) = true := by decide +kernel

private theorem core3d3e6 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 6 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2)) = true := by decide +kernel

private theorem core3d3e8 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 8 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2) && (!p0v0 || !p0v1 || !p0v2) && (!p1v0 || !p1v1 || !p1v2) && (!p2v0 || !p2v1 || !p2v2)) = true := by decide +kernel

private theorem splitBoolean (b : Bool) : b=false ∨ b=true := by cases b <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem incompatible (p0v0 p0v1 p0v12 p0v21 p0v22 p0v23 p1v0 p1v1 p1v12 p1v21 p1v22 p1v23 p2v0 p2v1 p2v12 p2v21 p2v22 p2v23 : Bool)
    (h0 : ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true)
    (h1 : ((p0v0 || p0v12 || p1v0 || p1v12) && (p0v0 || p0v12 || p2v0 || p2v12) && (p1v0 || p1v12 || p2v0 || p2v12)) = true)
    (h2 : ((p0v1 || p0v12 || p1v1 || p1v12) && (p0v1 || p0v12 || p2v1 || p2v12) && (p1v1 || p1v12 || p2v1 || p2v12)) = true)
    (h3 : ((p0v0 || p0v1 || p0v12) && (p1v0 || p1v1 || p1v12) && (p2v0 || p2v1 || p2v12)) = true)
    (h4 : ((p0v21 || p1v21 || p2v21)) = true)
    (h5 : ((p0v1 || p0v21 || p1v1 || p1v21) && (p0v1 || p0v21 || p2v1 || p2v21) && (p1v1 || p1v21 || p2v1 || p2v21) && (!p0v1 || !p0v21 || p1v1 || p1v21) && (!p0v1 || !p0v21 || p2v1 || p2v21) && (!p1v1 || !p1v21 || p0v1 || p0v21) && (!p1v1 || !p1v21 || p2v1 || p2v21) && (!p2v1 || !p2v21 || p0v1 || p0v21) && (!p2v1 || !p2v21 || p1v1 || p1v21)) = true)
    (h6 : ((p0v0 || p0v12 || p0v21) && (p1v0 || p1v12 || p1v21) && (p2v0 || p2v12 || p2v21) && (!p0v0 || !p0v12 || !p0v21) && (!p1v0 || !p1v12 || !p1v21) && (!p2v0 || !p2v12 || !p2v21)) = true)
    (h7 : ((p0v22 || p1v22 || p2v22)) = true)
    (h8 : ((p0v0 || p0v22 || p1v0 || p1v22) && (p0v0 || p0v22 || p2v0 || p2v22) && (p1v0 || p1v22 || p2v0 || p2v22) && (!p0v0 || !p0v22 || p1v0 || p1v22) && (!p0v0 || !p0v22 || p2v0 || p2v22) && (!p1v0 || !p1v22 || p0v0 || p0v22) && (!p1v0 || !p1v22 || p2v0 || p2v22) && (!p2v0 || !p2v22 || p0v0 || p0v22) && (!p2v0 || !p2v22 || p1v0 || p1v22)) = true)
    (h9 : ((p0v12 || p0v21 || p0v22) && (p1v12 || p1v21 || p1v22) && (p2v12 || p2v21 || p2v22) && (!p0v12 || !p0v21 || !p0v22) && (!p1v12 || !p1v21 || !p1v22) && (!p2v12 || !p2v21 || !p2v22)) = true)
    (h10 : ((p0v23 || p1v23 || p2v23)) = true)
    (h11 : ((p0v12 || p0v23 || p1v12 || p1v23) && (p0v12 || p0v23 || p2v12 || p2v23) && (p1v12 || p1v23 || p2v12 || p2v23) && (!p0v12 || !p0v23 || p1v12 || p1v23) && (!p0v12 || !p0v23 || p2v12 || p2v23) && (!p1v12 || !p1v23 || p0v12 || p0v23) && (!p1v12 || !p1v23 || p2v12 || p2v23) && (!p2v12 || !p2v23 || p0v12 || p0v23) && (!p2v12 || !p2v23 || p1v12 || p1v23)) = true)
    (h12 : ((p0v0 || p0v21 || p0v23) && (p1v0 || p1v21 || p1v23) && (p2v0 || p2v21 || p2v23) && (!p0v0 || !p0v21 || !p0v23) && (!p1v0 || !p1v21 || !p1v23) && (!p2v0 || !p2v21 || !p2v23)) = true)
    (h13 : ((p0v1 || p0v22 || p0v23) && (p1v1 || p1v22 || p1v23) && (p2v1 || p2v22 || p2v23) && (!p0v1 || !p0v22 || !p0v23) && (!p1v1 || !p1v22 || !p1v23) && (!p2v1 || !p2v22 || !p2v23)) = true)
    : False := by
  have c0 (q1 : p0v0 = false) (q2 : p0v1 = false) (q7 : p1v0 = false) (q8 : p1v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q7, q8] at bad
  have c1 (q1 : p0v0 = false) (q2 : p0v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q13, q14] at bad
  have c2 (q7 : p1v0 = false) (q8 : p1v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q7, q8, q13, q14] at bad
  have c3 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = false) (q9 : p1v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q7, q9] at bad
  have c4 (q1 : p0v0 = false) (q3 : p0v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q13, q15] at bad
  have c5 (q7 : p1v0 = false) (q9 : p1v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q7, q9, q13, q15] at bad
  have c6 (q2 : p0v1 = false) (q3 : p0v12 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q8, q9] at bad
  have c7 (q2 : p0v1 = false) (q3 : p0v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q14, q15] at bad
  have c8 (q8 : p1v1 = false) (q9 : p1v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q8, q9, q14, q15] at bad
  have c9 (q1 : p0v0 = false) (q2 : p0v1 = false) (q3 : p0v12 = false) : False := by
    have bad := h3
    simp [q1, q2, q3] at bad
  have c10 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h3
    simp [q7, q8, q9] at bad
  have c11 (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h3
    simp [q13, q14, q15] at bad
  have c12 (q4 : p0v21 = false) (q10 : p1v21 = false) (q16 : p2v21 = false) : False := by
    have bad := h4
    simp [q4, q10, q16] at bad
  have c15 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c16 (q2 : p0v1 = true) (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c17 (q2 : p0v1 = true) (q4 : p0v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c18 (q2 : p0v1 = false) (q4 : p0v21 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c19 (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c20 (q2 : p0v1 = false) (q4 : p0v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c21 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c23 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c24 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c25 (q1 : p0v0 = true) (q3 : p0v12 = true) (q4 : p0v21 = true) : False := by
    have bad := h6
    simp [q1, q3, q4] at bad
  have c26 (q7 : p1v0 = true) (q9 : p1v12 = true) (q10 : p1v21 = true) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c27 (q13 : p2v0 = true) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c28 (q5 : p0v22 = false) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    have bad := h7
    simp [q5, q11, q17] at bad
  have c30 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c31 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c32 (q1 : p0v0 = true) (q5 : p0v22 = true) (q7 : p1v0 = false) (q11 : p1v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c33 (q1 : p0v0 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c34 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q11 : p1v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c35 (q7 : p1v0 = true) (q11 : p1v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c36 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c37 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c38 (q3 : p0v12 = false) (q4 : p0v21 = false) (q5 : p0v22 = false) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c39 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = false) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c40 (q15 : p2v12 = false) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c41 (q3 : p0v12 = true) (q4 : p0v21 = true) (q5 : p0v22 = true) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c42 (q9 : p1v12 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c43 (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c44 (q6 : p0v23 = false) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    have bad := h10
    simp [q6, q12, q18] at bad
  have c45 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c46 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c47 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c48 (q3 : p0v12 = true) (q6 : p0v23 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c49 (q3 : p0v12 = true) (q6 : p0v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c50 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c51 (q9 : p1v12 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c52 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c53 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c54 (q1 : p0v0 = false) (q4 : p0v21 = false) (q6 : p0v23 = false) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c55 (q7 : p1v0 = false) (q10 : p1v21 = false) (q12 : p1v23 = false) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c56 (q13 : p2v0 = false) (q16 : p2v21 = false) (q18 : p2v23 = false) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c57 (q1 : p0v0 = true) (q4 : p0v21 = true) (q6 : p0v23 = true) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c58 (q7 : p1v0 = true) (q10 : p1v21 = true) (q12 : p1v23 = true) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c59 (q13 : p2v0 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c61 (q8 : p1v1 = false) (q11 : p1v22 = false) (q12 : p1v23 = false) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c62 (q14 : p2v1 = false) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c63 (q2 : p0v1 = true) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    have bad := h13
    simp [q2, q5, q6] at bad
  have c64 (q8 : p1v1 = true) (q11 : p1v22 = true) (q12 : p1v23 = true) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c65 (q14 : p2v1 = true) (q17 : p2v22 = true) (q18 : p2v23 = true) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c66 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c57 q1 q4 e
  have c67 (q1 : p0v0 = true) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c66 q1 e q4 q15 q18
    · exact c25 q1 e q4
  have c68 (q2 : p0v1 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c1 e q2 q13 q14
    · exact c67 e q4 q15 q18
  have c69 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c68 e q4 q13 q14 q15 q18
    · exact c17 e q4 q14 q16
  have c70 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c63 q2 q5 e
  have c71 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c70 e q3 q5 q15 q18
  have c72 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c71 q1 e q5 q15 q18
    · exact c41 e q4 q5
  have c73 (q1 : p0v0 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c30 q1 e q13 q17
    · exact c72 q1 q4 e q15 q18
  have c74 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c73 e q4 q13 q15 q17 q18
    · exact c67 e q4 q15 q18
  have c75 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c74 q4 q13 q15 e q18
    · exact c65 q14 e q18
  have c76 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c69 q4 q13 e q15 q16 q18
    · exact c75 q4 q13 e q15 q18
  have c77 (q10 : p1v21 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c76 e q13 q15 q16 q18
  have c78 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c58 q7 q10 e
  have c79 (q7 : p1v0 = true) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c78 q7 e q10 q15 q18
    · exact c26 q7 e q10
  have c80 (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c2 e q8 q13 q14
    · exact c79 e q10 q15 q18
  have c81 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c80 e q10 q13 q14 q15 q18
    · exact c19 e q10 q14 q16
  have c82 (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c64 q8 q11 e
  have c83 (q7 : p1v0 = false) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c82 e q9 q11 q15 q18
  have c84 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c83 q7 e q11 q15 q18
    · exact c42 e q10 q11
  have c85 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c31 q7 e q13 q17
    · exact c84 q7 q10 e q15 q18
  have c86 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c85 e q10 q13 q15 q17 q18
    · exact c79 e q10 q15 q18
  have c87 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c86 q10 q13 q15 e q18
    · exact c65 q14 e q18
  have c88 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c81 q10 q13 e q15 q16 q18
    · exact c87 q10 q13 e q15 q18
  have c89 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c77 e q13 q15 q16 q18
    · exact c88 e q13 q15 q16 q18
  have c90 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c56 q13 q16 e
    · exact c89 q13 q15 q16 e
  have c91 (q13 : p2v0 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c24 q13 e q16
    · exact c90 q13 e q16
  have c92 (q1 : p0v0 = false) (q5 : p0v22 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c28 q5 q11 e
    · exact c36 q1 q5 q13 e
  have c93 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c92 q1 q5 e q13
    · exact c34 q1 q5 q7 e
  have c94 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c41 q3 q4 e
  have c95 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c9 q1 q2 e
    · exact c94 q1 e q4 q7 q13
  have c96 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c0 q1 q2 e q8
    · exact c95 q1 q2 q4 e q13
  have c97 (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c40 q15 q16 e
    · exact c65 q14 e q18
  have c98 (q3 : p0v12 = false) (q6 : p0v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c52 q3 q6 e q18
  have c99 (q3 : p0v12 = false) (q6 : p0v23 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c44 q6 q12 e
    · exact c98 q3 q6 q14 q16 e
  have c100 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c99 q3 q6 e q14 q16
    · exact c50 q3 q6 q9 e
  have c101 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c57 q1 q4 e
  have c102 (q1 : p0v0 = true) (q2 : p0v1 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c6 q2 q3 q8 e
    · exact c101 q1 q3 q4 e q14 q16
  have c103 (q1 : p0v0 = true) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c102 q1 q2 e q4 q8 q14 q16
    · exact c25 q1 e q4
  have c104 (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c96 e q2 q4 q8 q13
    · exact c103 e q2 q4 q8 q14 q16
  have c105 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c104 e q4 q8 q13 q14 q16
    · exact c16 e q4 q8 q10
  have c106 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c15 q8 q10 e q16
    · exact c105 q4 q8 q10 q13 e q16
  have c107 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c63 q2 q5 e
  have c108 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c107 e q3 q5 q9 q12
  have c109 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c108 q1 e q5 q9 q12
    · exact c41 e q4 q5
  have c110 (q1 : p0v0 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c34 q1 e q7 q11
    · exact c109 q1 q4 e q9 q12
  have c111 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c57 q1 q4 e
  have c112 (q1 : p0v0 = true) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c111 q1 e q4 q9 q12
    · exact c25 q1 e q4
  have c113 (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c110 e q4 q7 q9 q11 q12
    · exact c112 e q4 q9 q12
  have c114 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c113 q4 q7 q9 q11 e
    · exact c64 q8 q11 e
  have c115 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c114 q4 q7 q8 q9 e
  have c116 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c23 e q9 q10
    · exact c115 q4 e q8 q9 q10
  have c117 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c64 q8 q11 e
  have c118 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c117 e q8 q10 q11
    · exact c34 q1 q5 e q11
  have c119 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c118 q1 q5 q8 q10 e
  have c120 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c119 q1 q5 q8 q10 e
    · exact c36 q1 q5 q13 e
  have c121 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c63 q2 e q6
  have c122 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c121 q1 q2 e q8 q10 q13
  have c123 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c17 q2 q4 e q16
    · exact c122 q1 q2 q3 q8 q9 q10 q13 e q16
  have c124 (q1 : p0v0 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c123 q1 e q3 q4 q8 q9 q10 q13 q16
  have c125 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c50 q3 q6 q9 e
  have c126 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c125 q3 q6 q9 e
    · exact c52 q3 q6 q15 e
  have c127 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c7 q2 q3 q14 e
    · exact c126 q3 q6 q9 e
  have c128 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c127 e q3 q6 q9 q14
    · exact c17 e q4 q14 q16
  have c129 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c128 q3 q4 q6 q9 e q16
    · exact c100 q3 q6 q9 e q16
  have c130 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c129 q3 q4 e q9 q16
    · exact c57 q1 q4 e
  have c131 (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c124 e q3 q4 q8 q9 q10 q13 q16
    · exact c130 e q3 q4 q9 q16
  have c132 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c41 q3 q4 e
  have c133 (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c132 e q3 q4 q8 q10 q13
    · exact c25 e q3 q4
  have c134 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c131 e q4 q8 q9 q10 q13 q16
    · exact c133 e q4 q8 q10 q13
  have c135 (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c116 q4 q8 e q10
    · exact c134 q4 q8 e q10 q13 q16
  have c136 (q4 : p0v21 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c106 q4 e q10 q13 q16
    · exact c135 q4 e q10 q13 q16
  have c137 (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c136 e q10 q13 q16
  have c138 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q6 : p0v23 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c54 q1 e q6
    · exact c41 q3 e q5
  have c139 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c50 e q6 q9 q12
    · exact c138 q1 e q5 q6
  have c140 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c139 q1 q5 e q9 q12
    · exact c63 q2 q5 e
  have c141 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c61 q8 q11 e
    · exact c140 q1 q2 q5 q9 e
  have c142 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c0 q1 e q7 q8
    · exact c141 q1 e q5 q8 q9 q11
  have c143 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c142 e q5 q7 q8 q9 q11
    · exact c32 e q5 q7 q11
  have c144 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c143 e q7 q8 q9 q11
  have c145 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c144 q7 q8 q9 q11 e
    · exact c37 q7 q11 q13 e
  have c146 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c145 q7 q8 q9 e q13
    · exact c42 q9 q10 e
  have c147 (q7 : p1v0 = false) (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c10 q7 q8 e
    · exact c146 q7 q8 e q10 q13
  have c148 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c63 e q5 q6
  have c149 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c148 q1 q3 q5 e
  have c150 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c3 q1 q3 q7 e
    · exact c149 q1 q3 q5 e q14 q16
  have c151 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c18 e q4 q8 q10
    · exact c63 e q5 q6
  have c152 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c151 q4 q5 e q8 q10
  have c153 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c152 q1 e q5 q8 q10
    · exact c41 q3 e q5
  have c154 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c150 q1 e q5 q7 q14 q16
    · exact c153 q1 e q5 q8 q10
  have c155 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c154 e q5 q7 q8 q10 q14 q16
    · exact c32 e q5 q7 q11
  have c156 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c155 e q7 q8 q10 q11 q14 q16
  have c157 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c156 q7 q8 q10 q11 q14 q16 e
    · exact c37 q7 q11 q13 e
  have c158 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c151 q4 e q6 q8 q10
  have c159 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c158 q3 e q6 q8 q10
    · exact c57 q1 e q6
  have c160 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c3 e q3 q7 q9
    · exact c159 e q3 q6 q8 q10
  have c161 (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c160 e q6 q7 q8 q9 q10
    · exact c48 e q6 q9 q12
  have c162 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c161 e q7 q8 q9 q10 q12
  have c163 (q9 : p1v12 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c53 q9 q12 e q18
  have c164 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c162 q7 q8 q9 q10 q12 e
    · exact c163 q9 q12 q14 q16 e
  have c165 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c164 q7 q8 q9 q10 e q14 q16
    · exact c64 q8 q11 e
  have c166 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c165 q7 q8 e q10 q11 q14 q16
    · exact c42 e q10 q11
  have c167 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c157 q7 q8 q10 e q13 q14 q16
    · exact c166 q7 q8 q10 e q14 q16
  have c168 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c19 q8 q10 e q16
    · exact c167 q7 q8 q10 q13 e q16
  have c169 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c147 q7 e q10 q13
    · exact c168 q7 e q10 q13 q16
  have c170 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c108 q1 q3 e q9 q12
  have c171 (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c63 q2 e q6
  have c172 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c6 e q3 q8 q9
    · exact c171 e q3 q4 q6
  have c173 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c172 q3 q4 q6 e q9
    · exact c158 q3 q4 q6 e q10
  have c174 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c173 q3 e q6 q9 q10
    · exact c57 q1 e q6
  have c175 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c170 e q3 q7 q9 q12 q13
    · exact c174 e q3 q6 q9 q10
  have c176 (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c175 e q6 q7 q9 q10 q12 q13
    · exact c48 e q6 q9 q12
  have c177 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c176 e q7 q9 q10 q12 q13
  have c178 (q9 : p1v12 = false) (q10 : p1v21 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c19 e q10 q14 q16
  have c179 (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c178 q9 q10 e q15 q16
    · exact c97 e q15 q16 q18
  have c180 (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c179 q9 q10 e q16 q18
    · exact c53 q9 q12 e q18
  have c181 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c177 q7 q9 q10 q12 q13 e
    · exact c180 q9 q10 q12 q16 e
  have c182 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c181 q7 q9 q10 e q13 q16
    · exact c58 q7 q10 e
  have c183 (q7 : p1v0 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c182 q7 e q10 q13 q16
    · exact c26 q7 e q10
  have c184 (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c169 e q10 q13 q16
    · exact c183 e q10 q13 q16
  have c185 (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c137 e q13 q16
    · exact c184 e q13 q16
  have c186 (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c91 e q16
    · exact c185 e q16
  have c187 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c65 q14 e q18
  have c188 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c187 q1 e q13 q14 q18
    · exact c63 q2 e q6
  have c189 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c49 q3 q6 q15 e
    · exact c188 q1 q2 q6 q13 q14 e
  have c190 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c189 q1 q2 q3 e q13 q14 q15
  have c191 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c190 q1 e q3 q4 q13 q14 q15
  have c192 (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c39 q9 e q11
    · exact c58 q7 e q12
  have c193 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c192 q7 q9 e q12
    · exact c34 q1 q5 q7 e
  have c194 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c193 q1 q5 e q9 q12
  have c195 (q1 : p0v0 = false) (q5 : p0v22 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c194 q1 q5 e q12 q13 q15
    · exact c51 e q12 q15 q18
  have c196 (q1 : p0v0 = false) (q5 : p0v22 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c195 q1 q5 e q13 q15 q18
  have c197 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c196 q1 q5 e q13 q15 q18
    · exact c49 q3 e q15 q18
  have c198 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c197 q1 q3 q5 q13 q15 e
    · exact c65 q14 q17 e
  have c199 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c198 q1 q3 q5 q13 q14 q15 e
  have c200 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c199 q1 q3 e q13 q14 q15
    · exact c41 q3 q4 e
  have c201 (q1 : p0v0 = false) (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c191 q1 q3 e q13 q14 q15 q16
    · exact c200 q1 q3 e q13 q14 q15
  have c202 (q1 : p0v0 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c4 q1 e q13 q15
    · exact c201 q1 e q13 q14 q15 q16
  have c203 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c117 q7 e q10 q11
  have c204 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c203 q7 e q11 q14 q16
    · exact c42 q9 e q11
  have c205 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c5 q7 e q13 q15
    · exact c204 q7 e q11 q14 q16
  have c206 (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c205 e q11 q13 q14 q15 q16
    · exact c35 e q11 q13 q17
  have c207 (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c206 e q13 q14 q15 q16 q17
  have c208 (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c64 e q11 q12
  have c209 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c208 q10 e q12 q14 q16
  have c210 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c209 q9 e q12 q14 q16
    · exact c58 q7 e q12
  have c211 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c210 e q9 q12 q14 q16
  have c212 (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c211 e q12 q13 q14 q15 q16
    · exact c51 e q12 q15 q18
  have c213 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c212 e q13 q14 q15 q16 q18
  have c214 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c213 e q13 q14 q15 q16 q18
    · exact c49 q3 e q15 q18
  have c215 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c214 q3 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c216 (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c207 q5 q13 q14 q15 q16 e
    · exact c215 q3 q13 q14 q15 q16 e
  have c217 (q4 : p0v21 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c38 e q4 q5
    · exact c216 e q5 q13 q14 q15 q16
  have c218 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c213 q6 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c219 (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c218 e q13 q14 q15 q16 q17
    · exact c63 q2 q5 e
  have c220 (q1 : p0v0 = true) (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c33 q1 q5 q13 e
    · exact c219 q2 q5 q13 q14 q15 q16 e
  have c221 (q1 : p0v0 = true) (q2 : p0v1 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c217 q4 e q13 q14 q15 q16
    · exact c220 q1 q2 e q13 q14 q15 q16
  have c222 (q1 : p0v0 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c221 q1 e q4 q13 q14 q15 q16
  have c223 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c207 e q13 q14 q15 q16 q17
    · exact c33 q1 e q13 q17
  have c224 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c223 q1 q13 q14 q15 q16 e
    · exact c65 q14 e q18
  have c225 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c46 q3 q6 q15 e
    · exact c224 q1 q13 q14 q15 q16 e
  have c226 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c225 q1 q3 e q13 q14 q15 q16
    · exact c57 q1 q4 e
  have c227 (q1 : p0v0 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c226 q1 e q4 q13 q14 q15 q16
    · exact c25 q1 e q4
  have c228 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c222 q1 e q13 q14 q15 q16
    · exact c227 q1 e q13 q14 q15 q16
  have c229 (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c202 e q13 q14 q15 q16
    · exact c228 e q13 q14 q15 q16
  have c230 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c11 q13 e q15
    · exact c229 q13 e q15 q16
  have c231 (q1 : p0v0 = true) (q2 : p0v1 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c20 q2 e q14 q16
    · exact c57 q1 e q6
  have c232 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c9 e q2 q3
    · exact c231 e q2 q6 q14 q16
  have c233 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c7 q2 q3 e q15
    · exact c232 q2 q3 q6 e q16
  have c234 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c55 q7 e q12
    · exact c42 q9 e q11
  have c235 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c234 e q9 q11 q12
    · exact c34 q1 q5 e q11
  have c236 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c235 q1 q5 q9 e q12
  have c237 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c236 q1 q5 q9 q12 e
    · exact c36 q1 q5 q13 e
  have c238 (q4 : p0v21 = true) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c237 e q5 q9 q12 q13
    · exact c57 e q4 q6
  have c239 (q3 : p0v12 = false) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c38 q3 e q5
    · exact c238 e q5 q6 q9 q12 q13
  have c240 (q2 : p0v1 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c239 q3 e q6 q9 q12 q13
    · exact c63 q2 e q6
  have c241 (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c233 e q3 q6 q15 q16
    · exact c240 e q3 q6 q9 q12 q13
  have c242 (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c241 e q6 q9 q12 q13 q15 q16
    · exact c49 e q6 q15 q18
  have c243 (q6 : p0v23 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c47 e q12 q15 q18
    · exact c242 q6 e q12 q13 q15 q16 q18
  have c244 (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c243 e q12 q13 q15 q16 q18
  have c245 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c3 q1 e q7 q9
    · exact c153 q1 e q5 q8 q10
  have c246 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c245 e q5 q7 q8 q9 q10
    · exact c32 e q5 q7 q11
  have c247 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c246 e q7 q8 q9 q10 q11
  have c248 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c247 q7 q8 q9 q10 q11 e
    · exact c37 q7 q11 q13 e
  have c249 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c248 q7 q8 q9 q10 e q13
    · exact c64 q8 e q12
  have c250 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c23 q7 q9 e
    · exact c249 q7 q8 q9 e q12 q13
  have c251 (q7 : p1v0 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c250 q7 e q9 q12 q13
  have c252 (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c64 e q11 q12
  have c253 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c252 q9 q11 q12 e q15
    · exact c208 q10 q11 q12 e q16
  have c254 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c253 q9 q10 e q12 q15 q16
  have c255 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c254 q9 e q12 q15 q16
    · exact c58 q7 e q12
  have c256 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c251 e q9 q12 q13
    · exact c255 e q9 q12 q15 q16
  have c257 (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c256 e q12 q13 q15 q16
    · exact c51 e q12 q15 q18
  have c258 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c244 e q13 q15 q16 q18
    · exact c257 e q13 q15 q16 q18
  have c259 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c258 q13 q15 q16 e
    · exact c59 q13 q16 e
  have c260 (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c230 e q15 q16
    · exact c259 e q15 q16
  have c261 (q6 : p0v23 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c192 q7 q9 q11 e
  have c262 (q3 : p0v12 = false) (q6 : p0v23 = false) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c261 q6 q7 e q11 q18
    · exact c125 q3 q6 e q18
  have c263 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c262 q3 e q7 q11 q18
    · exact c63 q2 q5 e
  have c264 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c263 e q3 q5 q7 q11 q18
  have c265 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c63 e q5 q6
  have c266 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c265 q4 q5 e q14 q16
  have c267 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c266 q1 e q5 q14 q16
    · exact c41 q3 e q5
  have c268 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c264 q1 e q5 q7 q11 q18
    · exact c267 q1 e q5 q14 q16
  have c269 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c62 e q17 q18
    · exact c268 q1 q5 q7 q11 e q16 q18
  have c270 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c1 q1 e q13 q14
    · exact c63 e q5 q6
  have c271 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c270 q1 q5 q6 q13 e
    · exact c265 q4 q5 q6 e q16
  have c272 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c271 q1 q4 q5 e q13 q16
  have c273 (q1 : p0v0 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c272 q1 e q5 q13 q16
    · exact c72 q1 e q5 q15 q18
  have c274 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c269 q1 q5 q7 q11 q16 q17 e
    · exact c273 q1 q5 q13 q15 q16 e
  have c275 (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c274 e q5 q7 q11 q13 q15 q16 q17
    · exact c33 e q5 q13 q17
  have c276 (q5 : p0v22 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c31 e q11 q13 q17
    · exact c275 q5 e q11 q13 q15 q16 q17
  have c277 (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c276 e q11 q13 q15 q16 q17
  have c278 (q7 : p1v0 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c2 q7 e q13 q14
    · exact c64 e q11 q12
  have c279 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c278 q7 q11 q12 q13 e
    · exact c203 q7 q10 q11 e q16
  have c280 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c279 q7 q10 q11 e q13 q16
  have c281 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c162 q7 q8 q9 q10 e q18
    · exact c64 q8 q11 e
  have c282 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c281 q7 e q9 q10 q11 q18
  have c283 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c282 q7 e q10 q11 q18
    · exact c42 e q10 q11
  have c284 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c283 q7 q10 q11 e
    · exact c84 q7 q10 q11 q15 e
  have c285 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c280 q7 e q11 q13 q16
    · exact c284 q7 e q11 q15
  have c286 (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c285 e q11 q13 q15 q16
    · exact c35 e q11 q13 q17
  have c287 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c277 e q13 q15 q16 q17
    · exact c286 e q13 q15 q16 q17
  have c288 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c287 q13 q15 q16 e
    · exact c43 q15 q16 e
  have c289 (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c288 e q15 q16
    · exact c27 e q15 q16
  have c290 (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c260 e q16
    · exact c289 e q16
  have c291  : False := by
    rcases splitBoolean p2v21 with e | e
    · exact c186 e
    · exact c290 e
  exact c291

/-- The selected fourteen constraints on the three physical supports are contradictory.
Each selected set lies entirely outside the exceptional ineligible mask 0xe070. -/
theorem impossible (A B C : Finset V)
    (bounds : ∀ r ∈ tests, good r.sites.length r.delta r.ex
      (count A r.sites) (count B r.sites) (count C r.sites)) : False := by
  apply incompatible (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
  · apply core2d2e5 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C))
    have h := bounds (⟨[0,1],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,1]) (count B [0,1]) (count C [0,1]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,12]) (count B [0,12]) (count C [0,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[1,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [1,12]) (count B [1,12]) (count C [1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e6 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,1,12],3,6⟩) (by decide)
    change good 3 3 6 (count A [0,1,12]) (count B [0,1,12]) (count C [0,1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (21 ∈ A)) (decide (21 ∈ B)) (decide (21 ∈ C))
    have h := bounds (⟨[21],1,3⟩) (by decide)
    change good 1 1 3 (count A [21]) (count B [21]) (count C [21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (1 ∈ A)) (decide (21 ∈ A)) (decide (1 ∈ B)) (decide (21 ∈ B)) (decide (1 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[1,21],2,6⟩) (by decide)
    change good 2 2 6 (count A [1,21]) (count B [1,21]) (count C [1,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[0,12,21],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,12,21]) (count B [0,12,21]) (count C [0,12,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (22 ∈ A)) (decide (22 ∈ B)) (decide (22 ∈ C))
    have h := bounds (⟨[22],1,3⟩) (by decide)
    change good 1 1 3 (count A [22]) (count B [22]) (count C [22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (0 ∈ A)) (decide (22 ∈ A)) (decide (0 ∈ B)) (decide (22 ∈ B)) (decide (0 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[0,22],2,6⟩) (by decide)
    change good 2 2 6 (count A [0,22]) (count B [0,22]) (count C [0,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[12,21,22],3,8⟩) (by decide)
    change good 3 3 8 (count A [12,21,22]) (count B [12,21,22]) (count C [12,21,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (23 ∈ A)) (decide (23 ∈ B)) (decide (23 ∈ C))
    have h := bounds (⟨[23],1,3⟩) (by decide)
    change good 1 1 3 (count A [23]) (count B [23]) (count C [23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (12 ∈ A)) (decide (23 ∈ A)) (decide (12 ∈ B)) (decide (23 ∈ B)) (decide (12 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[12,23],2,6⟩) (by decide)
    change good 2 2 6 (count A [12,23]) (count B [12,23]) (count C [12,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (21 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (21 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (21 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[0,21,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,21,23]) (count B [0,21,23]) (count C [0,21,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (1 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (1 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (1 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[1,22,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [1,22,23]) (count B [1,22,23]) (count C [1,22,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
end PEqualNP.Outside.L_meta_18948.SixSupport
