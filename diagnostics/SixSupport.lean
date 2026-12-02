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
    : False := by bv_decide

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
