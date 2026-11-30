import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.RawCut

abbrev V := Fin 14
def adj (i j : V) : Bool := (([1280, 8832, 8448, 6272, 11264, 5632, 2816, 10, 69, 98, 49, 88, 40, 22] : List ℕ).getD i.val 0).testBit j.val
def hit (s : Finset V) : Bool := decide (∃ i ∈ s, ∃ j ∈ s, adj i j = true)
private theorem pair_hit : ∀ i j : V, hit {i,j} = adj i j := by decide
private theorem single_hit : ∀ i : V, hit {i} = false := by decide
private theorem symm : ∀ i j : V, adj i j = adj j i := by decide
private theorem distinct : ∀ i j : V, (∀ k, adj i k = adj j k) → i = j := by decide
private theorem lives : ∀ i : V, ∃ j, adj i j = true := by decide

private theorem constant (L : V → Bool) (h : ∀ i j, adj i j = true → L i = L j) :
    ∀ i, L i = L 0 := by
  have h0 : L 0 = L 0 := rfl
  have h8 : L 8 = L 0 := (h 8 0 (by decide)).trans h0
  have h10 : L 10 = L 0 := (h 10 0 (by decide)).trans h0
  have h2 : L 2 = L 0 := (h 2 8 (by decide)).trans h8
  have h6 : L 6 = L 0 := (h 6 8 (by decide)).trans h8
  have h4 : L 4 = L 0 := (h 4 10 (by decide)).trans h10
  have h5 : L 5 = L 0 := (h 5 10 (by decide)).trans h10
  have h13 : L 13 = L 0 := (h 13 2 (by decide)).trans h2
  have h9 : L 9 = L 0 := (h 9 6 (by decide)).trans h6
  have h11 : L 11 = L 0 := (h 11 6 (by decide)).trans h6
  have h12 : L 12 = L 0 := (h 12 5 (by decide)).trans h5
  have h1 : L 1 = L 0 := (h 1 13 (by decide)).trans h13
  have h3 : L 3 = L 0 := (h 3 11 (by decide)).trans h11
  have h7 : L 7 = L 0 := (h 7 1 (by decide)).trans h1
  intro i
  fin_cases i <;> assumption

private theorem discr {f : Bool → Bool} {x y : Bool} (hx : f x = false) (hy : f y = true) :
    Function.Injective f := by
  intro a b h
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all

private theorem same {x y z : Bool} (a : x ≠ z) (b : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem only_singleton (U : Finset V) (outside : ∃ j, j ∉ U)
    (encode : Finset V → Bool) (read : Bool → Finset V → Bool)
    (cut : ∀ s t : Finset V, s ⊆ U → Disjoint t U → read (encode s) t = hit (s ∪ t)) :
    ∀ u ∈ U, ∀ v ∈ U, u = v := by
  have e0 : read (encode ∅) ∅ = false := by
    simpa [hit] using cut ∅ ∅ (by simp) (by simp)
  have single {i : V} (inU : i ∈ U) : read (encode {i}) ∅ = false := by
    simpa [single_hit] using cut {i} ∅ (by simpa) (by simp)
  have ext0 {j : V} (out : j ∉ U) : read (encode ∅) {j} = false := by
    simpa [single_hit] using cut ∅ {j} (by simp) (by simpa)
  have cross {i j : V} (hi : i ∈ U) (hj : j ∉ U) : read (encode {i}) {j} = adj i j := by
    simpa [pair_hit] using cut {i} {j} (by simpa) (by simpa)
  have vary {i j : V} (hi : i ∈ U) (hj : j ∉ U) (h : adj i j = true) : encode {i} ≠ encode ∅ := by
    intro eq
    have a := cross hi hj
    rw [eq,ext0 hj,h] at a
    contradiction
  have indep : ∀ i ∈ U, ∀ j ∈ U, adj i j = false := by
    intro i hi j hj
    cases he : adj i j with
    | false => rfl
    | true =>
      have pairSub : ({i,j} : Finset V) ⊆ U := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj
      have hpair : read (encode {i,j}) ∅ = true := by
        simpa [pair_hit,he] using cut {i,j} ∅ pairSub (by simp)
      have inj := discr (f := fun b => read b ∅) e0 hpair
      have flat {k : V} (hk : k ∈ U) : encode {k} = encode ∅ := inj ((single hk).trans e0.symm)
      have shut {k l : V} (hk : k ∈ U) (hl : l ∉ U) (h : adj k l = true) : False :=
        vary hk hl h (flat hk)
      have mono : ∀ k l, adj k l = true → decide (k ∈ U) = decide (l ∈ U) := by
        intro k l h
        by_cases hk : k ∈ U <;> by_cases hl : l ∈ U
        · simp [hk,hl]
        · exact False.elim (shut hk hl h)
        · exact False.elim (shut hl hk ((symm l k).trans h))
        · simp [hk,hl]
      have allEq := constant (fun k => decide (k ∈ U)) mono
      obtain ⟨v,hv⟩ := outside
      have conflict := (allEq i).trans (allEq v).symm
      simp [hi,hv] at conflict
  have active {i : V} (hi : i ∈ U) : encode {i} ≠ encode ∅ := by
    obtain ⟨k,hk⟩ := lives i
    by_cases hc : k ∈ U
    · simp [indep i hi k hc] at hk
    · exact vary hi hc hk
  intro u hu v hv
  have eq := same (active hu) (active hv)
  apply distinct
  intro k
  by_cases hk : k ∈ U
  · rw [indep u hu k hk,indep v hv k hk]
  · exact (cross hu hk).symm.trans ((congrArg (fun b => read b {k}) eq).trans (cross hv hk))

end PEqualNP.Outside.L_meta_9815.RawCut
