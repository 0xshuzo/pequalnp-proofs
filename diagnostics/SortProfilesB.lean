import PEqualNP.Defs
namespace Dec02.Ferrers
def before {a : ℕ} (f : Fin a → ℕ) (i : Fin a) : Finset (Fin a) := Finset.univ.filter (fun j => f j<f i)
def rank {a : ℕ} (f : Fin a → ℕ) (i : Fin a) : Fin a :=
  ⟨(before f i).card,by
    have ss : before f i ⊆ Finset.univ := Finset.subset_univ _
    have neq : before f i ≠ Finset.univ := by
      intro h
      have hh : i∈ before f i := h.symm ▸ Finset.mem_univ i
      simpa [before] using hh
    simpa using Finset.card_lt_card (lt_of_le_of_ne ss neq)⟩
theorem rank_lt {a : ℕ} (f : Fin a → ℕ) {i j : Fin a} (h : f i<f j) : rank f i < rank f j := by
  have sub : before f i ⊆ before f j := by
    intro k hk; simp [before] at hk ⊢; omega
  have neq : before f i ≠ before f j := by
    intro e
    have hi : i ∈ before f j := by simp [before,h]
    rw [←e] at hi
    simpa [before] using hi
  exact Finset.card_lt_card (lt_of_le_of_ne sub neq)
theorem rank_inj {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) : Function.Injective (rank f) := by
  intro i j h
  apply hf
  rcases lt_trichotomy (f i) (f j) with h' | h' | h'
  · have := rank_lt f h'; omega
  · exact h'
  · have := rank_lt f h'; omega
noncomputable def order {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) : Fin a ≃ Fin a :=
  Equiv.ofBijective (rank f) ⟨rank_inj f hf,Finite.surjective_of_injective (rank_inj f hf)⟩
theorem ascending {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) :
    StrictMono (fun k => f ((order f hf).symm k)) := by
  intro i j hh
  let e := order f hf
  have back (x : Fin a) : rank f (e.symm x)=x := e.apply_symm_apply x
  by_contra! h
  rcases lt_or_eq_of_le h with h | h
  · have hm := rank_lt f h
    change rank f (e.symm j)<rank f (e.symm i) at hm
    rw [back,back] at hm
    exact (not_lt_of_ge hh.le) hm
  · have he := hf h
    have eq := congrArg e he
    change e (e.symm j)=e (e.symm i) at eq
    simp at eq
    omega
def row {a b : ℕ} (G : Fin a → Fin b → Bool) (i : Fin a) := Finset.univ.filter (fun j => G i j=true)
def col {a b : ℕ} (G : Fin a → Fin b → Bool) (j : Fin b) := Finset.univ.filter (fun i => G i j=true)
def degree {a b : ℕ} (G : Fin a → Fin b → Bool) (i : Fin a) := (row G i).card
def key {a b : ℕ} (G : Fin a → Fin b → Bool) (j : Fin b) := a-(col G j).card
theorem cards_inj {a b : ℕ} (A : Fin a → Finset (Fin b))
    (chain : ∀ i j, A i⊆A j ∨ A j⊆A i) (sep : Function.Injective A) :
    Function.Injective (fun i => (A i).card) := by
  intro i j h
  change (A i).card = (A j).card at h
  apply sep
  rcases chain i j with ij | ji
  · exact Finset.eq_of_subset_of_card_le ij (by omega)
  · exact (Finset.eq_of_subset_of_card_le ji (by omega)).symm
theorem colchain {a b : ℕ} (G : Fin a → Fin b → Bool) (chain : ∀ i k, row G i⊆row G k ∨ row G k⊆row G i) :
    ∀ j k, col G j⊆col G k ∨ col G k⊆col G j := by
  intro j k
  by_contra! h
  obtain ⟨u,huj,huk⟩ := Finset.not_subset.mp h.1
  obtain ⟨v,hvk,hvj⟩ := Finset.not_subset.mp h.2
  simp only [col,Finset.mem_filter,Finset.mem_univ,true_and] at huj huk hvk hvj
  rcases chain u v with uv | vu
  · exact hvj (by have := uv (by simpa [row] using huj : j∈row G u); simpa [row] using this)
  · exact huk (by have := vu (by simpa [row] using hvk : k∈row G v); simpa [row] using this)
theorem threshold_bit {a b : ℕ} (G : Fin a → Fin b → Bool)
    (chain : ∀ j k, col G j⊆col G k ∨ col G k⊆col G j) (i : Fin a) (j : Fin b) :
    G i j = decide ((rank (key G) j).val<degree G i) := by
  have bound (k : Fin b) : (col G k).card≤a := by simpa using (col G k).card_le_univ
  have cmp (k : Fin b) : key G k < key G j ↔ (col G j).card < (col G k).card := by
    have := bound k; have := bound j; unfold key; omega
  by_cases yes : G i j=true
  · have sub : before (key G) j ⊆ row G i := by
      intro k hk
      have less := (cmp k).1 (by simpa [before] using hk)
      rcases chain j k with jk | kj
      · have := jk (by simpa [col] using yes : i∈col G j)
        simpa [row,col] using this
      · have := Finset.card_le_card kj;omega
    have neq : before (key G) j ≠ row G i := by
      intro e
      have hj : j∈row G i := by simpa [row] using yes
      rw [←e] at hj
      simpa [before] using hj
    have hh := Finset.card_lt_card (lt_of_le_of_ne sub neq)
    rw [yes]
    exact (decide_eq_true hh).symm
  · have sub : row G i ⊆ before (key G) j := by
      intro k hk
      have hk' : i∈col G k := by simpa [row,col] using hk
      have hj' : i∉col G j := by simpa [col] using yes
      have nkj : ¬col G k⊆col G j := fun kj => hj' (kj hk')
      have jk := (chain j k).resolve_right nkj
      have less := Finset.card_lt_card (lt_of_le_of_ne jk (fun e => nkj (by rw [e])))
      simpa [before] using (cmp k).2 less
    have hh := Finset.card_le_card sub
    simp [Bool.eq_false_iff.mpr yes,rank,degree,not_lt_of_ge hh]
theorem interior_hits {a b : ℕ} (t : Fin a → ℕ)
    (distinct : Function.Injective (fun j : Fin b => fun i : Fin a => decide (j.val < t i))) :
    ∀ k, 0 < k → k < b → ∃ i, t i=k := by
  intro k hk hk'
  by_contra! hn
  let p : Fin b := ⟨k-1,by omega⟩
  let q : Fin b := ⟨k,hk'⟩
  have h : p=q := distinct (by
    funext i
    apply decide_eq_decide.mpr
    change (k-1 < t i ↔ k < t i)
    have := hn i
    omega)
  have := congrArg Fin.val h
  dsimp [p,q] at this
  omega
theorem sortedModel {a b : ℕ} (G : Fin a → Fin b → Bool)
    (chain : ∀ i j, row G i ⊆ row G j ∨ row G j ⊆ row G i)
    (rsep : Function.Injective (row G)) (csep : Function.Injective (col G)) :
    ∃ (e : Fin a ≃ Fin a) (f : Fin b ≃ Fin b) (t : Fin a → ℕ),
      StrictMono t ∧ (∀ i, t i ≤ b) ∧ (∀ k, 0 < k → k < b → ∃ i, t i=k) ∧
        ∀ i j, G i j = decide ((f j).val < t (e i)) := by
  have cc := colchain G chain
  have ri : Function.Injective (degree G) := cards_inj (row G) chain rsep
  have ci : Function.Injective (key G) := by
    intro x y he
    apply cards_inj (col G) cc csep
    have hx : (col G x).card ≤ a := by simpa using (col G x).card_le_univ
    have hy : (col G y).card ≤ a := by simpa using (col G y).card_le_univ
    change a-(col G x).card=a-(col G y).card at he
    change (col G x).card=(col G y).card
    omega
  let e := order (degree G) ri
  let f := order (key G) ci
  let t (i : Fin a) := degree G (e.symm i)
  have repr (i : Fin a) (j : Fin b) : G i j = decide ((f j).val < t (e i)) := by
    simpa only [t,Equiv.symm_apply_apply] using threshold_bit G cc i j
  refine ⟨e,f,t,ascending _ ri,fun i => ?_,interior_hits t ?_,repr⟩
  · simpa only [Finset.card_univ,Fintype.card_fin] using (row G (e.symm i)).card_le_univ
  · intro j k eq
    apply f.symm.injective
    apply csep
    ext i
    simp only [col,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [repr,repr]
    simp only [Equiv.apply_symm_apply]
    have he := congrFun eq (e i)
    change decide (j.val < t (e i)) = decide (k.val < t (e i)) at he
    rw [he]
end Dec02.Ferrers
