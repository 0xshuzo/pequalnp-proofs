import PEqualNP.Defs
namespace Dec02.Ferrers
/-- The non-endpoint row thresholds occur because adjacent columns are distinct. -/
theorem affine_cuts {a b : ℕ} (ha : 0 < a) (t : Fin a → ℕ) (upper : ∀ i, t i ≤ b)
    (ordered : StrictMono t)
    (hit : ∀ k, 0 < k → k < b → ∃ i, t i=k) :
    ∃ d : ℕ, d ≤ 1 ∧ (∀ i, t i=d+i.val) ∧ b ≤ d+a ∧ d+a ≤ b+1 := by
  let z : Fin a := ⟨0,ha⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have first : t z ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hit 1 (by omega) (by have := upper z;omega)
    have hzi : z ≤ i := by change 0 ≤ i.val; omega
    have := ordered.monotone hzi
    omega
  have tail : b ≤ t last+1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hit (t last+1) (by omega) (by omega)
    have hil : i ≤ last := by change i.val ≤ a-1; omega
    have := ordered.monotone hil
    omega
  have next (i j : Fin a) (hij : j.val=i.val+1) : t j=t i+1 := by
    have hlt : i < j := by change i.val < j.val; omega
    have hh := ordered hlt
    by_contra h
    obtain ⟨k,hk⟩ := hit (t i+1) (by omega) (by have := upper j;omega)
    have hik : i < k := ordered.lt_iff_lt.mp (by omega)
    have hkj : k < j := ordered.lt_iff_lt.mp (by omega)
    change i.val < k.val at hik
    change k.val < j.val at hkj
    omega
  have affine (i : Fin a) : t i = t z+i.val := by
    obtain ⟨n,hn⟩ := i
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have hn' : n < a := by omega
      have hh := next ⟨n,hn'⟩ ⟨n+1,hn⟩ rfl
      have hi := ih hn'
      simp only [Fin.val_mk] at hi ⊢
      omega
  refine ⟨t z,first,affine,?_,?_⟩ <;> have hl := affine last <;> have hu := upper last <;> dsimp [last] at * <;> omega
/-- For sorted rows, unequal adjacent column profiles force each interior cut. -/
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
end Dec02.Ferrers
