import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25463 :
∀ (n m : ℕ) (c : ℕ → Fin 3),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  (∀ c' : ℕ → Fin 3,
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c' u ≠ c' v) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < n → c' v = π (c v)) →
  3 ≤ n →
  (∀ k : Fin 3, ∃ v : ℕ, v < n ∧ c v = k) ∧
  (∀ (v : ℕ) (k : Fin 3), v < n → k ≠ c v →
    ∃ w : ℕ, w < n ∧ PEqualNP.UniformTemplate.adj m v w = true ∧ c w = k) ∧
  (∀ (a b : Fin 3) (K : ℕ → Prop), a ≠ b →
    (∀ x : ℕ, K x → x < n ∧ (c x = a ∨ c x = b)) →
    (∀ x y : ℕ, K x → y < n → PEqualNP.UniformTemplate.adj m x y = true → (c y = a ∨ c y = b) → K y) →
    (∀ x : ℕ, ¬ K x) ∨ (∀ x : ℕ, x < n → (c x = a ∨ c x = b) → K x)) ∧
  (∀ (z : ℕ) (K : ℕ → Prop), z < n → ¬ K z →
    (∀ x : ℕ, K x → x < n) →
    (∀ x y : ℕ, K x → y < n → PEqualNP.UniformTemplate.adj m x y = true → y ≠ z → K y) →
    (∀ x : ℕ, ¬ K x) ∨ (∀ x : ℕ, x < n → x ≠ z → K x)) := by
  classical
  intro n m c proper unique hn
  have symmAdj (v w : ℕ) : PEqualNP.UniformTemplate.adj m v w =
      PEqualNP.UniformTemplate.adj m w v := by
    simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
    rw [min_comm v w, max_comm v w, bne_comm]
  have equalities (d : ℕ → Fin 3)
      (hd : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → d u ≠ d v)
      (x y : ℕ) (hx : x < n) (hy : y < n) : d x = d y ↔ c x = c y := by
    obtain ⟨π,hπ⟩ := unique d hd
    rw [hπ x hx,hπ y hy,π.injective.eq_iff]
  have recolor (v : ℕ) (k : Fin 3) (hv : v < n)
      (miss : ¬ ∃ w : ℕ, w < n ∧ PEqualNP.UniformTemplate.adj m v w = true ∧ c w = k)
      (w : ℕ) (hw : w < n) (hne : w ≠ v) : k = c w ↔ c v = c w := by
    let d (x : ℕ) := if x = v then k else c x
    have hd : ∀ a b : ℕ, a < n → b < n → PEqualNP.UniformTemplate.adj m a b = true → d a ≠ d b := by
      intro a b ha hb he
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst a; subst b; simp [PEqualNP.UniformTemplate.adj] at he
      · subst a; simpa [d,hbv] using (fun e => miss ⟨b,hb,he,Eq.symm e⟩ : k ≠ c b)
      · subst b; rw [symmAdj] at he
        simpa [d,hav] using (fun e => miss ⟨a,ha,he,e⟩ : c a ≠ k)
      · simpa [d,hav,hbv] using proper a b ha hb he
    simpa [d,hne] using equalities d hd v w hv hw
  have used (k : Fin 3) : ∃ v : ℕ, v < n ∧ c v = k := by
    by_contra none
    have inj : Function.Injective (fun i : Fin 3 => c i.val) := by
      intro a b eq
      by_contra ab
      have ha : a.val < n := lt_of_lt_of_le a.isLt hn
      have hb : b.val < n := lt_of_lt_of_le b.isLt hn
      have miss : ¬ ∃ w : ℕ, w < n ∧ PEqualNP.UniformTemplate.adj m a.val w = true ∧ c w = k :=
        fun ⟨w,hw,_,e⟩ => none ⟨w,hw,e⟩
      exact none ⟨b.val,hb,((recolor a.val k ha miss b.val hb
        (fun e => ab (Fin.ext e.symm))).2 eq).symm⟩
    obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) k
    exact none ⟨i.val,lt_of_lt_of_le i.isLt hn,hi⟩
  have neighbours (v : ℕ) (k : Fin 3) (hv : v < n) (hk : k ≠ c v) :
      ∃ w : ℕ, w < n ∧ PEqualNP.UniformTemplate.adj m v w = true ∧ c w = k := by
    by_contra miss
    obtain ⟨w,hw,he⟩ := used k
    have wv : w ≠ v := fun e => hk (e ▸ he.symm)
    exact hk (he.symm.trans ((recolor v k hv miss w hw wv).1 he.symm).symm)
  have connected (a b : Fin 3) (K : ℕ → Prop) (hab : a ≠ b)
      (bounds : ∀ x : ℕ, K x → x < n ∧ (c x = a ∨ c x = b))
      (closed : ∀ x y : ℕ, K x → y < n → PEqualNP.UniformTemplate.adj m x y = true →
        (c y = a ∨ c y = b) → K y) :
      (∀ x : ℕ, ¬ K x) ∨ (∀ x : ℕ, x < n → (c x = a ∨ c x = b) → K x) := by
    by_cases ex : ∃ v, K v
    · right
      obtain ⟨v,hv⟩ := ex
      let d (x : ℕ) := if K x then Equiv.swap a b (c x) else c x
      have cross (x y : ℕ) (kx : K x) (ky : ¬ K y) (hy : y < n)
          (he : PEqualNP.UniformTemplate.adj m x y = true) : d x ≠ d y := by
        have hya : c y ≠ a := fun e => ky (closed x y kx hy he (Or.inl e))
        have hyb : c y ≠ b := fun e => ky (closed x y kx hy he (Or.inr e))
        rcases (bounds x kx).2 with h | h
        · simpa [d,kx,ky,h] using hyb.symm
        · simpa [d,kx,ky,h] using hya.symm
      have hd : ∀ x y : ℕ, x < n → y < n → PEqualNP.UniformTemplate.adj m x y = true → d x ≠ d y := by
        intro x y hx hy he
        by_cases kx : K x <;> by_cases ky : K y
        · simpa [d,kx,ky] using proper x y hx hy he
        · exact cross x y kx ky hy he
        · exact (cross y x ky kx hx ((symmAdj x y) ▸ he)).symm
        · simpa [d,kx,ky] using proper x y hx hy he
      intro y hy cy
      by_contra ky
      have e := equalities d hd v y (bounds v hv).1 hy
      rcases (bounds v hv).2 with cv | cv <;> rcases cy with cy | cy <;> simp [d,hv,ky,cv,cy,hab,hab.symm] at e
    · exact Or.inl (fun v hv => ex ⟨v,hv⟩)
  refine ⟨used,neighbours,connected,?_⟩
  intro z K hz kz bounds closed
  obtain ⟨a,b,hab,other⟩ := (by decide : ∀ t : Fin 3, ∃ a b : Fin 3, a ≠ b ∧
    ∀ j : Fin 3, (j = a ∨ j = b) ↔ j ≠ t) (c z)
  let J (x : ℕ) := K x ∧ c x ≠ c z
  have eject (y : ℕ) (h : c y ≠ c z) : y ≠ z := fun e => h (congrArg c e)
  have split := connected a b J hab
    (fun x hx => ⟨bounds x hx.1,(other _).2 hx.2⟩)
    (fun x y hx hy he hc => ⟨closed x y hx.1 hy he (eject y ((other _).1 hc)),(other _).1 hc⟩)
  have haz : a ≠ c z := (other a).1 (Or.inl rfl)
  rcases split with empty | full
  · left
    intro x kx
    by_cases ex : c x = c z
    · obtain ⟨w,hw,he,ew⟩ := neighbours x a (bounds x kx) (ex ▸ haz)
      exact empty w ⟨closed x w kx hw he (eject w (ew.trans_ne haz)),ew.trans_ne haz⟩
    · exact empty x ⟨kx,ex⟩
  · right
    intro x hx xz
    by_cases ex : c x = c z
    · obtain ⟨w,hw,he,ew⟩ := neighbours x a hx (ex ▸ haz)
      exact closed w x (full w hw (Or.inl ew)).1 hx ((symmAdj x w) ▸ he) xz
    · exact (full x hx ((other _).2 ex)).1
