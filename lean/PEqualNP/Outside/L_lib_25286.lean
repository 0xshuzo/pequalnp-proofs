import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25286
def mix {n k : ℕ} (S : Finset (Fin n)) (p q : Fin n → Fin k) (x : Fin n) : Fin k :=
  if x ∈ S then p x else q x

def putAt {n k : ℕ} (a : Fin n) (j : Fin k) (f : Fin n → Fin k) (x : Fin n) : Fin k :=
  if x = a then j else f x

lemma glue {n k : ℕ} {S : Finset (Fin n)} {a : Fin n} {j : Fin k}
    {adj : Fin n → Fin n → Bool} {p q : Fin n → Fin k}
    (ha : a ∈ S) (cut : ∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false)
    (hp : (∀ u v, u ∈ S → v ∈ S → adj u v = true → p u ≠ p v) ∧ p a = j)
    (hq : (∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → q u ≠ q v) ∧ q a = j) :
    (∀ u v, adj u v = true → mix S p q u ≠ mix S p q v) ∧ mix S p q a = j := by
  have right (u : Fin n) (h : u ∉ S ∨ u = a) : mix S p q u = q u := by
    rcases h with h | rfl
    · simp [mix,h]
    · simp [mix,ha,hp.2,hq.2]
  refine ⟨?_, by simp [mix,ha,hp.2]⟩
  intro u v e
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simpa [mix,hu,hv] using hp.1 u v hu hv e
    · by_cases h : u = a
      · rw [right u (Or.inr h),right v (Or.inl hv)]
        exact hq.1 u v (Or.inr h) (Or.inl hv) e
      · simp [(cut u v hu h hv).1] at e
  · by_cases hv : v ∈ S
    · by_cases h : v = a
      · rw [right u (Or.inl hu),right v (Or.inr h)]
        exact hq.1 u v (Or.inl hu) (Or.inr h) e
      · simp [(cut v u hv h hu).2] at e
    · rw [right u (Or.inl hu),right v (Or.inl hv)]
      exact hq.1 u v (Or.inl hu) (Or.inl hv) e

lemma factor (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n)
    (j : Fin k) (ha : a ∈ S)
    (cut : ∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) :
    (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card * k ^ n =
    k * ((Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) ∧ c a = j).card *
    (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v) ∧ c a = j).card) := by
  classical
  let U := Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j
  let L := Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) ∧ c a = j
  let R := Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v) ∧ c a = j
  let f : (U × (Fin n → Fin k)) → (Fin k × L × R) := fun ⟨c,d⟩ => by
    have hc := (Finset.mem_filter.mp c.property).2
    refine ⟨d a,⟨mix S c.val d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩,
      ⟨putAt a j (mix S d c.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩⟩
    · intro u v hu hv e
      simpa [mix,hu,hv] using hc.1 u v e
    · simpa [mix,ha] using hc.2
    · have eq (x : Fin n) (h : x ∉ S ∨ x = a) : putAt a j (mix S d c.val) x = c.val x := by
        by_cases hx : x = a
        · subst x
          simp [putAt,hc.2]
        · simp [putAt,hx,mix,h.resolve_right hx]
      intro u v hu hv e
      rw [eq u hu,eq v hv]
      exact hc.1 u v e
    · simp [putAt]
  let g : (Fin k × L × R) → (U × (Fin n → Fin k)) := fun ⟨t,p,q⟩ =>
    ⟨⟨mix S p.val q.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,glue ha cut
      (Finset.mem_filter.mp p.property).2 (Finset.mem_filter.mp q.property).2⟩⟩,
      putAt a t (mix S q.val p.val)⟩
  let e : (U × (Fin n → Fin k)) ≃ (Fin k × L × R) :=
    { toFun := f, invFun := g,
      left_inv := by
        rintro ⟨c,d⟩
        apply Prod.ext
        · apply Subtype.ext
          funext x
          by_cases h : x = a
          · subst x; simp [f,g,mix,putAt,ha]
          · by_cases hx : x ∈ S <;> simp [f,g,mix,putAt,h,hx]
        · funext x
          by_cases h : x = a
          · subst x; simp [f,g,mix,putAt]
          · by_cases hx : x ∈ S <;> simp [f,g,mix,putAt,h,hx]
      right_inv := by
        rintro ⟨t,p,q⟩
        have hq := (Finset.mem_filter.mp q.property).2.2
        apply Prod.ext
        · simp [f,g,putAt]
        · apply Prod.ext
          · apply Subtype.ext
            funext x
            by_cases h : x = a
            · subst x; simp [f,g,mix,putAt,ha]
            · by_cases hx : x ∈ S <;> simp [f,g,mix,putAt,h,hx]
          · apply Subtype.ext
            funext x
            by_cases h : x = a
            · subst x; simp [f,g,mix,putAt,hq]
            · by_cases hx : x ∈ S <;> simp [f,g,mix,putAt,h,hx] }
  have card := Fintype.card_congr e
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using card
end PEqualNP.Outside.L_lib_25286

theorem PEqualNP.Outside.L_lib_25286 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n) (j : Fin k), a ∈ S →
  (∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) →
  (Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card * k ^ n =
  k * ((Finset.univ.filter fun c : Fin n → Fin k => (∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) ∧ c a = j).card *
  (Finset.univ.filter fun c : Fin n → Fin k =>
      (∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v) ∧ c a = j).card) := PEqualNP.Outside.L_lib_25286.factor
