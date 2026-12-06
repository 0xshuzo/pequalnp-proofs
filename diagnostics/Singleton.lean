import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_705

universe u v
variable {X : Type u} {Z : Type v}

private def Owned (f : X → X → Bool) :=
  (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y)

private def Game (W : X → X → Z → Prop) : ℕ → (X → X → Prop) → Prop
  | 0, G => ∃ z, ∀ x y, G x y → W x y z
  | k+1, G => ∃ f, Owned f ∧ ∀ b, Game W k (fun x y => G x y ∧ f x y = b)

private theorem weaken {W : X → X → Z → Prop} {k : ℕ} {G G' : X → X → Prop}
    (h : ∀ x y, G' x y → G x y) (p : Game W k G) : Game W k G' := by
  induction k generalizing G G' with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨z, fun x y h' => hz x y (h x y h')⟩
  | succ k ih =>
    obtain ⟨f, hf, p⟩ := p
    exact ⟨f, hf, fun b => ih (fun x y hx => ⟨h x y hx.1, hx.2⟩) (p b)⟩

private theorem pad {W : X → X → Z → Prop} {G : X → X → Prop} {d k : ℕ}
    (h : d ≤ k) (p : Game W d G) : Game W k G := by
  induction h with
  | refl => exact p
  | step _ ih =>
    exact ⟨fun _ _ => false, Or.inl (by intros; rfl),
      fun _ => weaken (fun _ _ hx => hx.1) ih⟩

private theorem bitQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (f : X → X → Bool) (hf : Owned f)
    (cont : ∀ b, Game W k (fun x y => G x y ∧ f x y = b)) :
    Game W (k+1) G := ⟨f, hf, cont⟩

private theorem numQuery {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (a : ℕ) (f : X → X → ℕ)
    (hf : (∀ x y y', f x y = f x y') ∨ (∀ x x' y, f x y = f x' y))
    (bound : ∀ x y, G x y → f x y < 2^a)
    (cont : ∀ r, Game W k (fun x y => G x y ∧ f x y = r)) : Game W (k+a) G := by
  induction a generalizing G f with
  | zero =>
    exact weaken (fun x y h => ⟨h, by have := bound x y h; simpa using this⟩) (cont 0)
  | succ a ih =>
    apply bitQuery (fun x y => decide (f x y % 2 = 1))
    · rcases hf with h | h
      · left; intro x y y'; dsimp only; rw [h x y y']
      · right; intro x x' y; dsimp only; rw [h x x' y]
    intro b
    apply ih (f := fun x y => f x y / 2)
    · rcases hf with h | h
      · left; intro x y y'; rw [h x y y']
      · right; intro x x' y; rw [h x x' y]
    · intro x y hx
      have hh := bound x y hx.1
      rw [pow_succ] at hh
      omega
    · intro r
      apply weaken _ (cont (2*r + (if b then 1 else 0)))
      rintro x y ⟨⟨hg, hb⟩, hr⟩
      refine ⟨hg, ?_⟩
      change f x y / 2 = r at hr
      cases b <;> simp_all <;> omega

private def Local {d : ℕ} (τ : X → X → Fin d → Bool) :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)

private theorem realize {W : X → X → Z → Prop} {k : ℕ} {G : X → X → Prop}
    (p : Game W k G) : ∃ (τ : X → X → Fin k → Bool) (o : (Fin k → Bool) → Z),
      Local τ ∧ ∀ x y, G x y → W x y (o (τ x y)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨z, hz⟩ := p
    exact ⟨fun _ _ => Fin.elim0, fun _ => z, fun t => t.elim0, hz⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := p
    choose τ o hloc hw using fun b => ih (hp b)
    let tr : X → X → Fin (k+1) → Bool := fun x y => Fin.cons (f x y) (τ (f x y) x y)
    refine ⟨tr, fun w => o (w 0) (Fin.tail w), ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · intro w
        rcases hf with h | h
        · exact Or.inl (fun x y y' _ _ => h x y y')
        · exact Or.inr (fun x x' y _ _ => h x x' y)
      · intro w
        have past {x y : X} (h : ∀ u < i.succ, tr x y u = w u) :
            f x y = w 0 ∧ ∀ u < i, τ (w 0) x y u = Fin.tail w u := by
          have he := h 0 (by simp)
          change f x y = w 0 at he
          refine ⟨he, fun u hu => ?_⟩
          simpa [tr, he, Fin.tail] using h u.succ (Fin.succ_lt_succ_iff.mpr hu)
        rcases hloc (w 0) i (Fin.tail w) with h | h
        · left
          intro x y y' h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x y y' (past h₁).2 (past h₂).2
        · right
          intro x x' y h₁ h₂
          simpa [tr, (past h₁).1, (past h₂).1] using h x x' y (past h₁).2 (past h₂).2
    · intro x y hg
      simpa [tr, Fin.tail] using hw (f x y) x y ⟨hg, rfl⟩

private theorem differing {n D : ℕ} (op : ℕ → Prop) (val : Finset (Fin n) → ℕ → Prop)
    (gate : ∀ S j, 1 ≤ j → j < 2^D → (val S j ↔
      ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
       (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (A B : Finset (Fin n)) (j : ℕ) (hj : 1 ≤ j) (hbig : j < 2^(D+1))
    (hp : val A j) (hm : ¬val B j) :
    ∃ q, 2^D ≤ q ∧ q < 2^(D+1) ∧ val A q ∧ ¬val B q := by
  classical
  by_cases hl : 2^D ≤ j
  · exact ⟨j,hl,hbig,hp,hm⟩
  have hs : j < 2^D := by omega
  have aa := (gate A j hj hs).mp hp
  have bb : ¬ ((op j ∧ val B (2*j) ∧ val B (2*j+1)) ∨
      (¬ op j ∧ (val B (2*j) ∨ val B (2*j+1)))) := fun h => hm ((gate B j hj hs).mpr h)
  have choice : (val A (2*j) ∧ ¬val B (2*j)) ∨ (val A (2*j+1) ∧ ¬val B (2*j+1)) := by tauto
  rw [pow_succ] at hbig ⊢
  rcases choice with h|h
  · exact (by simpa [pow_succ] using differing op val gate A B (2*j) (by omega)
      (by rw [pow_succ];omega) h.1 h.2)
  · exact (by simpa [pow_succ] using differing op val gate A B (2*j+1) (by omega)
      (by rw [pow_succ];omega) h.1 h.2)
termination_by 2^D - j
decreasing_by all_goals omega

theorem positiveLeaf {n D : ℕ} (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop)
    (gate : ∀ S j, 1 ≤ j → j < 2^D → (val S j ↔
      ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
       (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaf : ∀ S j, 2^D ≤ j → j < 2^(D+1) → (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (u : Fin n) (B : Finset (Fin n)) (hu : u ∉ B)
    (on : val (insert u B) 1) (off : ¬val B 1) :
    ∃ q, 2^D ≤ q ∧ q < 2^(D+1) ∧ lit q = u ∧ sgn q := by
  classical
  have pos : 0<2^D := by positivity
  obtain ⟨q,lo,hi,ap,bp⟩ := differing op val gate (insert u B) B 1 (by decide)
      (by rw [pow_succ]; omega) on off
  have yes := (leaf _ _ lo hi).mp ap
  have no := fun h => bp ((leaf _ _ lo hi).mpr h)
  have eq : lit q = u := by
    by_contra ne
    have same : lit q ∈ insert u B ↔ lit q ∈ B := by simp [ne]
    exact no (same.symm.trans yes)
  exact ⟨q,lo,hi,eq,yes.mp (by simp [eq])⟩

theorem singleton {n g D : ℕ} (hg : 1 ≤ g) (f : Finset (Fin n) → Prop)
    (op sgn : ℕ → Prop) (lit : ℕ → Fin n) (val : Finset (Fin n) → ℕ → Prop)
    (mono : ∀ s s' : Finset (Fin n), s ⊆ s' → 1 ≤ s.card → s'.card ≤ 1+g → f s → f s')
    (gate : ∀ S j, 1 ≤ j → j < 2^D → (val S j ↔
      ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
       (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaf : ∀ S j, 2^D ≤ j → j < 2^(D+1) → (val S j ↔ (lit j ∈ S ↔ sgn j)))
    (agree : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ 1+g → (val S 1 ↔ f S)) :
    ∃ (τ : Finset (Fin n) → Finset (Fin n) → Fin D → Bool) (o : (Fin D → Bool) → Fin n),
      Local τ ∧ ∀ x y : Finset (Fin n), x.card=1 → y.card=1+g → f x → ¬f y →
        o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  classical
  let G (x y : Finset (Fin n)) := x.card=1 ∧ y.card=1+g ∧ f x ∧ ¬ f y
  let P (x : Finset (Fin n)) (q : ℕ) := 2^D ≤ q ∧ q < 2^(D+1) ∧ lit q ∈ x
  have info {x y : Finset (Fin n)} (h : G x y) : ∃q,P x q := by
    obtain ⟨hx,hy,fx,fy⟩ := h
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hx
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < y.card by omega)
    have un : u ∉ y := fun hu => fy (mono _ _ (Finset.singleton_subset_iff.mpr hu)
      (by simp) (by omega) fx)
    have ne : u≠v := fun eq => un (eq ▸ hv)
    have uv : u ∉ ({v} : Finset (Fin n)) := by simpa using ne
    have pair : (insert u ({v} : Finset (Fin n))).card = 2 := by simp [uv]
    have fpair := mono _ (insert u {v}) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (by simp) (by omega) fx
    have fnot : ¬ f {v} := fun h => fy (mono _ _ (Finset.singleton_subset_iff.mpr hv)
      (by simp) (by omega) h)
    obtain ⟨q,lo,hi,eq,_⟩ := positiveLeaf op sgn lit val gate leaf u {v} uv
      ((agree _ (by omega) (by omega)).mpr fpair)
      (fun h => fnot ((agree _ (by simp) (by simp)).mp h))
    exact ⟨q,lo,hi,by simp [eq]⟩
  let addr (x : Finset (Fin n)) := if h : ∃q,P x q then Classical.choose h else 2^D
  have spec {x y : Finset (Fin n)} (h : G x y) : P x (addr x) := by
    have a := info h
    simpa [addr,dif_pos a] using Classical.choose_spec a
  let W (x y : Finset (Fin n)) (i : Fin n) := i∈x ∧ i∉y
  have game : Game W (0+D) G := by
    apply numQuery D (fun x _ => addr x - 2^D) (Or.inl (by intros; rfl))
    · intro x y h
      obtain ⟨lo,hi,_⟩ := spec h
      rw [pow_succ] at hi
      omega
    · intro r
      refine ⟨lit (2^D+r),?_⟩
      rintro x y ⟨h,hr⟩
      obtain ⟨lo,_,mem⟩ := spec h
      have eq : 2^D+r=addr x := by dsimp at hr;omega
      change lit (2^D+r) ∈ x ∧ lit (2^D+r) ∉ y
      rw [eq]
      refine ⟨mem,?_⟩
      obtain ⟨hx,hy,fx,fy⟩ := h
      obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hx
      have hit := Finset.mem_singleton.mp mem
      intro bad
      exact fy (mono _ _ (Finset.singleton_subset_iff.mpr (hit ▸ bad)) (by simp) (by omega) fx)
  have exactGame : Game W D G := by simpa using game
  obtain ⟨τ,o,loc,win⟩ := realize exactGame
  exact ⟨τ,o,loc,fun x y a b c e => win x y ⟨a,b,c,e⟩⟩
end PEqualNP.Outside.L_clb_705
