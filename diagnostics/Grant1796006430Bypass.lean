import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18894.Bypass
abbrev Val (n : Nat) := Fin n → Bool
def Any {n : Nat} (S : Finset (Fin n)) (x : Val n) : Prop := ∃ i∈S, x i=true
def basis {n : Nat} (i : Fin n) : Val n := fun j => decide (j=i)
lemma onBasis {n : Nat} (i : Fin n) (S : Finset (Fin n)) : Any S (basis i) ↔ i∈S := by
  simp [Any,basis]
lemma basis_le {n : Nat} {x : Val n} {i : Fin n} (h : x i=true) : basis i≤x := by
  intro j
  by_cases e : j=i
  · subst j
    simp [basis,h]
  · simp [basis,e]
lemma linearFactor {n : Nat} (S : Finset (Fin n)) (A B : Val n → Prop)
    (am : Monotone A) (bm : Monotone B) (bound : ∀ x, A x ∧ B x → Any S x) :
    (∀ x, A x → Any S x) ∨ (∀ x,B x → Any S x) := by
  classical
  let z : Val n := fun i => decide (i∉S)
  have none : ¬Any S z := by
    rintro ⟨i,hi,h⟩
    simp [z,hi] at h
  have below (x : Val n) (off : ¬Any S x) : x≤z := by
    intro i
    by_cases hi : i∈S
    · have hx : x i=false := Bool.eq_false_iff.mpr (fun yes => off ⟨i,hi,yes⟩)
      simp [z,hi,hx]
    · simp [z,hi]
  have extend (P : Val n → Prop) (mon : Monotone P) (hz : ¬P z) : ∀ x,P x → Any S x := by
    intro x hx
    by_contra h
    exact hz (mon (below x h) hx)
  by_cases ha : A z
  · exact Or.inr (extend B bm (fun hb => none (bound z ⟨ha,hb⟩)))
  · exact Or.inl (extend A am ha)

theorem tailBypass {n : Nat} {K : Type} [DecidableEq K] (S : K → Finset (Fin n))
    (dis : ∀ i j, i≠j → Disjoint (S i) (S j)) (T : Finset K)
    (A B Main MainRest : Val n → Prop) (Read : Prop) (R : K → Val n → Prop)
    (am : Monotone A) (bm : Monotone B) (rm : ∀ j, Monotone (R j))
    (scalar : ∀ x, Main x ↔ MainRest x ∨ Read ∧ A x ∧ B x)
    (ports : ∀ j x, Any (S j) x ↔ R j x ∨ j∈T ∧ A x ∧ B x)
    (dirty : ∃ x, A x ∧ B x ∧ ¬Main x) :
    ∃ F : Val n → Prop, (F=(fun _ => False) ∨ F=A ∨ F=B) ∧
      (∀ x, Main x ↔ MainRest x ∨ Read ∧ F x) ∧
      (∀ j x, Any (S j) x ↔ R j x ∨ j∈T ∧ F x) := by
  classical
  obtain ⟨bad,ha,hb,fail⟩ := dirty
  have quiet : ¬Read := fun r => fail ((scalar bad).mpr (Or.inr ⟨r,ha,hb⟩))
  have main' (F : Val n → Prop) (x : Val n) : Main x ↔ MainRest x ∨ Read ∧ F x := by
    simpa [quiet] using scalar x
  by_cases singleton : ∃ i : Fin n, A (basis i) ∧ B (basis i)
  · obtain ⟨i,ai,bi⟩ := singleton
    by_cases nonempty : T.Nonempty
    · obtain ⟨j,hj⟩ := nonempty
      have common (k : K) (hk : k∈T) : i∈S k :=
        (onBasis i (S k)).mp ((ports k _).mpr (Or.inr ⟨hk,ai,bi⟩))
      have unique (k : K) (hk : k∈T) : k=j := by
        by_contra ne
        exact Finset.disjoint_left.mp (dis k j ne) (common k hk) (common j hj)
      have ab (x : Val n) (h : A x ∧ B x) : Any (S j) x := (ports j x).mpr (Or.inr ⟨hj,h⟩)
      have finish (F : Val n → Prop) (limit : ∀ x, F x → Any (S j) x) (up : ∀ x, A x ∧ B x → F x) :
          ∀ k x, Any (S k) x ↔ R k x ∨ k∈T ∧ F x := by
        intro k x
        constructor
        · intro hit
          rcases (ports k x).mp hit with r|⟨hk,a,b⟩
          · exact Or.inl r
          · exact Or.inr ⟨hk,up x ⟨a,b⟩⟩
        · rintro (r|⟨hk,hf⟩)
          · exact (ports k x).mpr (Or.inl r)
          · rw [unique k hk]
            exact limit x hf
      rcases linearFactor (S j) A B am bm ab with la|lb
      · exact ⟨A,Or.inr (Or.inl rfl),main' A,finish A la (fun _ h => h.1)⟩
      · exact ⟨B,Or.inr (Or.inr rfl),main' B,finish B lb (fun _ h => h.2)⟩
    · refine ⟨fun _ => False,Or.inl rfl,main' _,?_⟩
      intro j x
      have no : j∉T := fun h => nonempty ⟨j,h⟩
      simpa [no] using ports j x
  · refine ⟨fun _ => False,Or.inl rfl,main' _,?_⟩
    intro j x
    constructor
    · rintro ⟨i,hi,on⟩
      have b := (ports j (basis i)).mp ((onBasis i _).mpr hi)
      rcases b with r|⟨_,ai,bi⟩
      · exact Or.inl (rm j (basis_le on) r)
      · exact (singleton ⟨i,ai,bi⟩).elim
    · rintro (r|⟨_,h⟩)
      · exact (ports j x).mpr (Or.inl r)
      · exact h.elim

abbrev I := Fin 13
abbrev V := Fin 26
open PEqualNP.HeptadCover
def direction (p : I) : Finset V := Finset.univ.filter fun v =>
  decide (∃ l : I, l≠0 ∧ p∈singerLines3 l ∧ v=Fin.natAdd 13 l)
theorem parallelDisjoint : ∀ p q : I, p∈singerLines3 0 → q∈singerLines3 0 → p≠q →
    Disjoint (direction p) (direction q) := by decide +kernel
end PEqualNP.Outside.L_meta_18894.Bypass
