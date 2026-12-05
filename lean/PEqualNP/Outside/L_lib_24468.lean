import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24468_aux

/-- The forcing relation: if `p.1` takes colour `p.2`, then `q.1` must take `q.2`. -/
abbrev Fr {n : ℕ} (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin 3))
    (p q : Fin n × Fin 3) : Prop :=
  adj p.1 q.1 = true ∧ p.2 ∈ L q.1 ∧ q.2 ∈ L q.1 ∧ p.2 ≠ q.2

theorem two_cases {s : Finset (Fin 3)} (hs : s.card = 2) {x y z : Fin 3}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hz : z ∈ s) : z = x ∨ z = y := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

theorem exists_other {s : Finset (Fin 3)} (hs : s.card = 2) {x : Fin 3} (hx : x ∈ s) :
    ∃ y ∈ s, y ≠ x := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h
  · exact ⟨b, by simp, fun e => hab (h.symm.trans e.symm)⟩
  · exact ⟨a, by simp, fun e => hab (e.trans h)⟩

variable {n : ℕ} {adj : Fin n → Fin n → Bool} {L : Fin n → Finset (Fin 3)}

theorem reach_valid {p q : Fin n × Fin 3} (hp : p.2 ∈ L p.1)
    (h : Relation.ReflTransGen (Fr adj L) p q) : q.2 ∈ L q.1 := by
  induction h with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.2.2.1

theorem fr_symm (hsym : ∀ u v, adj u v = adj v u) (hL : ∀ v, (L v).card = 2)
    {p q : Fin n × Fin 3} (hp : p.2 ∈ L p.1) (h : Fr adj L p q)
    {x y : Fin 3} (hx : x ∈ L q.1) (hxq : x ≠ q.2) (hy : y ∈ L p.1) (hyp : y ≠ p.2) :
    Fr adj L (q.1, x) (p.1, y) := by
  obtain ⟨hadj, h1, h2, hne⟩ := h
  have hx' : x = p.2 := by
    rcases two_cases (hL q.1) h1 h2 hne hx with e | e
    · exact e
    · exact absurd e hxq
  subst hx'
  refine ⟨?_, hp, hy, fun e => hyp e.symm⟩
  show adj q.1 p.1 = true
  rw [hsym]
  exact hadj

theorem reach_symm (hsym : ∀ u v, adj u v = adj v u) (hL : ∀ v, (L v).card = 2)
    {p q : Fin n × Fin 3} (hp : p.2 ∈ L p.1)
    (h : Relation.ReflTransGen (Fr adj L) p q) :
    ∀ {x y : Fin 3}, x ∈ L q.1 → x ≠ q.2 → y ∈ L p.1 → y ≠ p.2 →
      Relation.ReflTransGen (Fr adj L) (q.1, x) (p.1, y) := by
  induction h with
  | refl =>
    intro x y hx hxq hy hyp
    rcases two_cases (hL p.1) hp hy (Ne.symm hyp) hx with e | e
    · exact absurd e hxq
    · subst e
      exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    intro x y hx hxc hy hyp
    have hb : b.2 ∈ L b.1 := reach_valid hp hab
    obtain ⟨z, hz, hzb⟩ := exists_other (hL b.1) hb
    have h1 : Fr adj L (c.1, x) (b.1, z) := fr_symm hsym hL hb hbc hx hxc hz hzb
    exact Relation.ReflTransGen.head h1 (ih hz hzb hy hyp)

theorem col_reach (hL : ∀ v, (L v).card = 2) {c : Fin n → Fin 3} (hc : ∀ v, c v ∈ L v)
    (hpr : ∀ u v, adj u v = true → c u ≠ c v) {p q : Fin n × Fin 3}
    (h : Relation.ReflTransGen (Fr adj L) p q) (h0 : c p.1 = p.2) : c q.1 = q.2 := by
  induction h with
  | refl => exact h0
  | @tail b d hab hbd ih =>
    obtain ⟨hadj, h1, h2, hne⟩ := hbd
    rcases two_cases (hL d.1) h1 h2 hne (hc d.1) with e | e
    · exact absurd (ih.trans e.symm) (hpr _ _ hadj)
    · exact e

theorem closed_reach {S : Set (Fin n × Fin 3)}
    (hC : ∀ p q, p ∈ S → Fr adj L p q → q ∈ S)
    {p q : Fin n × Fin 3} (h : Relation.ReflTransGen (Fr adj L) p q) (hp : p ∈ S) : q ∈ S := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact hC _ _ ih hbc

theorem finish (hL : ∀ v, (L v).card = 2) (S : Set (Fin n × Fin 3))
    (hV : ∀ p ∈ S, p.2 ∈ L p.1) (hC : ∀ p q, p ∈ S → Fr adj L p q → q ∈ S)
    (hU : ∀ w x y, (w, x) ∈ S → (w, y) ∈ S → x = y)
    (hcov : ∀ v, ∃ x, (v, x) ∈ S) :
    ∃ c : Fin n → Fin 3, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v := by
  choose c hc using hcov
  refine ⟨c, fun v => hV _ (hc v), ?_⟩
  intro u v huv e
  have hv : c v ∈ L v := hV _ (hc v)
  obtain ⟨y, hy, hyv⟩ := exists_other (hL v) hv
  have h1 : Fr adj L (u, c u) (v, y) := by
    refine ⟨huv, ?_, hy, ?_⟩
    · show c u ∈ L v
      rw [e]
      exact hv
    · show c u ≠ y
      rw [e]
      exact fun h => hyv h.symm
  have h2 : (v, y) ∈ S := hC _ _ (hc u) h1
  exact hyv (hU v (c v) y (hc v) h2).symm

theorem extend (hsym : ∀ u v, adj u v = adj v u) (hL : ∀ v, (L v).card = 2)
    (hno : ¬ ∃ (v : Fin n) (a b : Fin 3), a ∈ L v ∧ b ∈ L v ∧ a ≠ b ∧
      Relation.ReflTransGen (Fr adj L) (v, a) (v, b) ∧
      Relation.ReflTransGen (Fr adj L) (v, b) (v, a))
    (S : Set (Fin n × Fin 3))
    (hV : ∀ p ∈ S, p.2 ∈ L p.1) (hC : ∀ p q, p ∈ S → Fr adj L p q → q ∈ S)
    (hU : ∀ w x y, (w, x) ∈ S → (w, y) ∈ S → x = y)
    (v : Fin n) (hv : ∀ x, (v, x) ∉ S) :
    ∃ S' : Set (Fin n × Fin 3), S ⊆ S' ∧ (∀ p ∈ S', p.2 ∈ L p.1) ∧
      (∀ p q, p ∈ S' → Fr adj L p q → q ∈ S') ∧
      (∀ w x y, (w, x) ∈ S' → (w, y) ∈ S' → x = y) ∧ ∃ x, (v, x) ∈ S' := by
  obtain ⟨a, b, ha, hb, hab, hnr⟩ : ∃ a b : Fin 3, a ∈ L v ∧ b ∈ L v ∧ a ≠ b ∧
      ¬ Relation.ReflTransGen (Fr adj L) (v, a) (v, b) := by
    obtain ⟨a0, b0, h01, he⟩ := Finset.card_eq_two.mp (hL v)
    have ha0 : a0 ∈ L v := by rw [he]; simp
    have hb0 : b0 ∈ L v := by rw [he]; simp
    by_cases h : Relation.ReflTransGen (Fr adj L) (v, a0) (v, b0)
    · exact ⟨b0, a0, hb0, ha0, Ne.symm h01,
        fun h' => hno ⟨v, a0, b0, ha0, hb0, h01, h, h'⟩⟩
    · exact ⟨a0, b0, ha0, hb0, h01, h⟩
  refine ⟨S ∪ {q | Relation.ReflTransGen (Fr adj L) (v, a) q}, Set.subset_union_left,
    ?_, ?_, ?_, ⟨a, Or.inr Relation.ReflTransGen.refl⟩⟩
  · rintro p (hp | hp)
    · exact hV p hp
    · exact reach_valid ha hp
  · rintro p q (hp | hp) hpq
    · exact Or.inl (hC p q hp hpq)
    · exact Or.inr (Relation.ReflTransGen.tail hp hpq)
  · rintro w x y (hx | hx) (hy | hy)
    · exact hU w x y hx hy
    · by_contra hxy
      have hy' : Relation.ReflTransGen (Fr adj L) (v, a) (w, y) := hy
      have hxL : x ∈ L w := hV _ hx
      have h3 := reach_symm hsym hL ha hy' hxL hxy hb (Ne.symm hab)
      exact hv b (closed_reach hC h3 hx)
    · by_contra hxy
      have hx' : Relation.ReflTransGen (Fr adj L) (v, a) (w, x) := hx
      have hyL : y ∈ L w := hV _ hy
      have h3 := reach_symm hsym hL ha hx' hyL (Ne.symm hxy) hb (Ne.symm hab)
      exact hv b (closed_reach hC h3 hy)
    · by_contra hxy
      have hx' : Relation.ReflTransGen (Fr adj L) (v, a) (w, x) := hx
      have hy' : Relation.ReflTransGen (Fr adj L) (v, a) (w, y) := hy
      have hyL : y ∈ L w := reach_valid ha hy'
      have h3 := reach_symm hsym hL ha hx' hyL (Ne.symm hxy) hb (Ne.symm hab)
      exact hnr (Relation.ReflTransGen.trans hy' h3)

theorem build (hsym : ∀ u v, adj u v = adj v u) (hL : ∀ v, (L v).card = 2)
    (hno : ¬ ∃ (v : Fin n) (a b : Fin 3), a ∈ L v ∧ b ∈ L v ∧ a ≠ b ∧
      Relation.ReflTransGen (Fr adj L) (v, a) (v, b) ∧
      Relation.ReflTransGen (Fr adj L) (v, b) (v, a))
    (U : Finset (Fin n)) :
    ∀ S : Set (Fin n × Fin 3), (∀ p ∈ S, p.2 ∈ L p.1) →
      (∀ p q, p ∈ S → Fr adj L p q → q ∈ S) →
      (∀ w x y, (w, x) ∈ S → (w, y) ∈ S → x = y) →
      (∀ w, w ∉ U → ∃ x, (w, x) ∈ S) →
      ∃ c : Fin n → Fin 3, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v := by
  induction U using Finset.induction_on with
  | empty =>
    intro S hV hC hU hcov
    exact finish hL S hV hC hU (fun w => hcov w (by simp))
  | @insert v U hvU ih =>
    intro S hV hC hU hcov
    by_cases hcv : ∃ x, (v, x) ∈ S
    · apply ih S hV hC hU
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        exact hcv
      · exact hcov w (by simp [hwv, hw])
    · have hcv2 : ∀ x, (v, x) ∉ S := fun x hx => hcv ⟨x, hx⟩
      obtain ⟨S', hsub, hV', hC', hU', hcv'⟩ := extend hsym hL hno S hV hC hU v hcv2
      apply ih S' hV' hC' hU'
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        exact hcv'
      · obtain ⟨x, hx⟩ := hcov w (by simp [hwv, hw])
        exact ⟨x, hsub hx⟩

end PEqualNP.Outside.L_lib_24468_aux

theorem PEqualNP.Outside.L_lib_24468 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin 3)),
  (∀ u v, adj u v = adj v u) → (∀ v, adj v v = false) → (∀ v, (L v).card = 2) →
  ((¬ ∃ c : Fin n → Fin 3, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v) ↔
   ∃ (v : Fin n) (a b : Fin 3), a ∈ L v ∧ b ∈ L v ∧ a ≠ b ∧
     Relation.ReflTransGen
       (fun (p q : Fin n × Fin 3) => adj p.1 q.1 = true ∧ p.2 ∈ L q.1 ∧ q.2 ∈ L q.1 ∧ p.2 ≠ q.2)
       (v, a) (v, b) ∧
     Relation.ReflTransGen
       (fun (p q : Fin n × Fin 3) => adj p.1 q.1 = true ∧ p.2 ∈ L q.1 ∧ q.2 ∈ L q.1 ∧ p.2 ≠ q.2)
       (v, b) (v, a)) := by
  intro n adj L hsym _hirr hL
  constructor
  · intro hnc
    by_contra hno
    exact hnc (PEqualNP.Outside.L_lib_24468_aux.build (adj := adj) (L := L) hsym hL hno Finset.univ ∅ (by simp) (by simp) (by simp)
      (fun w hw => absurd (Finset.mem_univ w) hw))
  · rintro ⟨v, a, b, ha, hb, hab, h1, h2⟩ ⟨c, hc, hpr⟩
    rcases PEqualNP.Outside.L_lib_24468_aux.two_cases (hL v) ha hb hab (hc v) with e | e
    · exact hab (e.symm.trans (PEqualNP.Outside.L_lib_24468_aux.col_reach (adj := adj) hL hc hpr h1 e))
    · exact hab ((PEqualNP.Outside.L_lib_24468_aux.col_reach (adj := adj) hL hc hpr h2 e).symm.trans e)
