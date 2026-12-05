import PEqualNP.Defs
import Mathlib.Order.Extension.Linear

namespace PEqualNP.Outside.L_lib_24596

private theorem assign {V : Type} (E : V × Bool → V × Bool → Prop)
    (skew : ∀ p q, E p q → E (q.1, !q.2) (p.1, !p.2))
    (no : ¬ ∃ v, Relation.TransGen E (v,true) (v,false) ∧
      Relation.TransGen E (v,false) (v,true)) :
    ∃ f : V → Bool, ∀ p q, E p q → f p.1 = p.2 → f q.1 = q.2 := by
  classical
  let pred (p : V × Bool) : Set (V × Bool) := {x | Relation.ReflTransGen E x p}
  let rank (p : V × Bool) := toLinearExtension (pred p)
  have mono {p q} (e : E p q) : rank p ≤ rank q :=
    toLinearExtension.monotone (show pred p ⊆ pred q from fun _ h => h.tail e)
  have diff (v : V) : rank (v,true) ≠ rank (v,false) := by
    intro h
    change pred (v,true) = pred (v,false) at h
    have reach (p : V × Bool) : p ∈ pred p := Relation.ReflTransGen.refl
    have ht := reach (v,true)
    have hf := reach (v,false)
    rw [h] at ht
    rw [← h] at hf
    apply no
    refine ⟨v, ?_, ?_⟩
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp ht).resolve_left (by simp)
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp hf).resolve_left (by simp)
  let f (v : V) := decide (rank (v,false) < rank (v,true))
  have spec (v : V) (s : Bool) : f v = s ↔ rank (v,!s) < rank (v,s) := by
    cases s
    · simp [f, lt_iff_le_and_ne, diff v, Ne.symm (diff v)]
    · simp [f]
  refine ⟨f, fun p q he hp => (spec _ _).2 ?_⟩
  exact lt_of_le_of_lt (mono (skew _ _ he))
    (lt_of_lt_of_le ((spec _ _).1 hp) (mono he))

end PEqualNP.Outside.L_lib_24596

theorem PEqualNP.Outside.L_lib_24596 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
  (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
  let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
  let same : Fin n → Fin n → Prop := fun u v =>
    adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
  let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
    rest p.1 ∧ rest q.1 ∧
    ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
     (p.2 = false ∧ q.2 = true ∧
       ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true))) := by
  classical
  intro n adj a b irr sym ab dom rest same step
  constructor
  · rintro ⟨c, proper⟩
    let third (v : Fin n) := c v ≠ c a ∧ c v ≠ c b
    let f (v : Fin n) := decide (third v)
    have cab := proper _ _ ab
    have valid : ∀ p q, step p q → f p.1 = p.2 → f q.1 = q.2 := by
      rintro ⟨u,s⟩ ⟨v,t⟩ ⟨hu,hv,h⟩
      dsimp only at h ⊢
      rcases h with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,h⟩
      · simp only [f, decide_eq_true_eq, decide_eq_false_iff_not, third]
        intro ⟨ua,ub⟩ ⟨va,vb⟩
        have uv := proper _ _ e
        omega
      · simp only [f, decide_eq_true_eq, decide_eq_false_iff_not, third]
        intro hn
        rcases h with ⟨e,ha,hb,_⟩ | ⟨rfl,ha,hb⟩
        · have uv := proper _ _ e
          rcases dom u hu.1 hu.2 with h | h
          · have ua := proper _ _ h
            have va := proper _ _ (ha ▸ h : adj a v = true)
            exact ⟨Ne.symm va, by grind⟩
          · have ub := proper _ _ h
            have vb := proper _ _ (hb ▸ h : adj b v = true)
            exact ⟨by grind, Ne.symm vb⟩
        · exact ⟨Ne.symm (proper _ _ ha), Ne.symm (proper _ _ hb)⟩
    have path {p q} (h : Relation.TransGen step p q) : f p.1 = p.2 → f q.1 = q.2 := by
      induction h with
      | single h => exact valid _ _ h
      | tail _ h ih => exact fun hp => valid _ _ h (ih hp)
    rintro ⟨v,h,k⟩
    cases hv : f v
    · exact Bool.noConfusion (hv.symm.trans (path k hv))
    · exact Bool.noConfusion (hv.symm.trans (path h hv))
  · intro no
    have skew : ∀ p q, step p q → step (q.1,!q.2) (p.1,!p.2) := by
      rintro ⟨u,s⟩ ⟨v,t⟩ ⟨hu,hv,h⟩
      refine ⟨hv,hu,?_⟩
      dsimp only at h ⊢
      rcases h with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,h⟩
      · exact Or.inl ⟨rfl,rfl,(sym v u).trans e⟩
      · refine Or.inr ⟨rfl,rfl,?_⟩
        rcases h with ⟨e,ha,hb,hn⟩ | ⟨rfl,ha,hb⟩
        · exact Or.inl ⟨(sym v u).trans e,ha.symm,hb.symm,by rwa [← ha, ← hb]⟩
        · exact Or.inr ⟨rfl,ha,hb⟩
    obtain ⟨f,valid⟩ := PEqualNP.Outside.L_lib_24596.assign step skew no
    let c (v : Fin n) : Fin 3 := if rest v ∧ f v = true then 2 else if adj a v then 1 else 0
    have ca : c a = 0 := by simp [c,rest,irr]
    have cb : c b = 1 := by simp [c,rest,ab]
    have force {v} (hv : rest v) (ha : adj a v = true) (hb : adj b v = true) :
        f v = true := by
      cases h : f v
      · exact h.symm.trans (valid (v,false) (v,true) ⟨hv,hv,Or.inr ⟨rfl,rfl,Or.inr ⟨rfl,ha,hb⟩⟩⟩ h)
      · rfl
    have anchorA {v} (h : adj a v = true) : c a ≠ c v := by
      rw [ca]; simp [c,h]; split <;> decide
    have anchorB {v} (h : adj b v = true) : c b ≠ c v := by
      rw [cb]
      by_cases hv : rest v
      · cases ha : adj a v
        · simp [c,hv,ha]; split <;> decide
        · simp [c,hv,force hv ha h]
      · simp only [rest,not_and_or,not_not] at hv
        rcases hv with rfl | rfl
        · rw [ca]; decide
        · simp [irr] at h
    refine ⟨c, fun u v e => ?_⟩
    by_cases ua : u = a
    · subst u; exact anchorA e
    by_cases ub : u = b
    · subst u; exact anchorB e
    by_cases va : v = a
    · subst v; exact Ne.symm (anchorA ((sym a u).trans e))
    by_cases vb : v = b
    · subst v; exact Ne.symm (anchorB ((sym b u).trans e))
    have hu : rest u := ⟨ua,ub⟩
    have hv : rest v := ⟨va,vb⟩
    have one : f u = true → f v = false :=
      valid (u,true) (v,false) ⟨hu,hv,Or.inl ⟨rfl,rfl,e⟩⟩
    have two (hs : same u v) : f u = false → f v = true :=
      valid (u,false) (v,true) ⟨hu,hv,Or.inr ⟨rfl,rfl,Or.inl ⟨e,hs⟩⟩⟩
    cases fu : f u <;> cases fv : f v
    · have du := dom u ua ub
      have dv := dom v va vb
      have nu := force hu
      have nv := force hv
      have ns : ¬ same u v := fun hs => Bool.noConfusion (fv.symm.trans (two hs fu))
      simp only [same] at ns
      cases au : adj a u <;> cases av : adj a v <;> simp [c,hu,hv,fu,fv,au,av] <;> grind
    · simp [c,hu,hv,fu,fv]; split <;> decide
    · simp [c,hu,hv,fu,fv]; split <;> decide
    · exact Bool.noConfusion (fv.symm.trans (one fu))
