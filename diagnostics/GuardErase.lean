import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.GuardErase
variable {L R : Type}
def Hit (E : L → R → Prop) (X : L → Prop) (Y : R → Prop) :=
  ∃ p q, X p ∧ Y q ∧ E p q
def single {T : Type} (a : T) (t : T) : Prop := t=a
def pair {T : Type} (a b : T) (t : T) : Prop := t=a ∨ t=b
theorem atCell (E : L → R → Prop) (p : L) (q : R) :
    Hit E (single p) (single q) ↔ E p q := by
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact h
  · intro h; exact ⟨p,q,rfl,rfl,h⟩

variable (E P Q : L → R → Prop) (D : (L → Prop) → (R → Prop) → Prop)
def Mon : Prop := ∀ X Z Y W, (∀ p, X p → Z p) → (∀ q, Y q → W q) → D X Y → D Z W
def Realizes := ∀ X Y, Hit E X Y ↔ Hit P X Y ∨ (Hit Q X Y ∧ ¬D X Y)
def BadRow (p : L) := ∃ q, Q p q ∧ ¬E p q
def BadCol (q : R) := ∃ p, Q p q ∧ ¬E p q

theorem pure (ok : Realizes E P Q D) (p : L) (q : R) (h : P p q) : E p q :=
  (atCell E p q).mp ((ok _ _).mpr (Or.inl ((atCell P p q).mpr h)))

theorem mustMask (ok : Realizes E P Q D) {p : L} {q : R} (extra : Q p q) (bad : ¬E p q) :
    D (single p) (single q) := by
  classical
  by_contra h
  exact bad ((atCell E p q).mp ((ok _ _).mpr (Or.inr ⟨(atCell Q p q).mpr extra,h⟩)))

theorem forcedRow (ok : Realizes E P Q D) (mon : Mon D) {p : L} {q : R}
    (ep : E p q) (bad : BadRow E Q p) : P p q := by
  obtain ⟨r,qr,er⟩ := bad
  have mask : D (single p) (pair q r) :=
    mon _ _ _ _ (fun _ h => h) (fun _ h => Or.inr h) (mustMask E P Q D ok qr er)
  have e : Hit E (single p) (pair q r) := ⟨p,q,rfl,Or.inl rfl,ep⟩
  obtain ⟨u,v,up,hv,pv⟩ := ((ok _ _).mp e).resolve_right (fun h => h.2 mask)
  change u=p at up
  subst u
  rcases hv with eq | eq
  · exact eq ▸ pv
  · exact False.elim (er (pure E P Q D ok p r (eq ▸ pv)))

theorem forcedCol (ok : Realizes E P Q D) (mon : Mon D) {p : L} {q : R}
    (ep : E p q) (bad : BadCol E Q q) : P p q := by
  obtain ⟨r,qr,er⟩ := bad
  have mask : D (pair p r) (single q) :=
    mon _ _ _ _ (fun _ h => Or.inr h) (fun _ h => h) (mustMask E P Q D ok qr er)
  have e : Hit E (pair p r) (single q) := ⟨p,q,Or.inl rfl,rfl,ep⟩
  obtain ⟨u,v,hu,vq,pu⟩ := ((ok _ _).mp e).resolve_right (fun h => h.2 mask)
  change v=q at vq
  subst v
  rcases hu with eq | eq
  · exact eq ▸ pu
  · exact False.elim (er (pure E P Q D ok r q (eq ▸ pu)))

theorem deleteEither (ok : Realizes E P Q D) (mon : Mon D) (p : L) (q : R) :
    (E p q ↔ P p q ∨ (Q p q ∧ ¬ BadRow E Q p)) ∧
    (E p q ↔ P p q ∨ (Q p q ∧ ¬ BadCol E Q q)) := by
  classical
  have split (h : E p q) : P p q ∨ Q p q := by
    rcases (ok _ _).mp ((atCell E p q).mpr h) with z | z
    · exact Or.inl ((atCell P p q).mp z)
    · exact Or.inr ((atCell Q p q).mp z.1)
  constructor
  · constructor
    · intro h; by_cases b : BadRow E Q p
      · exact Or.inl (forcedRow E P Q D ok mon h b)
      · exact (split h).imp_right (fun t => ⟨t,b⟩)
    · rintro (h | ⟨h,b⟩)
      · exact pure E P Q D ok p q h
      · by_contra n
        exact b ⟨q,h,n⟩
  · constructor
    · intro h; by_cases b : BadCol E Q q
      · exact Or.inl (forcedCol E P Q D ok mon h b)
      · exact (split h).imp_right (fun t => ⟨t,b⟩)
    · rintro (h | ⟨h,b⟩)
      · exact pure E P Q D ok p q h
      · by_contra n
        exact b ⟨p,h,n⟩
end PEqualNP.Outside.L_meta_9753.GuardErase
