import Mathlib

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

namespace RingContraction

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

open Finset

def phi (f : ℕ → ℕ) (c : Clause) : Clause := c.image (fun p => (f p.1,p.2))

def regular (z : Clause) : Prop := ∀ p ∈ z, (p.1,!p.2) ∉ z
instance (z : Clause) : Decidable (regular z) := inferInstanceAs (Decidable (∀ p ∈ z, (p.1,!p.2) ∉ z))

private theorem reg_sub {s t : Clause} (h : s⊆t) (hr : regular t) : regular s :=
  fun p hp hc => hr p (h hp) (h hc)

private theorem reg_ins (t : Clause) (hr : regular t) (x : ℕ) (b : Bool)
    (absent : (x,!b)∉t) : regular (insert (x,b) t) := by
  intro p hp hc
  rcases mem_insert.mp hp with rfl|inT
  · rcases mem_insert.mp hc with eq|h
    · cases b <;> simp_all
    · exact absent h
  · rcases mem_insert.mp hc with eq|h
    · rcases p with ⟨j,k⟩
      cases k <;> cases b <;> simp_all
    · exact hr p inT h

private theorem safe_parent (R : Clause → Prop) (D t : Clause) (sub : D⊆t)
    (reg : regular t) (claim : ¬regular D ∨ ∃c,R c ∧ c⊆D) : ∃c,R c ∧ c⊆t := by
  rcases claim with h|⟨c,rc,sc⟩
  · exact (h (reg_sub sub reg)).elim
  · exact ⟨c,rc,sc.trans sub⟩

private theorem push (R : Clause → Prop) (w : ℕ)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈P.erase (x,true)∪N.erase (x,false) ∧
        (y,false)∈P.erase (x,true)∪N.erase (x,false)) →
      (P.erase (x,true)∪N.erase (x,false)).card≤w → R (P.erase (x,true)∪N.erase (x,false)))
    (P N t : Clause) (x : ℕ) (rp : ¬regular P ∨ ∃c,R c ∧ c⊆P)
    (rn : ¬regular N ∨ ∃c,R c ∧ c⊆N)
    (sp : P⊆insert (x,true) t) (sn : N⊆insert (x,false) t)
    (reg : regular t) (cap : t.card≤w) : ∃c,R c ∧ c⊆t := by
  by_cases hp : (x,true) ∈ t
  · exact safe_parent R P t (by simpa [insert_eq_of_mem hp] using sp) reg rp
  by_cases hn : (x,false) ∈ t
  · exact safe_parent R N t (by simpa [insert_eq_of_mem hn] using sn) reg rn
  obtain ⟨p,pR,ps⟩ := safe_parent R P _ sp (reg_ins t reg x true hn) rp
  obtain ⟨n,nR,ns⟩ := safe_parent R N _ sn (reg_ins t reg x false hp) rn
  have pe : p.erase (x,true) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ps (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  have ne : n.erase (x,false) ⊆ t := by
    intro j hj
    exact (mem_insert.mp (ns (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  by_cases Pp : (x,true)∈p
  · by_cases Nn : (x,false)∈n
    · have sub := union_subset pe ne
      refine ⟨_,rule p n x pR nR Pp Nn ?_ ((card_le_card sub).trans cap),sub⟩
      rintro ⟨v,h₁,h₂⟩
      exact reg (v,true) (sub h₁) (sub h₂)
    · exact ⟨n,nR,by simpa [erase_eq_of_notMem Nn] using ne⟩
  · exact ⟨p,pR,by simpa [erase_eq_of_notMem Pp] using pe⟩

theorem projection (F G : List Clause) (w : ℕ) (f : ℕ → ℕ)
    (axes : ∀ c ∈ F, ¬regular (phi f c) ∨ phi f c ∈ G)
    (proof : Der F w ∅) : Der G w ∅ := by
  intro R ax rule
  let Q := fun c => ¬regular (phi f c) ∨ ∃z,R z ∧ z ⊆ phi f c
  have de : Q ∅ := by
    apply proof Q
    · intro c hc
      rcases axes c hc with h|h
      · exact Or.inl h
      · exact Or.inr ⟨_,ax _ h,Subset.rfl⟩
    · intro p n x hP hN _ _ _ small
      let z := p.erase (x,true) ∪ n.erase (x,false)
      by_cases good : regular (phi f z)
      · apply Or.inr
        apply push R w rule _ _ _ (f x) hP hN _ _ good ((card_image_le).trans small)
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,true)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_left _ (mem_erase.mpr ⟨eq,hq⟩)))
        · intro j hj
          rcases mem_image.mp hj with ⟨q,hq,rfl⟩
          by_cases eq : q=(x,false)
          · subst q;exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ (mem_erase.mpr ⟨eq,hq⟩)))
      · exact Or.inl good
  change ¬regular (phi f ∅) ∨ ∃z,R z ∧ z⊆phi f ∅ at de
  rcases de with h|⟨z,hz,s⟩
  · exact (h (by simp [regular,phi])).elim
  · have ez : z=∅ := by simpa [phi] using s
    simpa [ez] using hz

def squeeze (a b v : ℕ) : ℕ :=
  (v/20)*(a+b) + (if v%20 < 10 then min (v%10) (a-1) else a + min (v%10) (b-1))

theorem projected_16_6 (w : ℕ) : Der (Cls (Ring 9 20) 0 10) w ∅ → Der (Cls (Ring 9 16) 0 6) w ∅ :=
  projection _ _ w (squeeze 6 10) (by decide)

theorem projected_16_8 (w : ℕ) : Der (Cls (Ring 9 20) 0 10) w ∅ → Der (Cls (Ring 9 16) 0 8) w ∅ :=
  projection _ _ w (squeeze 8 8) (by decide)

theorem projected_18_8 (w : ℕ) : Der (Cls (Ring 9 20) 0 10) w ∅ → Der (Cls (Ring 9 18) 0 8) w ∅ :=
  projection _ _ w (squeeze 8 10) (by decide)

end RingContraction
