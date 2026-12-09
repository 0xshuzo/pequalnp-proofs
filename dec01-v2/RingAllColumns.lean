import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingFrontier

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

def withoutColumn (k : Fin 20) : List Clause :=
  ((Cls (Ring 9 20) 0 10).zipIdx.filter fun p =>
    decide (p.2 < 2 ∨ (p.2 - 2) % 20 ≠ k.val)).map Prod.fst

def sat (assignment : ℕ) (c : Clause) : Prop :=
  ∃ l ∈ c, assignment.testBit l.1 = l.2

instance (assignment : ℕ) (c : Clause) : Decidable (sat assignment c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, assignment.testBit l.1 = l.2))

theorem resolution_sound (F : List Clause) (w : ℕ) (c : Clause) (m : ℕ)
    (ok : ∀ a ∈ F, sat m a) (der : Der F w c) : sat m c := by
  apply der (sat m) ok
  intro p n x hp hn _ _ _ _
  cases hx : m.testBit x
  · obtain ⟨l,hl,he⟩ := hp
    have ne : l ≠ (x,true) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩
  · obtain ⟨l,hl,he⟩ := hn
    have ne : l ≠ (x,false) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩

def target : Clause := {(11, true), (31, false), (51, true), (71, false), (111, true), (131, false), (150, true), (170, false)}

def models : Array ℕ := #[
  1532494079365645322701515905011843088423465923383919103,
  1532494079365645322701110258038366990650382195374948355,
  1532482387352546654210268812844810334649499916167544839,
  1532494079365645322701211668867788299532064052495254015,
  1532447311313250606202408051041444325903327500473729055,
  1532494079365645067489659584727609180590118359410409919,
  1532307007156066796986721243381008614662660893912334847,
  1531371646108174168412829064342994580259924504820056319,
  1531745790527331219842256128908118421909190399020761599,
  1532494079365645322701110258038366105207722187422172159,
  1532494087927745851135204356185379039164812136855110143,
  5984849205583279282024956505992082980621021898334719,
  11966775406475641567850477391060767621104719511420935,
  1532494079365645322706302537565750712476123056620175361,
  1532494216381597698125327773883022747360545293667893759,
  95775125303230986086149614046789933087757371042168833,
  1532495358179577988404319310995272488408182717836820511,
  383118039215846356280734422154620975828383199441453057,
  1532494810140158363108524697075118992382382028938018817,
  1532494079365645322701191387077154682492293309919134207]

private theorem verified : ∀ k : Fin 20,
    (∀ a ∈ withoutColumn k, sat (models[k.val]!) a) ∧ ¬ sat (models[k.val]!) target := by
  decide +kernel

theorem each_column_is_necessary (k : Fin 20) (w : ℕ) (c : Clause) (sub : c ⊆ target) :
    ¬ Der (withoutColumn k) w c := by
  intro derivation
  have v := verified k
  obtain ⟨l,hl,hv⟩ := resolution_sound _ _ _ _ v.1 derivation
  exact v.2 ⟨l,sub hl,hv⟩

end RingFrontier
