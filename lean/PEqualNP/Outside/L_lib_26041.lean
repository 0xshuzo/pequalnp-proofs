import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26041_aux

open Finset

def len (F : List (List ℕ)) (c : ℕ) := (F.getD c []).length
def lit (F : List (List ℕ)) (c p : ℕ) := (F.getD c []).getD p 0
def var (F : List (List ℕ)) (c p : ℕ) := lit F c p / 2
def sign (F : List (List ℕ)) (c p : ℕ) := lit F c p % 2 == 1
def val (F : List (List ℕ)) (a : ℕ → Bool) (c p : ℕ) := a (var F c p) != sign F c p
def nae (F : List (List ℕ)) (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < len F c, ∃ q < len F c, val F a c p ≠ val F a c q
def nb (F : List (List ℕ)) (c : ℕ) := (range (len F c)).image (var F c)
def vars (F : List (List ℕ)) (D : Finset ℕ) := D.biUnion (nb F)
def bad (F : List (List ℕ)) (D : Finset ℕ) := ¬ ∃ a : ℕ → Bool, ∀ c ∈ D, nae F a c

lemma mem_nb (F : List (List ℕ)) (c v : ℕ) :
    v ∈ nb F c ↔ ∃ p < len F c, var F c p = v := by
  simp [nb, mem_image]

lemma matching (nb : ℕ → Finset ℕ) (R S : Finset ℕ) (k : ℕ)
    (hSR : S ⊆ R) (tight : S.card = (S.biUnion nb).card + k)
    (bound : ∀ X : Finset ℕ, X ⊆ R → X.card ≤ (X.biUnion nb).card + k) :
    ∃ g : ℕ → ℕ, Set.InjOn g (↑(R \ S) : Set ℕ) ∧
      ∀ c ∈ R \ S, g c ∈ nb c \ S.biUnion nb := by
  classical
  let U := R \ S
  let adj (c : ↥U) := nb c.val \ S.biUnion nb
  have hall (Y : Finset ↥U) : Y.card ≤ (Y.biUnion adj).card := by
    let X := Y.image Subtype.val
    have hxc : X.card = Y.card := card_image_of_injective _ Subtype.val_injective
    have hX : X ⊆ U := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      exact y.property
    have hsub : S ∪ X ⊆ R := by
      intro c hc
      rcases mem_union.mp hc with hs | hx
      · exact hSR hs
      · exact (mem_sdiff.mp (hX hx)).1
    have dis : Disjoint S X :=
      disjoint_left.mpr fun _ hs hx => (mem_sdiff.mp (hX hx)).2 hs
    have disV : Disjoint (S.biUnion nb) (Y.biUnion adj) := by
      refine disjoint_left.mpr ?_
      intro v hv₁ hv₂
      obtain ⟨y,hy,h⟩ := mem_biUnion.mp hv₂
      exact (mem_sdiff.mp h).2 hv₁
    have heq : (S ∪ X).biUnion nb = S.biUnion nb ∪ Y.biUnion adj := by
      ext v
      constructor
      · intro hv
        by_cases hs : v ∈ S.biUnion nb
        · exact mem_union_left _ hs
        · obtain ⟨c,hc,hv⟩ := mem_biUnion.mp hv
          rcases mem_union.mp hc with hc | hc
          · exact (hs (mem_biUnion.mpr ⟨c,hc,hv⟩)).elim
          · obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
            exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨hv,hs⟩⟩)
      · intro hv
        rcases mem_union.mp hv with hv | hv
        · obtain ⟨c,hc,hv⟩ := mem_biUnion.mp hv
          exact mem_biUnion.mpr ⟨c,mem_union_left _ hc,hv⟩
        · obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hv
          exact mem_biUnion.mpr ⟨y.val,mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩),
            (mem_sdiff.mp hv).1⟩
    have h := bound _ hsub
    rw [card_union_of_disjoint dis, hxc, heq, card_union_of_disjoint disV, tight] at h
    omega
  obtain ⟨g,gi,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective adj).mp hall
  let G (c : ℕ) := if h : c ∈ U then g ⟨c,h⟩ else 0
  refine ⟨G,?_,?_⟩
  · intro a ha b hb h
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    have e : g ⟨a,ha'⟩ = g ⟨b,hb'⟩ := by simpa [G,ha',hb'] using h
    exact congrArg Subtype.val (gi e)
  · intro c hc
    have hc' : c ∈ U := hc
    simpa only [G, dif_pos hc'] using hg ⟨c,hc'⟩

def locked (W : Finset ℕ) (g : ℕ → ℕ) (D : Finset ℕ) := W ∪ D.image g

def witnessed (F : List (List ℕ)) (V : Finset ℕ) (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < len F c, ∃ q < len F c, var F c p ∈ V ∧ var F c q ∈ V ∧ val F a c p ≠ val F a c q

lemma flip_cancel (x y : Bool) : ((Bool.not x != y) != y) = Bool.not x := by
  cases x <;> cases y <;> decide

lemma extension (F : List (List ℕ)) (U W : Finset ℕ) (g : ℕ → ℕ)
    (gi : Set.InjOn g (↑U : Set ℕ))
    (hg : ∀ c ∈ U, g c ∈ nb F c \ W)
    (base target : ℕ → Bool) (hbase : ∀ c ∈ U, nae F base c) :
    ∃ a : ℕ → Bool, (∀ v ∈ W, a v = target v) ∧ (∀ c ∈ U, nae F a c) := by
  classical
  suffices aux : ∀ n (D : Finset ℕ) (a : ℕ → Bool),
      (U \ D).card = n → D ⊆ U →
      (∀ v ∈ W, a v = target v) →
      (∀ v ∉ locked W g D, a v = base v) →
      (∀ c ∈ D, witnessed F (locked W g D) a c) →
      ∃ b : ℕ → Bool, (∀ v ∈ W, b v = target v) ∧ (∀ c ∈ U, nae F b c) by
    let a (v : ℕ) := if v ∈ W then target v else base v
    refine aux _ ∅ a rfl (by simp) (fun v hv => if_pos hv) ?_ (by simp)
    intro v hv
    exact if_neg (fun h => hv (mem_union_left _ h))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D a hsize hD hW hfree hdone
    by_cases hstep : ∃ c ∈ U \ D, ∃ p < len F c, var F c p ∈ locked W g D
    · obtain ⟨c,hc,p,hp,hpL⟩ := hstep
      have hcU := (mem_sdiff.mp hc).1
      have hcD := (mem_sdiff.mp hc).2
      have hgc := mem_sdiff.mp (hg c hcU)
      have fresh : g c ∉ locked W g D := by
        intro hx
        rcases mem_union.mp hx with hx | hx
        · exact hgc.2 hx
        · obtain ⟨d,hd,e⟩ := mem_image.mp hx
          exact hcD ((gi (hD hd) hcU e) ▸ hd)
      obtain ⟨q,hq,eq⟩ := (mem_nb _ _ _).mp hgc.1
      let E := insert c D
      have heU : E ⊆ U := insert_subset hcU hD
      have smaller : (U \ E).card < n := by
        have eqset : U \ E = (U \ D).erase c := by
          ext i
          simp [E, and_left_comm, and_comm]
        rw [eqset, ← hsize]
        exact card_erase_lt_of_mem hc
      have hcE : c ∈ E := mem_insert_self _ _
      have cover : locked W g D ⊆ locked W g E := by
        intro v hv
        rcases mem_union.mp hv with hv | hv
        · exact mem_union_left _ hv
        · obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
          exact mem_union_right _ (mem_image.mpr ⟨d,mem_insert_of_mem hd,rfl⟩)
      have hgE : g c ∈ locked W g E :=
        mem_union_right _ (mem_image.mpr ⟨c,hcE,rfl⟩)
      let a' (v : ℕ) := if v = g c then (Bool.not (val F a c p) != sign F c q) else a v
      have keep (v : ℕ) (hv : v ∈ locked W g D) : a' v = a v := by
        have hne : v ≠ g c := fun e => fresh (e ▸ hv)
        simp [a',hne]
      have keep_val (d i : ℕ) (hi : var F d i ∈ locked W g D) :
          val F a' d i = val F a d i := by
        unfold val
        rw [keep _ hi]
      refine ih _ smaller E a' rfl heU ?_ ?_ ?_
      · intro v hv
        exact (keep v (mem_union_left _ hv)).trans (hW v hv)
      · intro v hv
        have hne : v ≠ g c := fun e => hv (e.symm ▸ hgE)
        have h := hfree v (fun h => hv (cover h))
        simpa [a',hne] using h
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · refine ⟨p,hp,q,hq,cover hpL,eq.symm ▸ hgE,?_⟩
          rw [keep_val _ _ hpL]
          have vq : val F a' d q = Bool.not (val F a d p) := by
            unfold val
            rw [eq, show a' (g d) = (Bool.not (val F a d p) != sign F d q) by exact if_pos rfl]
            exact flip_cancel _ _
          rw [vq]
          cases val F a d p <;> decide
        · obtain ⟨i,hi,j,hj,hiL,hjL,hne⟩ := hdone d hd
          refine ⟨i,hi,j,hj,cover hiL,cover hjL,?_⟩
          simpa only [keep_val _ _ hiL,keep_val _ _ hjL] using hne
    · refine ⟨a,hW,?_⟩
      intro c hc
      by_cases h : c ∈ D
      · obtain ⟨p,hp,q,hq,_,_,hne⟩ := hdone c h
        exact ⟨p,hp,q,hq,hne⟩
      · have same (p : ℕ) (hp : p < len F c) : val F a c p = val F base c p := by
          unfold val
          rw [hfree _ (fun hL => hstep ⟨c,mem_sdiff.mpr ⟨hc,h⟩,p,hp,hL⟩)]
        obtain ⟨p,hp,q,hq,hne⟩ := hbase c hc
        exact ⟨p,hp,q,hq,by simpa only [same _ hp,same _ hq] using hne⟩

lemma result (F : List (List ℕ)) (R S : Finset ℕ) (k : ℕ)
    (hk : 0 < k) (bound : ∀ X : Finset ℕ, X ⊆ R → X.card ≤ (vars F X).card + k)
    (hSR : S ⊆ R) (tight : S.card = (vars F S).card + k)
    (least : ∀ T : Finset ℕ, T ⊆ R → T.card = (vars F T).card + k → S ⊆ T) :
    (bad F R ↔ bad F S ∨ ∃ e ∈ S, bad F (R.erase e)) ∧
      (∀ e ∈ S, ∀ X : Finset ℕ, X ⊆ R.erase e → X.card + 1 ≤ (vars F X).card + k) := by
  classical
  constructor
  · constructor
    · intro h
      by_contra h'
      have sNE : S.Nonempty := by
        by_contra he
        have hzero : S = ∅ := not_nonempty_iff_eq_empty.mp he
        simp [hzero, vars] at tight
        omega
      obtain ⟨e,he⟩ := sNE
      obtain ⟨b,hb⟩ := Classical.not_not.mp (show ¬ bad F (R.erase e) from
        fun hE => h' (Or.inr ⟨e,he,hE⟩))
      obtain ⟨s,hs⟩ := Classical.not_not.mp (show ¬ bad F S from fun hS => h' (Or.inl hS))
      have hbu : ∀ c ∈ R \ S, nae F b c := by
        intro c hc
        obtain ⟨hcr,hcs⟩ := mem_sdiff.mp hc
        exact hb c (mem_erase.mpr ⟨fun eq => hcs (eq.symm ▸ he),hcr⟩)
      obtain ⟨g,gi,hg⟩ := matching (nb F) R S k hSR tight bound
      obtain ⟨a,haW,haU⟩ := extension F (R \ S) (vars F S) g gi hg b s hbu
      apply h
      refine ⟨a,?_⟩
      intro c hc
      by_cases hcS : c ∈ S
      · have same (p : ℕ) (hp : p < len F c) : val F a c p = val F s c p := by
          unfold val
          rw [haW _ (mem_biUnion.mpr ⟨c,hcS,(mem_nb _ _ _).mpr ⟨p,hp,rfl⟩⟩)]
        obtain ⟨p,hp,q,hq,hne⟩ := hs c hcS
        exact ⟨p,hp,q,hq,by simpa only [same _ hp,same _ hq] using hne⟩
      · exact haU c (mem_sdiff.mpr ⟨hc,hcS⟩)
    · rintro (hs | ⟨e,he,hebad⟩) ⟨a,ha⟩
      · exact hs ⟨a, fun c hc => ha c (hSR hc)⟩
      · exact hebad ⟨a, fun c hc => ha c (mem_of_mem_erase hc)⟩
  · intro e he X hX
    have hXR : X ⊆ R := fun _ hx => mem_of_mem_erase (hX hx)
    have cardBound := bound X hXR
    have hne : X.card ≠ (vars F X).card + k := by
      intro h
      exact (mem_erase.mp (hX (least X hXR h he))).1 rfl
    omega

end PEqualNP.Outside.L_lib_26041_aux

theorem PEqualNP.Outside.L_lib_26041 :
    ∀ (Cl : List (List ℕ)) (k : ℕ) (S : Finset ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let bad : Finset ℕ → Prop := fun X => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → nae A c
  0 < k →
  (∀ X : Finset ℕ, X ⊆ Finset.range m → X.card ≤ (vars X).card + k) →
  S ⊆ Finset.range m →
  S.card = (vars S).card + k →
  (∀ T : Finset ℕ, T ⊆ Finset.range m → T.card = (vars T).card + k → S ⊆ T) →
  (((bad (Finset.range m)) ↔ (bad S ∨ ∃ e : ℕ, e ∈ S ∧ bad ((Finset.range m).erase e))) ∧
   (∀ e : ℕ, e ∈ S → ∀ X : Finset ℕ, X ⊆ (Finset.range m).erase e → X.card + 1 ≤ (vars X).card + k)) := by
  intro Cl k S m len lit nae vars bad
  exact PEqualNP.Outside.L_lib_26041_aux.result Cl (Finset.range m) S k
