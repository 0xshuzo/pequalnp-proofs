import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18958.Minor

abbrev I := Fin 13
abbrev Vec := Fin 26 → Bool
abbrev T := Set Vec
abbrev Shore := Finset I

def inc (p l : I) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
instance (p l : I) : Decidable (inc p l) := inferInstanceAs (Decidable ((p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)))
def hit (P Q : Shore) : Prop := ∃p∈P, ∃l∈Q, inc p l
def live (P Q : Shore) (i : Fin 26) : Prop :=
  (∃ p∈P, i=Fin.castAdd 13 p) ∨ ∃ l∈Q, i=Fin.natAdd 13 l
instance (P Q : Shore) (i : Fin 26) : Decidable (live P Q i) := by
  unfold live
  infer_instance
def board (P Q : Shore) : Vec := fun i => decide (live P Q i)
theorem cross (p l : I) : Fin.castAdd 13 p ≠ Fin.natAdd 13 l := by
  intro e
  have v := congrArg Fin.val e
  simp only [Fin.val_castAdd,Fin.val_natAdd] at v
  have := p.isLt
  omega
theorem boardP (P Q : Shore) (p : I) : board P Q (Fin.castAdd 13 p)=true ↔ p∈P := by
  change decide (live P Q (Fin.castAdd 13 p))=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro (⟨u,hu,e⟩|⟨v,_,e⟩)
    · have h : p=u := Fin.ext (congrArg (fun z : Fin 26 => z.val) e)
      exact h.symm ▸ hu
    · exact (cross p v e).elim
  · intro hp
    exact Or.inl ⟨p,hp,rfl⟩
theorem boardL (P Q : Shore) (l : I) : board P Q (Fin.natAdd 13 l)=true ↔ l∈Q := by
  change decide (live P Q (Fin.natAdd 13 l))=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro (⟨u,_,e⟩|⟨v,hv,e⟩)
    · exact (cross u l e.symm).elim
    · have h := congrArg Fin.val e
      simp only [Fin.val_natAdd] at h
      have eq : l=v := Fin.ext (by omega)
      exact eq.symm ▸ hv
  · intro hl
    exact Or.inr ⟨l,hl,rfl⟩
def target : T := {x | ∃p l : I, inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true}
def base : Set T := {∅,Set.univ} ∪ Set.range fun i : Fin 26 => {x : Vec | x i=true}
def legal (L : List T) : Prop := ∀ i S, L[i]?=some S →
  ∃ A, (A∈base ∨ A∈L.take i) ∧ ∃ B, (B∈base ∨ B∈L.take i) ∧ (S=A∩B ∨ S=A∪B)
def up (A : T) : Prop := ∀ P Q P' Q' : Shore, P⊆P' → Q⊆Q' → board P Q∈A → board P' Q'∈A

theorem board_target (P Q : Shore) : board P Q∈target ↔ hit P Q := by
  constructor
  · rintro ⟨p,l,e,h,k⟩
    exact ⟨p,(boardP _ _ _).mp h,l,(boardL _ _ _).mp k,e⟩
  · rintro ⟨p,h,l,k,e⟩
    exact ⟨p,l,e,(boardP _ _ _).mpr h,(boardL _ _ _).mpr k⟩

theorem baseUp {A : T} (h : A∈base) : up A := by
  rcases h with h|⟨i,rfl⟩
  · rcases h with h|h
    · subst A
      exact fun _ _ _ _ _ _ h => h.elim
    · subst A
      exact fun _ _ _ _ _ _ _ => Set.mem_univ _
  · intro P Q R S hP hQ v
    change board R S i=true
    change board P Q i=true at v
    change decide (live P Q i)=true at v
    change decide (live R S i)=true
    apply decide_eq_true
    rcases of_decide_eq_true v with ⟨j,hj,e⟩|⟨j,hj,e⟩
    · exact Or.inl ⟨j,hP hj,e⟩
    · exact Or.inr ⟨j,hQ hj,e⟩

theorem legalUp (L : List T) (h : legal L) : ∀ A∈L, up A := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L Z ih =>
    have pre : legal L := by
      intro i S atI
      have hi := (List.getElem?_eq_some_iff.mp atI).1
      have w := h i S ((List.getElem?_append_left hi).trans atI)
      rwa [List.take_append_of_le_length hi.le] at w
    have old := ih pre
    obtain ⟨A,a,B,b,op⟩ := h L.length Z (by simp)
    rw [List.take_append_length] at a b
    have ua : up A := a.elim baseUp (old A)
    have ub : up B := b.elim baseUp (old B)
    have uz : up Z := by
      rcases op with rfl|rfl
      · intro P Q R S hp hq v
        exact ⟨ua _ _ _ _ hp hq v.1, ub _ _ _ _ hp hq v.2⟩
      · intro P Q R S hp hq v
        exact v.elim (fun t => Or.inl (ua _ _ _ _ hp hq t)) (fun t => Or.inr (ub _ _ _ _ hp hq t))
    intro F hF
    rcases List.mem_append.mp hF with hf|hf
    · exact old F hf
    · simpa only [List.mem_singleton.mp hf] using uz

def pts (p l : I) : Shore := Finset.univ.filter fun q => q≠p ∧ ¬inc q l
def lns (p l : I) : Shore := Finset.univ.filter fun m => m≠l ∧ ¬inc p m

theorem face {A B : T} (joint : A∩B=target) (ub : up B) {p l : I}
    (hole : ¬inc p l) (leak : board {p} {l}∈B)
    (P Q : Shore) (hp : P⊆pts p l) (hq : Q⊆lns p l) :
    board (insert p P) (insert l Q)∈A ↔ hit P Q := by
  have b : board (insert p P) (insert l Q)∈B :=
    ub _ _ _ _ (by simp) (by simp) leak
  constructor
  · intro a
    have t : board (insert p P) (insert l Q)∈A∩B := ⟨a,b⟩
    rw [joint] at t
    obtain ⟨i,hi,j,hj,e⟩ := (board_target _ _).mp t
    rcases Finset.mem_insert.mp hi with rfl|iP <;> rcases Finset.mem_insert.mp hj with rfl|jQ
    · exact (hole e).elim
    · exact ((Finset.mem_filter.mp (hq jQ)).2.2 e).elim
    · exact ((Finset.mem_filter.mp (hp iP)).2.2 e).elim
    · exact ⟨i,iP,j,jQ,e⟩
  · rintro ⟨i,hi,j,hj,e⟩
    have t := (board_target (insert p P) (insert l Q)).mpr
      ⟨i,Finset.mem_insert_of_mem hi,j,Finset.mem_insert_of_mem hj,e⟩
    rw [←joint] at t
    exact t.1

theorem bankFace {L : List T} (h : legal L) {A B : T} (hB : B∈L)
    (joint : A∩B=target) {p l : I} (hole : ¬inc p l) (leak : board {p} {l}∈B) :
    ∀ P⊆pts p l, ∀ Q⊆lns p l, board (insert p P) (insert l Q)∈A ↔ hit P Q :=
  fun P hp Q hq => face joint (legalUp L h B hB) hole leak P Q hp hq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubic : ∀ p l : I, ¬inc p l →
    (pts p l).card=8 ∧ (lns p l).card=8 ∧
    (∀ i∈pts p l, ((lns p l).filter (inc i)).card=3) ∧
    (∀ j∈lns p l, ((pts p l).filter (fun i => inc i j)).card=3) := by
  decide +kernel

end PEqualNP.Outside.L_meta_18958.Minor
