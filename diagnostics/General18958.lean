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


def leftKeep (S T : Shore) : Shore := Finset.univ.filter fun i => i∉S ∧ ∀ j∈T, ¬inc i j
def rightKeep (S T : Shore) : Shore := Finset.univ.filter fun j => j∉T ∧ ∀ i∈S, ¬inc i j

theorem generalFace {L : List T} (h : legal L) {A B : T} (hB : B∈L)
    (joint : A∩B=target) (S W : Shore) (no : ¬hit S W) (yes : board S W∈B)
    (P Q : Shore) (hp : P⊆leftKeep S W) (hq : Q⊆rightKeep S W) :
    board (S∪P) (W∪Q)∈A ↔ hit P Q := by
  have b := legalUp L h B hB S W (S∪P) (W∪Q)
    Finset.subset_union_left Finset.subset_union_left yes
  constructor
  · intro a
    have t : board (S∪P) (W∪Q)∈A∩B := ⟨a,b⟩
    rw [joint] at t
    obtain ⟨i,hi,j,hj,e⟩ := (board_target _ _).mp t
    rcases Finset.mem_union.mp hi with iS|iP <;> rcases Finset.mem_union.mp hj with jW|jQ
    · exact (no ⟨i,iS,j,jW,e⟩).elim
    · exact ((Finset.mem_filter.mp (hq jQ)).2.2 i iS e).elim
    · exact ((Finset.mem_filter.mp (hp iP)).2.2 j jW e).elim
    · exact ⟨i,iP,j,jQ,e⟩
  · rintro ⟨i,hi,j,hj,e⟩
    have t := (board_target (S∪P) (W∪Q)).mpr
      ⟨i,Finset.mem_union_right _ hi,j,Finset.mem_union_right _ hj,e⟩
    rw [←joint] at t
    exact t.1
namespace Triples
def pureData : Array Nat := #[49697,46898,33361,49697,33361,49697,49697,51233,49697,49697,33361,51233,51233,46898,46898,42563,29737,46898,42563,46627,47651,46898,46627,46898,42563,46898,33361,42563,33361,33361,33361,42563,9751,42292,9244,33361,33361,42563,34072,49697,29737,33361,49697,33361,49697,49697,51233,49697,49697,33361,51233,51233,33361,46898,33361,33361,33361,9751,46627,33813,46898,33361,33361,33813,46898,49697,42563,42563,49697,9751,49697,49697,50452,49697,49697,42292,50962,50962,49697,46627,9751,49697,46627,49697,49697,51986,49697,49697,9499,50202,51986,51233,47651,42292,51233,33813,50452,51986,51233,51986,51233,47651,51233,51233,49697,46898,9244,49697,46898,49697,49697,51986,49697,49697,46898,50962,50962,49697,46627,33361,49697,33361,49697,49697,51233,49697,49697,33361,51233,51233,33361,46898,33361,33361,33361,42292,9499,47651,46898,33361,33361,34582,46898,51233,42563,42563,51233,33813,50962,50202,51233,50962,51233,34582,51233,51233,51233,46898,34072,51233,46898,50962,51986,51233,50962,51233,46898,51233,51233]
def mixedData : Array Nat := #[0,0,46898,0,49697,49697,49697,49729,46898,0,49697,49729,46675,0,0,0,0,46898,46898,46930,42563,0,0,46930,42340,0,0,0,42563,0,33377,33361,33361,0,42563,0,33361,0,0,0,0,51010,0,49697,49697,0,49729,51010,0,0,0,33893,0,0,46898,0,33377,0,33361,33361,46898,0,0,33377,0,0,0,51010,0,0,49697,49697,49729,0,0,49697,0,42595,0,0,48178,0,49697,49697,49697,0,0,0,0,49729,46675,0,0,0,0,51233,51233,0,0,48178,0,51233,51265,47699,0,0,46898,0,49697,0,0,49729,0,0,49697,49729,47699,0,0,48178,0,0,0,49697,0,48178,0,49697,49729,46675,0,0,46898,0,0,33361,0,33361,46898,0,33361,33377,0,0,0,0,0,51233,0,51233,51265,51010,0,51233,0,42595,0,0,0,0,0,51233,51233,51265,46898,0,0,51265,46675]

def points (sm : Bool) (a b c : I) : Shore := if sm then {a,b} else {a,b,c}
def lines (sm : Bool) (c : I) : Shore := if sm then {c} else ∅
def coord (sm : Bool) (a b c : I) (k : Nat) : I :=
  let data := if sm then mixedData else pureData
  let bb := (b.val+13-a.val)%13
  let cc := (if sm then c.val+a.val else c.val+13-a.val)%13
  let d := (data[13*bb+cc]?.getD 0 >>> (4*k)) % 16
  Fin.ofNat 13 (if k<2 then d+a.val else d+13-a.val)
def claim (sm : Bool) (a b c i j u v : I) : Prop :=
  i≠j ∧ u≠v ∧ i∈leftKeep (points sm a b c) (lines sm c) ∧
  j∈leftKeep (points sm a b c) (lines sm c) ∧ u∈rightKeep (points sm a b c) (lines sm c) ∧
  v∈rightKeep (points sm a b c) (lines sm c) ∧ inc i u ∧ inc i v ∧ inc j v ∧ ¬inc j u
instance (sm : Bool) (a b c i j u v : I) : Decidable (claim sm a b c i j u v) := by
  unfold claim
  infer_instance
instance (P Q : Shore) : Decidable (hit P Q) := by unfold hit; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem charts : ∀ sm : Bool, ∀ a b c : I, ¬hit (points sm a b c) (lines sm c) →
    claim sm a b c (coord sm a b c 0) (coord sm a b c 1) (coord sm a b c 2) (coord sm a b c 3) := by
  simp only [claim,leftKeep,rightKeep,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel
end Triples
end PEqualNP.Outside.L_meta_18958.Minor
