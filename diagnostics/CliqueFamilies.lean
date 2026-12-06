import PEqualNP.Defs
namespace ShallowCliques
variable {n k m t : ℕ}
abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
def Has (k : ℕ) (G : Rel n) := ∃ S : Finset (Fin n), S.card=k ∧
    ∀ i∈S,∀ j∈S,i<j → G i j
def Between (A B Z : Rel n) := ∀ i j, (A i j ↔ B i j) → (Z i j ↔ A i j)
def induced (S : Finset (Fin n)) : Rel n := fun i j => i∈S ∧ j∈S

theorem inside {S U : Finset (Fin n)} (two : 2≤U.card)
    (h : ∀ i∈U,∀ j∈U,i<j → induced S i j) : U⊆S := by
  intro i hi
  have ex : ∃ j∈U,j≠i := by
    by_contra! no
    have sub : U⊆{i} := fun j hj => Finset.mem_singleton.mpr (no j hj)
    have hh := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨j,hj,nj⟩ := ex
  rcases lt_or_gt_of_ne nj with l|r
  · exact (h j hj i hi l).2
  · exact (h i hi j hj r).1

theorem yesSamples {I : Type} (S : I → Finset (Fin n)) (sz : ∀ i,(S i).card=k)
    (inj : Function.Injective S) (hk : 2≤k) :
    (∀ i, Has k (induced (S i))) ∧ ∀ i j, i≠j →
    ∃ Z, Between (induced (S i)) (induced (S j)) Z ∧ ¬Has k Z := by
  classical
  refine ⟨fun i => ⟨S i,sz i, fun _ a _ b _ => ⟨a,b⟩⟩,?_⟩
  intro i j ne
  refine ⟨induced (S i∩S j),?_,?_⟩
  · intro u v h
    change (u∈S i ∧ v∈S i ↔ u∈S j ∧ v∈S j) at h
    simp only [induced,Finset.mem_inter]
    tauto
  · rintro ⟨U,card,h⟩
    have sub := inside (by omega : 2≤U.card) h
    have l : U=S i := Finset.eq_of_subset_of_card_le (sub.trans Finset.inter_subset_left) (by rw [card,sz])
    have r : U=S j := Finset.eq_of_subset_of_card_le (sub.trans Finset.inter_subset_right) (by rw [card,sz])
    exact ne (inj (l.symm.trans r))

noncomputable def parts (loc : Fin k × Fin m → Fin n) (f : Fin k → Fin m) :=
  Finset.univ.image (fun i => loc (i,f i))

theorem parts_card (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) (f : Fin k → Fin m) :
    (parts loc f).card=k := by
  classical
  have imp : Function.Injective (fun i => loc (i,f i)) := fun _ _ e => congrArg Prod.fst (h e)
  simpa [parts] using Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) imp

theorem parts_key (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) (f : Fin k → Fin m)
    (i : Fin k) (a : Fin m) : loc (i,a) ∈ parts loc f ↔ a=f i := by
  classical
  constructor
  · intro p
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp p
    have ij : j=i := congrArg Prod.fst (h eq)
    subst j
    exact (congrArg Prod.snd (h eq)).symm
  · rintro rfl; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem parts_inj (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) :
    Function.Injective (parts loc) := by
  intro f g same; funext i
  apply (parts_key loc h g i (f i)).mp
  rw [←same]
  exact (parts_key loc h f i (f i)).mpr rfl

def split (a : Fin n → Fin t) : Rel n := fun u v => a u≠a v

theorem noSplit (a : Fin n → Fin t) (small : t<k) : ¬Has k (split a) := by
  classical
  rintro ⟨S,card,h⟩
  have inj : Function.Injective (fun i : ↥S => a i.val) := by
    intro u v eq
    apply Subtype.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|r
    · exact h u u.property v v.property l eq
    · exact h v v.property u u.property r eq.symm
  have cc:=Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe,Fintype.card_fin] at cc
  omega

theorem unionSplit {a b : Fin n → Fin t} (anchors : Fin t → Fin n)
    (fixA : ∀ i,a (anchors i)=i) (fixB : ∀ i,b (anchors i)=i)
    (v : Fin n) (diff : a v≠b v) :
    Has (t+1) (fun i j => split a i j ∨ split b i j) := by
  classical
  let A := Finset.univ.image anchors
  have inj : Function.Injective anchors := fun u w eq => (fixA u).symm.trans ((congrArg a eq).trans (fixA w))
  have card : A.card=t := by simpa [A] using Finset.card_image_of_injective Finset.univ inj
  have outs : v∉A := by
    intro mem
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
    exact diff (eq ▸ (fixA j).trans (fixB j).symm)
  refine ⟨insert v A,by rw [Finset.card_insert_of_notMem outs,card],?_⟩
  have hits (j : Fin t) : a v≠a (anchors j) ∨ b v≠b (anchors j) := by
    rw [fixA,fixB]
    by_cases hh : a v=j
    · exact Or.inr (fun h => diff (hh.trans h.symm))
    · exact Or.inl hh
  intro u hu w hw lt
  rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hw with rfl|hw
  · exact False.elim ((lt_irrefl _) lt)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hits j
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact (hits j).imp Ne.symm Ne.symm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    left
    change a (anchors i)≠a (anchors j)
    rw [fixA,fixA]
    exact fun eq => (ne_of_lt lt) (congrArg anchors eq)

noncomputable def paint (anchors : Fin t → Fin n) (lo hi : Fin t)
    (S : Finset (Fin n)) (v : Fin n) : Fin t := by
  classical
  exact if h : ∃ i,anchors i=v then h.choose else if v∈S then lo else hi

theorem paint_fixed (anchors : Fin t → Fin n) (inj : Function.Injective anchors)
    (lo hi : Fin t) (S : Finset (Fin n)) (j : Fin t) : paint anchors lo hi S (anchors j)=j := by
  classical
  have ex : ∃ i,anchors i=anchors j := ⟨j,rfl⟩
  simpa [paint,dif_pos ex] using inj ex.choose_spec

theorem noSamples (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc)
    (anchors : Fin t → Fin n) (ha : Function.Injective anchors)
    (dis : ∀ u i,anchors i≠loc u) (lo hi : Fin t) (hne : lo≠hi) (card : k=t+1) :
    ∃ P : (Fin k → Fin m) → Rel n, (∀ f, ¬Has k (P f)) ∧ ∀ f g,f≠g →
    ∃ Z, Between (P f) (P g) Z ∧ Has k Z := by
  classical
  let A := fun f => paint anchors lo hi (parts loc f)
  refine ⟨fun f => split (A f),fun f => noSplit _ (by omega),?_⟩
  intro f g nd
  have ex : ∃ i, f i≠g i := by contrapose! nd; exact funext nd
  obtain ⟨i,ne⟩ := ex
  let v := loc (i,f i)
  have out : ¬∃ j,anchors j=v := fun ⟨j,eq⟩ => dis _ j eq
  have inside : v∈parts loc f := (parts_key loc h f i _).mpr rfl
  have outside : v∉parts loc g := fun p => ne ((parts_key loc h g i _).mp p)
  have diff : A f v ≠ A g v := by simpa [A,paint,dif_neg out,inside,outside] using hne
  refine ⟨fun a b => split (A f) a b ∨ split (A g) a b,?_,?_⟩
  · intro u w q; tauto
  · apply (congrArg (fun s : Nat => Has s (fun a b => split (A f) a b ∨ split (A g) a b)) card).mpr
    exact unionSplit anchors (paint_fixed anchors ha lo hi _) (paint_fixed anchors ha lo hi _) v diff

end ShallowCliques
