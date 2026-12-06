import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25827_aux

abbrev Form := List (List ℕ)
abbrev Assign := ℕ → Bool

def val (a : Assign) (l : ℕ) := a (l/2) != (l % 2 == 1)
def Good (a : Assign) (c : List ℕ) := ∃ p ∈ c, ∃ q ∈ c, val a p ≠ val a q
def Sat (a : Assign) (F : Form) := ∀ c ∈ F, Good a c
def Except (a : Assign) (F : Form) (i : ℕ) :=
  ∀ j, j<F.length → j≠i → Good a (F.getD j [])
def Bad (F : Form) := ¬ ∃ a, Sat a F

def vars (F : Form) : Finset ℕ := (F.flatMap (fun c => c.map (·/2))).toFinset

lemma mem_vars {F : Form} {v : ℕ} :
    v∈vars F ↔ ∃ c∈F, ∃ l∈c, l/2=v := by simp [vars]

lemma vars_app (F G : Form) : vars (F++G) = vars F ∪ vars G := by
  ext v
  simp only [mem_vars,Finset.mem_union,List.mem_append]
  aesop

theorem sat_indices {a : Assign} {F : Form} :
    Sat a F ↔ ∀ i, i<F.length → Good a (F.getD i []) := by
  constructor
  · intro h i hi
    exact h _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  · intro h c hc
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
    simpa only [List.getD_eq_getElem _ _ hi,he] using h i hi

theorem good_indices (a : Assign) (c : List ℕ) :
    Good a c ↔ ∃ p, p<c.length ∧ ∃ q, q<c.length ∧ val a (c.getD p 0)≠val a (c.getD q 0) := by
  constructor
  · rintro ⟨l,hl,m,hm,h⟩
    obtain ⟨i,hi,hE⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨j,hj,hJ⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i,hi,j,hj,by simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,hE,hJ] using h⟩
  · rintro ⟨i,hi,j,hj,h⟩
    refine ⟨_,List.getElem_mem hi,_,List.getElem_mem hj,?_⟩
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using h

lemma getD_left (F G : Form) (i : ℕ) (hi : i<F.length) :
    (F++G).getD i []=F.getD i [] := by
  have h : i<(F++G).length := by simp; omega
  rw [List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _ hi,List.getElem_append_left hi]

lemma getD_right (F G : Form) (i : ℕ) (hi : i<G.length) :
    (F++G).getD (F.length+i) []=G.getD i [] := by
  have h : F.length+i<(F++G).length := by simpa
  rw [List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _ hi,List.getElem_append_right (by omega)]
  simp

def Mix (A b : Assign) (S : Finset ℕ) :=
  ∃ x∈S, ∃ y∈S, (b x != A x) ≠ (b y != A y)
def Agrees (k : ℕ) (g b : Assign) := ∀ v<k, b v=g v
def changeAt (b : Assign) (k : ℕ) (t : Bool) : Assign := fun v => if v=k then t else b v

lemma mix_congr {A a b : Assign} {B : Finset ℕ} (h : ∀ v∈B, a v=b v) :
    Mix A a B ↔ Mix A b B := by
  unfold Mix
  constructor <;> rintro ⟨x,hx,y,hy,hn⟩ <;>
    exact ⟨x,hx,y,hy,by simpa only [h x hx,h y hy] using hn⟩

lemma mix_prefix {A a b : Assign} {B : Finset ℕ} {k : ℕ} (hB : ∀ v∈B,v<k)
    (h : Agrees k a b) : Mix A a B ↔ Mix A b B :=
  mix_congr fun v hv => (h v (hB v hv)).symm

def below (k : ℕ) (F : Form) := (vars F).filter (·<k)
def above (k : ℕ) (F : Form) := (vars F).filter (k≤·)

lemma card_parts (k : ℕ) (F : Form) :
    (below k F).card+(above k F).card=(vars F).card := by
  have he : below k F ∪ above k F=vars F := by
    ext v
    by_cases h : v<k
    · simp [below,above,h,not_le_of_gt h]
    · simp [below,above,h,Nat.le_of_not_gt h]
  have hd : Disjoint (below k F) (above k F) :=
    Finset.disjoint_left.mpr fun _ h h' => (Nat.not_lt_of_ge (Finset.mem_filter.mp h').2) (Finset.mem_filter.mp h).2
  exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card he)

def ren (f : ℕ→ℕ) (l : ℕ) := 2*f (l/2)+l % 2
def rename (f : ℕ→ℕ) (F : Form) := F.map (List.map (ren f))
def Images (Cl F : Form) (f : ℕ→ℕ) := ∀ c∈F, c.map (ren f) ∈ Cl

lemma ren_div (f : ℕ→ℕ) (l : ℕ) : ren f l / 2=f (l/2) := by unfold ren; omega
lemma ren_mod (f : ℕ→ℕ) (l : ℕ) : ren f l % 2=l % 2 := by unfold ren; omega
lemma ren_comp (g f : ℕ→ℕ) (l : ℕ) : ren g (ren f l)=ren (g ∘ f) l := by
  change 2*g (ren f l/2)+(ren f l) %2=2*g (f (l/2))+l %2
  rw [ren_div,ren_mod]

lemma rename_vars (F : Form) (f : ℕ→ℕ) : vars (rename f F) = (vars F).image f := by
  ext v
  simp only [mem_vars,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,l,hl,he⟩
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
    exact ⟨l'/2,⟨c',hc',l',hl',rfl⟩,by simpa only [ren_div] using he⟩
  · rintro ⟨v,⟨c,hc,l,hl,rfl⟩,he⟩
    exact ⟨c.map _,List.mem_map.mpr ⟨c,hc,rfl⟩,ren f l,List.mem_map.mpr ⟨l,hl,rfl⟩,(ren_div _ _).trans he⟩

lemma good_rename (a : Assign) (f : ℕ→ℕ) (c : List ℕ) :
    Good a (c.map (ren f)) ↔ Good (a ∘ f) c := by
  simp only [Good,List.mem_map,val,ren_div,ren_mod,Function.comp_apply]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
    exact ⟨x,hx,y,hy,by simpa only [ren_div,ren_mod] using h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨ren f x,⟨x,hx,rfl⟩,ren f y,⟨y,hy,rfl⟩,by simpa only [ren_div,ren_mod] using h⟩

lemma good_congr {a b : Assign} {c : List ℕ} (h : ∀ l∈c,a (l/2)=b (l/2)) :
    Good a c ↔ Good b c := by
  constructor <;> rintro ⟨x,hx,y,hy,hxy⟩ <;>
    exact ⟨x,hx,y,hy,by simpa only [val,h x hx,h y hy] using hxy⟩

lemma rename_at (F : Form) (f : ℕ→ℕ) (i : ℕ) (hi : i<F.length) :
    (rename f F).getD i []=(F.getD i []).map (ren f) := by
  have h : i<(rename f F).length := by simpa [rename]
  rw [List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _ hi]
  simp [rename]

lemma sat_rename (a : Assign) (f : ℕ→ℕ) (F : Form) :
    Sat a (rename f F) ↔ Sat (a ∘ f) F := by
  simp only [Sat,rename,List.forall_mem_map,good_rename]

lemma except_rename (a : Assign) (f : ℕ→ℕ) (F : Form) (i : ℕ) :
    Except a (rename f F) i ↔ Except (a ∘ f) F i := by
  unfold Except
  rw [show (rename f F).length=F.length by simp [rename]]
  constructor <;> intro h j hj he <;> have H := h j hj he
  · rw [rename_at F f j hj,good_rename] at H
    exact H
  · rw [rename_at F f j hj,good_rename]
    exact H

lemma images_rename {Cl F : Form} {r s f : ℕ→ℕ} (h : Images Cl F f)
    (hf : ∀ v∈vars F,s (r v)=f v) : Images Cl (rename r F) s := by
  rintro _ hc
  obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hc
  have he : (c.map (ren r)).map (ren s)=c.map (ren f) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    change ren s (ren r l)=ren f l
    rw [ren_comp]
    unfold ren
    rw [show (s ∘ r) (l/2) = f (l/2) from hf _ (mem_vars.mpr ⟨c,hc',l,hl,rfl⟩)]
  rw [he]
  exact h c hc'

structure Bundle (Cl F : Form) (f : ℕ→ℕ) (A : Assign) (k : ℕ) (B : Finset ℕ) : Prop where
  image : Images Cl F f
  fixed : ∀ v<k, f v=v
  nonempty : 0<F.length
  support : below k F=B
  interior : (above k F).card+1=F.length
  projection : ∀ g, (∃ a, Agrees k g a ∧ Sat a F) ↔ Mix A g B
  deletion : ∀ i<F.length, ∀ g, ∃ a, Agrees k g a ∧ Except a F i

def Square (Cl : Form) (N : ℕ) : Prop :=
  ∃ F f, Images Cl F f ∧ Bad F ∧ (∀ i<F.length,∃ a,Except a F i) ∧
       (vars F).card=F.length ∧ F.length≤N

lemma square_mono {Cl : Form} {N M : ℕ} (h : Square Cl N) (hNM : N≤M) : Square Cl M := by
  obtain ⟨F,f,h1,h2,h3,h4,h5⟩ := h
  exact ⟨F,f,h1,h2,h3,h4,h5.trans hNM⟩

lemma bundle_to_square {Cl F : Form} {f : ℕ→ℕ} {A : Assign} {k N : ℕ} {B : Finset ℕ}
    (h : Bundle Cl F f A k B) (hle : F.length≤N) (hB : B.card=1) :
    Square Cl N := by
  refine ⟨F,f,h.image,?_,fun i hi=>?_,?_,hle⟩
  · rintro ⟨a,ha⟩
    obtain ⟨x,hx,y,hy,hn⟩ := (h.projection a).mp ⟨a,fun _ _ => rfl,ha⟩
    obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hB
    simp only [Finset.mem_singleton] at hx hy
    exact hn (by rw [hx,hy])
  · obtain ⟨a,_,ha⟩ := h.deletion i hi (fun _ => false)
    exact ⟨a,ha⟩
  · have he := card_parts k F
    rw [h.support,hB] at he
    have hI := h.interior
    omega

lemma absent_drop {Cl F : Form} {f : ℕ→ℕ} {A : Assign} {k : ℕ} {B : Finset ℕ} {t : Bool}
    (h : Bundle Cl F f (changeAt A k t) (k+1) B) (hx : k∉B) :
    Bundle Cl F f A k B := by
  have hB (v : ℕ) (hv : v∈B) : v<k := by
    have h' : v∈ below (k+1) F := h.support.symm ▸ hv
    have h1 := (Finset.mem_filter.mp h').2
    have h2 : v≠k := fun he => hx (he ▸ hv)
    omega
  have missing : k∉vars F := fun hh => hx (h.support ▸ Finset.mem_filter.mpr ⟨hh,by omega⟩)
  have int : above k F=above (k+1) F := by
    ext v
    simp only [above,Finset.mem_filter]
    by_cases hv : v=k
    · simp [hv,missing]
    · rw [show k≤v ↔ k+1≤v by omega]
  have out : below k F=B := by
    rw [←h.support]
    ext v
    simp only [below,Finset.mem_filter]
    by_cases hv : v=k
    · simp [hv,missing]
    · rw [show v<k ↔ v<k+1 by omega]
  have sign (v : ℕ) (hv : v∈B) : changeAt A k t v=A v := by
    simp [changeAt,ne_of_lt (hB v hv)]
  refine ⟨h.image,fun v hv=>h.fixed v (by omega),h.nonempty,out,by rw [int,h.interior],?_,?_⟩
  · intro g
    constructor
    · rintro ⟨a,ha,hs⟩
      have hh := (h.projection a).mp ⟨a,fun _ _ => rfl,hs⟩
      obtain ⟨x,hx,y,hy,he⟩ := hh
      exact ⟨x,hx,y,hy,by simpa only [sign x hx,sign y hy,ha x (hB x hx),ha y (hB y hy)] using he⟩
    · rintro ⟨x,hx,y,hy,he⟩
      obtain ⟨a,ha,hs⟩ := (h.projection g).mpr ⟨x,hx,y,hy,by simpa only [sign x hx,sign y hy] using he⟩
      exact ⟨a,fun v hv=>ha v (by omega),hs⟩
  · intro i hi g
    obtain ⟨a,ha,hs⟩ := h.deletion i hi g
    exact ⟨a,fun v hv=>ha v (by omega),hs⟩

lemma mix_pivot {A g : Assign} {B : Finset ℕ} {k : ℕ} {t b : Bool} (hk : k∈B) :
    Mix (changeAt A k t) (changeAt g k b) B ↔
      ∃ v∈B.erase k, (g v != A v) ≠ (b != t) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    by_cases hxx : (changeAt g k b x != changeAt A k t x)=(b != t)
    · have hn : y≠k := by
        rintro rfl
        apply h
        simpa [changeAt] using hxx
      refine ⟨y,Finset.mem_erase.mpr ⟨hn,hy⟩,?_⟩
      rw [hxx] at h
      simpa only [changeAt,ite_eq_right hn] using (Ne.symm h)
    · have hn : x≠k := by
        rintro rfl
        apply hxx
        simp [changeAt]
      exact ⟨x,Finset.mem_erase.mpr ⟨hn,hx⟩,by simpa [changeAt,hn] using hxx⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨hn,hv⟩ := Finset.mem_erase.mp hv
    exact ⟨v,hv,k,hk,by simpa [changeAt,hn] using he⟩

lemma cross_mix {A g : Assign} {S T : Finset ℕ} (hs : S.Nonempty) (ht : T.Nonempty) :
    Mix A g (S∪T) ↔ ∃ x∈S, ∃ y∈T, (g x != A x) ≠ (g y != A y) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · obtain ⟨z,hz⟩ := ht
      by_cases he : (g x != A x)=(g z != A z)
      · exact ⟨y,hy,z,hz,fun hh=>h (he.trans hh.symm)⟩
      · exact ⟨x,hx,z,hz,he⟩
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,Ne.symm h⟩
    · obtain ⟨z,hz⟩ := hs
      by_cases he : (g z != A z)=(g x != A x)
      · exact ⟨z,hz,y,hy,fun hh=>h (he.symm.trans hh)⟩
      · exact ⟨z,hz,x,hx,he⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,Finset.mem_union_left _ hx,y,Finset.mem_union_right _ hy,h⟩

lemma erase_pos {B : Finset ℕ} {k : ℕ} (hk : k∈B) (hB : 2≤B.card) :
    (B.erase k).Nonempty := by
  apply Finset.card_pos.mp
  have hc := Finset.card_erase_of_mem hk
  omega

lemma bit_glue : ∀ a b : Bool, (∃ t : Bool, a ≠ (t != false) ∧ b ≠ (t != true)) ↔ a≠b := by
  decide +kernel

lemma merge_mix {A g : Assign} {B₀ B₁ : Finset ℕ} {k : ℕ}
    (h₀ : k∈B₀) (h₁ : k∈B₁) (hB₀ : 2≤B₀.card) (hB₁ : 2≤B₁.card) :
    (∃ b : Bool, Mix (changeAt A k false) (changeAt g k b) B₀ ∧
      Mix (changeAt A k true) (changeAt g k b) B₁) ↔
        Mix A g (B₀.erase k ∪ B₁.erase k) := by
  rw [cross_mix (erase_pos h₀ hB₀) (erase_pos h₁ hB₁)]
  constructor
  · rintro ⟨b,hb₀,hb₁⟩
    obtain ⟨x,hx,he⟩ := (mix_pivot h₀).mp hb₀
    obtain ⟨y,hy,hf⟩ := (mix_pivot h₁).mp hb₁
    exact ⟨x,hx,y,hy,(bit_glue _ _).mp ⟨b,he,hf⟩⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨b,hb₀,hb₁⟩ := (bit_glue _ _).mpr h
    exact ⟨b,(mix_pivot h₀).mpr ⟨x,hx,hb₀⟩,(mix_pivot h₁).mpr ⟨y,hy,hb₁⟩⟩

lemma one_mix {A g : Assign} {B : Finset ℕ} {k : ℕ} (h₀ : k∈B) (hB : 2≤B.card) (t : Bool) :
    ∃ b : Bool, Mix (changeAt A k t) (changeAt g k b) B := by
  obtain ⟨x,hx⟩ := erase_pos h₀ hB
  refine ⟨((g x != A x) == t),(mix_pivot h₀).mpr ⟨x,hx,?_⟩⟩
  generalize (g x != A x) = z
  cases z <;> cases t <;> decide

def tag (k c v : ℕ) := if v≤k then v else 2*v+c

lemma tag_inj (k c : ℕ) : Function.Injective (tag k c) := by
  intro v w h
  unfold tag at h
  split_ifs at h <;> omega

lemma tag_at (k c v : ℕ) (h : v≤k) : tag k c v=v := by simp [tag,h]

def glue {α : Type} (k : ℕ) (g a b : ℕ→α) : ℕ→α :=
  fun v => if v≤k then g v else if v %2=0 then a (v/2) else b (v/2)

lemma glue_l {α : Type} (k : ℕ) (g a b : ℕ→α) (h : ∀ v≤k,a v=g v) :
    glue k g a b ∘ tag k 0=a := by
  funext v
  by_cases hv : v≤k
  · simp [glue,tag,hv,h v hv]
  · have hn : ¬ 2*v≤k := by omega
    simp [glue,tag,hv,hn]

lemma glue_r {α : Type} (k : ℕ) (g a b : ℕ→α) (h : ∀ v≤k,b v=g v) :
    glue k g a b ∘ tag k 1=b := by
  funext v
  by_cases hv : v≤k
  · simp [glue,tag,hv,h v hv]
  · have hn : ¬ (2*v+1)≤k := by omega
    have hm : (2*v+1) %2≠0 := by omega
    have hd : (2*v+1)/2=v := by omega
    simp [glue,tag,hv,hn,hm,hd]

lemma join_at (k : ℕ) (g : Assign) (t : Bool) (a b : Assign) :
    Agrees k g (glue k (changeAt g k t) a b) := by
  intro v hv
  simp [glue,changeAt,Nat.le_of_lt hv,ne_of_lt hv]

lemma join_l (k : ℕ) (g a b : Assign) (hg : Agrees (k+1) g a) :
    glue k g a b ∘ tag k 0=a :=
  glue_l k g a b fun v hv => hg v (by omega)

lemma join_r (k : ℕ) (g a b : Assign) (hg : Agrees (k+1) g b) :
    glue k g a b ∘ tag k 1=b :=
  glue_r k g a b fun v hv => hg v (by omega)

lemma below_tag {F : Form} {k c : ℕ} :
    below (k+1) (rename (tag k c) F)=below (k+1) F := by
  ext v
  simp only [below,Finset.mem_filter,rename_vars,Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,h⟩,hv⟩
    have hwk : w≤k := by
      by_contra hn
      simp only [tag,ite_eq_right hn] at h
      omega
    rw [tag_at _ _ _ hwk] at h
    exact ⟨h ▸ hw,hv⟩
  · rintro ⟨hv,hk⟩
    exact ⟨⟨v,hv,tag_at _ _ _ (by omega)⟩,hk⟩

lemma above_tag {F : Form} {k c : ℕ} :
    above (k+1) (rename (tag k c) F)=(above (k+1) F).image (tag k c) := by
  ext v
  simp only [above,Finset.mem_filter,rename_vars,Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,h⟩,hv⟩
    have hwk : k+1≤w := by
      by_contra! hn
      rw [tag_at _ _ _ (by omega)] at h
      omega
    exact ⟨w,⟨hw,hwk⟩,h⟩
  · rintro ⟨w,⟨hw,hwk⟩,h⟩
    refine ⟨⟨w,hw,h⟩,?_⟩
    simp only [tag,ite_eq_right (by omega : ¬ w≤k)] at h
    omega

lemma tag_disjoint {k : ℕ} {F G : Form} :
    Disjoint ((above (k+1) F).image (tag k 0)) ((above (k+1) G).image (tag k 1)) := by
  apply Finset.disjoint_left.mpr
  intro v h₀ h₁
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h₀
  obtain ⟨y,hy,hf⟩ := Finset.mem_image.mp h₁
  have h₀ := (Finset.mem_filter.mp hx).2
  have h₁ := (Finset.mem_filter.mp hy).2
  simp only [tag,ite_eq_right (by omega : ¬x≤k),ite_eq_right (by omega : ¬y≤k)] at he hf
  omega

lemma app_sat {a : Assign} {F G : Form} :
    Sat a (F++G) ↔ Sat a F ∧ Sat a G := by
  constructor
  · intro h
    exact ⟨fun c hc=>h c (List.mem_append.mpr (.inl hc)),
      fun c hc=>h c (List.mem_append.mpr (.inr hc))⟩
  · rintro ⟨h,k⟩ c hc
    exact (List.mem_append.mp hc).elim (h c) (k c)

lemma app_delete_left {a : Assign} {F G : Form} {i : ℕ} (hi : i<F.length)
    (hF : Except a F i) (hG : Sat a G) : Except a (F++G) i := by
  intro j hj hne
  by_cases hj₁ : j<F.length
  · rw [getD_left _ _ _ hj₁]
    exact hF j hj₁ hne
  · have hj₂ : j-F.length<G.length := by rw [List.length_append] at hj; omega
    rw [show j=F.length+(j-F.length) by omega,getD_right _ _ _ hj₂]
    exact sat_indices.mp hG _ hj₂

lemma app_delete_right {a : Assign} {F G : Form} {i : ℕ}
    (hF : Sat a F) (hG : Except a G i) : Except a (F++G) (F.length+i) := by
  intro j hj hne
  by_cases hj₁ : j<F.length
  · rw [getD_left _ _ _ hj₁]
    exact sat_indices.mp hF _ hj₁
  · have hj₂ : j-F.length<G.length := by rw [List.length_append] at hj; omega
    rw [show j=F.length+(j-F.length) by omega,getD_right _ _ _ hj₂]
    exact hG _ hj₂ (by omega)

lemma join_below {F G : Form} {k : ℕ} {B D : Finset ℕ}
    (h₀ : below (k+1) F=B) (h₁ : below (k+1) G=D) :
    below k (rename (tag k 0) F ++ rename (tag k 1) G) = B.erase k ∪ D.erase k := by
  have eq (F : Form) : below k F=(below (k+1) F).erase k := by
    ext v
    simp only [below,Finset.mem_erase,Finset.mem_filter]
    rw [show v<k ↔ v≠k ∧ v<k+1 by omega]
    tauto
  rw [eq]
  unfold below
  rw [vars_app,Finset.filter_union]
  change (below (k+1) (rename (tag k 0) F) ∪ below (k+1) (rename (tag k 1) G)).erase k=_
  rw [below_tag,below_tag,h₀,h₁]
  ext v
  simp only [Finset.mem_union,Finset.mem_erase]
  tauto

lemma join_above {F G : Form} {k : ℕ} {B : Finset ℕ}
    (h₀ : below (k+1) F=B) (hk : k∈B) :
    (above k (rename (tag k 0) F ++ rename (tag k 1) G)).card =
      (above (k+1) F).card + (above (k+1) G).card + 1 := by
  classical
  let H := rename (tag k 0) F ++ rename (tag k 1) G
  have hB : k ∈ below (k+1) (rename (tag k 0) F) := by rw [below_tag,h₀]; exact hk
  have hm : k∈vars H := by
    dsimp only [H]
    rw [vars_app]
    exact Finset.mem_union_left _ (Finset.mem_filter.mp hB).1
  have step : above k H=insert k (above (k+1) H) := by
    ext v
    simp only [above,Finset.mem_insert,Finset.mem_filter]
    by_cases hv : v=k
    · simp [hv,hm]
    · rw [show k≤v ↔ k+1≤v by omega]
      simp [hv]
  change (above k H).card=_
  rw [step,Finset.card_insert_of_notMem (by simp [above])]
  congr 1
  have hH : above (k+1) H =
      (above (k+1) F).image (tag k 0) ∪ (above (k+1) G).image (tag k 1) := by
    unfold above
    dsimp only [H]
    rw [vars_app,Finset.filter_union]
    exact congrArg₂ (· ∪ ·) (above_tag (F:=F) (k:=k) (c:=0)) (above_tag (F:=G) (k:=k) (c:=1))
  rw [hH,Finset.card_union_of_disjoint tag_disjoint,
    Finset.card_image_of_injective _ (tag_inj _ _),Finset.card_image_of_injective _ (tag_inj _ _)]

-- The two bundles share their boundary but have disjoint internal variables.
-- After deleting a leaf, the intact side can always be made good by setting the pivot.
lemma merge_bundle {Cl F G : Form} {f g : ℕ→ℕ} {A : Assign} {k : ℕ} {B D : Finset ℕ}
    (h₀ : Bundle Cl F f (changeAt A k false) (k+1) B)
    (h₁ : Bundle Cl G g (changeAt A k true) (k+1) D)
    (hB : k∈B) (hD : k∈D) (hB₀ : 2≤B.card) (hD₀ : 2≤D.card) :
    Bundle Cl (rename (tag k 0) F ++ rename (tag k 1) G)
      (glue k id f g) A k (B.erase k∪D.erase k) := by
  have lmap : glue k id f g ∘ tag k 0=f := glue_l k id f g (fun v hv=>h₀.fixed v (by omega))
  have rmap : glue k id f g ∘ tag k 1=g := glue_r k id f g (fun v hv=>h₁.fixed v (by omega))
  have image : Images Cl (rename (tag k 0) F ++ rename (tag k 1) G) (glue k id f g) := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact images_rename (r:=tag k 0) h₀.image (fun v _=>congrFun lmap v) c hc
    · exact images_rename (r:=tag k 1) h₁.image (fun v _=>congrFun rmap v) c hc
  refine ⟨image,fun v hv=>by simp [glue,Nat.le_of_lt hv],
    by simpa [rename] using Nat.add_pos_left h₀.nonempty G.length,
    join_below h₀.support h₁.support,?_,?_,?_⟩
  · rw [join_above h₀.support hB]
    simp only [List.length_append,rename,List.length_map]
    have hF := h₀.interior
    have hG := h₁.interior
    omega
  · intro u
    rw [← merge_mix hB hD hB₀ hD₀]
    constructor
    · rintro ⟨a,ha,hSat⟩
      obtain ⟨l,r⟩ := app_sat.mp hSat
      have agree (c : ℕ) : Agrees (k+1) (changeAt u k (a k)) (a ∘ tag k c) := by
        intro v hv
        rw [Function.comp_apply,tag_at _ _ _ (by omega)]
        by_cases he : v=k
        · simp [he,changeAt]
        · simp [changeAt,he,ha v (by omega)]
      exact ⟨a k,(h₀.projection _).mp ⟨_,agree 0,(sat_rename _ _ _).mp l⟩,
        (h₁.projection _).mp ⟨_,agree 1,(sat_rename _ _ _).mp r⟩⟩
    · rintro ⟨b,l,r⟩
      obtain ⟨a₀,ha₀,hs₀⟩ := (h₀.projection _).mpr l
      obtain ⟨a₁,ha₁,hs₁⟩ := (h₁.projection _).mpr r
      refine ⟨_,join_at k u b a₀ a₁,app_sat.mpr ⟨?_,?_⟩⟩
      · exact (sat_rename _ _ _).mpr (by rwa [join_l _ _ _ _ ha₀])
      · exact (sat_rename _ _ _).mpr (by rwa [join_r _ _ _ _ ha₁])
  · intro i hi u
    have hi' : i<F.length+G.length := by simpa [rename] using hi
    by_cases h : i<F.length
    · obtain ⟨b,hb⟩ := one_mix (A:=A) (g:=u) hD hD₀ true
      obtain ⟨a₀,ha₀,hs₀⟩ := h₀.deletion i h (changeAt u k b)
      obtain ⟨a₁,ha₁,hs₁⟩ := (h₁.projection _).mpr hb
      refine ⟨_,join_at k u b a₀ a₁,app_delete_left (by simpa [rename] using h) ?_ ?_⟩
      · exact (except_rename _ _ _ _).mpr (by rwa [join_l _ _ _ _ ha₀])
      · exact (sat_rename _ _ _).mpr (by rwa [join_r _ _ _ _ ha₁])
    · obtain ⟨b,hb⟩ := one_mix (A:=A) (g:=u) hB hB₀ false
      obtain ⟨a₀,ha₀,hs₀⟩ := (h₀.projection _).mpr hb
      obtain ⟨a₁,ha₁,hs₁⟩ := h₁.deletion (i-F.length) (by omega) (changeAt u k b)
      refine ⟨_,join_at k u b a₀ a₁,?_⟩
      have eq : i=(rename (tag k 0) F).length+(i-F.length) := by simp [rename]; omega
      rw [eq]
      apply app_delete_right
      · exact (sat_rename _ _ _).mpr (by rwa [join_l _ _ _ _ ha₀])
      · exact (except_rename _ _ _ _).mpr (by rwa [join_r _ _ _ _ ha₁])

lemma neq_val_of_equal : ∀ a b x y s t : Bool,
    (x != s)=(y != t) → ((a != s) ≠ (b != t) ↔ (a != x) ≠ (b != y)) := by decide +kernel

lemma base_bundle {Cl : Form} {A : Assign} {k : ℕ}
    (hc : ∀ c∈Cl, 0<c.length ∧ ∀ l∈c, l/2<k)
    (bad : Bad Cl) :
    ∃ F f B, Bundle Cl F f A k B ∧ F.length≤1 ∧ B.Nonempty := by
  classical
  have hns : ¬ Sat A Cl := fun h => bad ⟨A,h⟩
  unfold Sat at hns
  push Not at hns
  obtain ⟨c,hc',hn⟩ := hns
  obtain ⟨hpos,hc⟩ := hc c hc'
  let B := vars [c]
  have bnd (v : ℕ) (hv : v∈B) : v<k := by
    obtain ⟨l,hl,rfl⟩ : ∃ l∈c, l/2=v := by simpa [B,mem_vars] using hv
    exact hc l hl
  have eq : below k [c]=B := by
    ext v
    simp only [below,Finset.mem_filter]
    exact ⟨And.left,fun h=>⟨h,bnd v h⟩⟩
  have empty : above k [c]=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨h,ha⟩ := Finset.mem_filter.mp hv
    exact Nat.not_lt_of_ge ha (bnd v h)
  have hB : B.Nonempty := by
    have hn : c≠[] := by intro e; simp [e] at hpos
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨l/2,mem_vars.mpr ⟨c,by simp,l,hl,rfl⟩⟩
  have val_eq (x y : ℕ) (hx : x∈c) (hy : y∈c) : val A x=val A y := by
    by_contra h
    exact hn ⟨x,hx,y,hy,h⟩
  have he (a : Assign) : Good a c ↔ Mix A a B := by
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      refine ⟨x/2,mem_vars.mpr ⟨c,by simp,x,hx,rfl⟩,y/2,mem_vars.mpr ⟨c,by simp,y,hy,rfl⟩,?_⟩
      exact (neq_val_of_equal _ _ _ _ _ _ (val_eq x y hx hy)).mp h
    · rintro ⟨v,hv,w,hw,h⟩
      obtain ⟨x,hx,rfl⟩ : ∃ l∈c, l/2=v := by simpa [B,mem_vars] using hv
      obtain ⟨y,hy,rfl⟩ : ∃ l∈c, l/2=w := by simpa [B,mem_vars] using hw
      exact ⟨x,hx,y,hy,(neq_val_of_equal _ _ _ _ _ _ (val_eq x y hx hy)).mpr h⟩
  refine ⟨[c],id,B,⟨?_,fun _ _=>rfl,by simp,eq,by simp [empty],?_,?_⟩,by simp,hB⟩
  · intro d hd
    have e : d=c := by simpa using hd
    subst d
    have hh : ren id = id := by
      funext l
      change 2*(l/2)+l %2=l
      omega
    simpa only [hh,List.map_id] using hc'
  · intro g
    constructor
    · rintro ⟨a,ha,h⟩
      exact (mix_prefix bnd ha).mpr ((he a).mp (h _ (by simp)))
    · intro h
      exact ⟨g,fun _ _ => rfl,by simpa [Sat] using (he g).mpr h⟩
  · intro i hi g
    refine ⟨g,fun _ _=>rfl,?_⟩
    intro j hj hne
    simp at hi hj
    omega

def Result (Cl : Form) (A : Assign) (k N : ℕ) : Prop :=
  Square Cl N ∨ ∃ F f B, Bundle Cl F f A k B ∧ F.length≤N ∧ 2≤B.card

lemma result_pack {Cl F : Form} {f : ℕ→ℕ} {A : Assign} {k N : ℕ} {B : Finset ℕ}
    (h : Bundle Cl F f A k B) (hn : F.length≤N) (hB : B.Nonempty) :
    Result Cl A k N := by
  by_cases eq : B.card=1
  · exact Or.inl (bundle_to_square h hn eq)
  · exact Or.inr ⟨F,f,B,h,hn,by have := Finset.card_pos.mpr hB; omega⟩

-- Branch on a variable's value relative to an arbitrary initial anchor.
-- A branch not using the pivot stands on its own, so it need not be duplicated.
lemma build (Cl : Form) (n : ℕ)
    (hc : ∀ c∈Cl, 0<c.length ∧ ∀ l∈c, l/2<n) (bad : Bad Cl) :
    ∀ s k, k+s=n → ∀ A : Assign, Result Cl A k (2^s) := by
  intro s
  induction s with
  | zero =>
    intro k hk A
    have eq : k=n := by omega
    subst k
    obtain ⟨F,f,B,h,hl,hB⟩ := base_bundle hc bad (A:=A)
    exact result_pack h (by simpa using hl) hB
  | succ s ih =>
    intro k hk A
    have hK : k+1+s=n := by omega
    have hPow : 2^s≤2^(s+1) := by rw [pow_succ]; omega
    rcases ih (k+1) hK (changeAt A k false) with hs|⟨F,f,B,h₀,hF,b₀⟩
    · exact Or.inl (square_mono hs hPow)
    by_cases hB : k∈B
    · rcases ih (k+1) hK (changeAt A k true) with ht|⟨G,g,D,h₁,hG,b₁⟩
      · exact Or.inl (square_mono ht hPow)
      by_cases hD : k∈D
      · refine result_pack (merge_bundle h₀ h₁ hB hD b₀ b₁) ?_
          ((erase_pos hB b₀).mono (Finset.subset_union_left))
        simp only [rename,List.length_append,List.length_map]
        rw [pow_succ]
        omega
      · exact Or.inr ⟨G,g,D,absent_drop h₁ hD,hG.trans hPow,b₁⟩
    · exact Or.inr ⟨F,f,B,absent_drop h₀ hB,hF.trans hPow,b₀⟩

lemma bounded_square (Cl : Form) (n : ℕ) (hn : 0<n)
    (hc : ∀ c∈Cl, 0<c.length ∧ ∀ l∈c, l/2<n) (bad : Bad Cl) :
    Square Cl (2^(n-1)) := by
  rcases build Cl n hc bad (n-1) 1 (by omega) (fun _ => false) with h|⟨F,f,B,h,_,hnB⟩
  · exact h
  · have hle : B ⊆ Finset.range 1 := by rw [←h.support]; intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    have hcard := Finset.card_le_card hle
    simp at hcard
    omega

lemma contiguous {Cl : Form} {N : ℕ} (hs : Square Cl N) :
    ∃ F f, Images Cl F f ∧ Bad F ∧ (∀ i<F.length,∃ a,Except a F i) ∧
        vars F=Finset.range F.length ∧ F.length≤N := by
  classical
  obtain ⟨F,f,hI,hB,hM,hC,hN⟩ := hs
  let e := (vars F).orderIsoOfFin hC
  let pack (v : ℕ) : ℕ := if hv : v∈vars F then (e.symm ⟨v,hv⟩).val else 0
  let unpack (v : ℕ) : ℕ := if hv : v<F.length then (e ⟨v,hv⟩).val else 0
  have pack_bound (v : ℕ) (hv : v∈vars F) : pack v<F.length := by
    dsimp only [pack]
    rw [dite_eq_left hv]
    exact (e.symm ⟨v,hv⟩).isLt
  have unpack_mem (v : ℕ) (hv : v<F.length) : unpack v∈vars F := by
    dsimp only [unpack]
    rw [dite_eq_left hv]
    exact (e ⟨v,hv⟩).property
  have left_inv (v : ℕ) (hv : v∈vars F) : unpack (pack v)=v := by
    have h := pack_bound v hv
    dsimp only [unpack]
    rw [dite_eq_left h]
    have eq : (⟨pack v,h⟩ : Fin F.length)=e.symm ⟨v,hv⟩ := Fin.ext (by simp [pack,hv])
    rw [eq,e.apply_symm_apply]
  have right_inv (v : ℕ) (hv : v<F.length) : pack (unpack v)=v := by
    have h := unpack_mem v hv
    dsimp only [pack]
    rw [dite_eq_left h]
    have eq : (⟨unpack v,h⟩ : vars F)=e ⟨v,hv⟩ := Subtype.ext (by simp [unpack,hv])
    rw [eq,e.symm_apply_apply]
  have hl : (rename pack F).length=F.length := by simp [rename]
  refine ⟨rename pack F,f ∘ unpack,images_rename hI (fun v hv=>by simp [left_inv v hv]),
    ?_,?_,?_,hl ▸ hN⟩
  · rintro ⟨a,ha⟩
    exact hB ⟨a ∘ pack,(sat_rename _ _ _).mp ha⟩
  · intro i hi
    rw [hl] at hi
    obtain ⟨a,ha⟩ := hM i hi
    refine ⟨a ∘ unpack,(except_rename _ _ _ _).mpr ?_⟩
    intro j hj hne
    refine (good_congr (a:=a) (b:=(a ∘ unpack) ∘ pack) ?_).mp (ha j hj hne)
    intro l hl
    have hm : F.getD j []∈ F := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hv : l/2∈vars F := mem_vars.mpr ⟨_,hm,l,hl,rfl⟩
    simp [left_inv _ hv]
  · rw [rename_vars,hl]
    ext v
    simp only [Finset.mem_range,Finset.mem_image]
    exact ⟨fun ⟨w,hw,h⟩=>h ▸ pack_bound w hw,
      fun hv=>⟨unpack v,unpack_mem v hv,right_inv v hv⟩⟩

lemma image_code (f : ℕ→ℕ) (l : ℕ) :
    2 * ((2*f (l/2))/2) + ((2*f (l/2)) % 2 + l % 2) % 2 = ren f l := by
  unfold ren
  omega

end PEqualNP.Outside.L_lib_25827_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_25827 :
    ∀ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  0 < n →
  (∀ c : ℕ, c < Cl.length → (0 < (Cl.getD c []).length ∧ ∀ p : ℕ, p < (Cl.getD c []).length → (Cl.getD c []).getD p 0 / 2 < n)) →
  bad Cl →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 2 ^ (n - 1) := by
  classical
  dsimp only
  intro Cl n hn hc hB
  open L_lib_25827_aux in
  have hs : ∀ c∈Cl, 0<c.length ∧ ∀ l∈c, l/2<n := by
    intro c h
    obtain ⟨i,hi,hg⟩ := List.mem_iff_getElem.mp h
    have h' : Cl.getD i []=c := (List.getD_eq_getElem _ _ hi).trans hg
    obtain ⟨hP,hL⟩ := hc i hi
    rw [h'] at hP hL
    refine ⟨hP,fun l hl=>?_⟩
    obtain ⟨p,hp,he⟩ := List.mem_iff_getElem.mp hl
    simpa only [List.getD_eq_getElem _ _ hp,he] using hL p hp
  open L_lib_25827_aux in
  have hb : Bad Cl := by
    rintro ⟨a,h⟩
    exact hB ⟨a,fun c hc=>(good_indices a _).mp (sat_indices.mp h c hc)⟩
  open L_lib_25827_aux in
  obtain ⟨F,f,hI,hFB,hM,hS,hL⟩ := contiguous (bounded_square Cl n hn hs hb)
  refine ⟨F,fun v=>2*f v,⟨⟨?_,?_⟩,?_,?_,?_⟩,hL⟩
  · intro c hc p hp
    have hl : F.getD c []∈F := by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    have hp' : (F.getD c []).getD p 0∈F.getD c [] := by
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    have h := mem_vars.mpr ⟨F.getD c [],hl,_,hp',rfl⟩
    rw [hS] at h
    exact Finset.mem_range.mp h
  · intro v hv
    have hh : v∈vars F := hS.symm ▸ Finset.mem_range.mpr hv
    obtain ⟨c,hc,l,hl,he⟩ := mem_vars.mp hh
    obtain ⟨i,hi,he'⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j,hj,hJ⟩ := List.mem_iff_getElem.mp hl
    have hd : F.getD i []=c := (List.getD_eq_getElem _ _ hi).trans he'
    refine ⟨i,hi,j,by simpa only [hd] using hj,?_⟩
    rw [hd,List.getD_eq_getElem _ _ hj,hJ,he]
  · rintro ⟨a,ha⟩
    exact hFB ⟨a,sat_indices.mpr (fun i hi=>(good_indices a _).mpr (ha i hi))⟩
  · intro i hi
    obtain ⟨a,ha⟩ := hM i hi
    exact ⟨a,fun j hj he=>(good_indices a _).mp (ha j hj he)⟩
  · intro i hi
    have h : F.getD i []∈F := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨j,hj,hF⟩ := List.mem_iff_getElem.mp (hI _ h)
    refine ⟨j,hj,?_⟩
    simp only [image_code,List.getD_eq_getElem _ _ hj]
    exact hF.symm
