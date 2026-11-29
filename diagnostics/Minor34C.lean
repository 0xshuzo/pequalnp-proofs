import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
theorem partial_exits (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J H : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (incl : H ⊆ T) (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ H, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ H, (∀ a ∈ A f, ∀ b ∈ A f, ¬ G a b) ∧ T.erase f ⊆ A f ∧ ∃ a ∈ A f, G f a) :
    J.card + H.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ H, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := sem_exposure hG hS hC (A f) (hA f hf).1 f (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w H := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, incl hg⟩))
  have hdis : Disjoint (J.image pos) (H.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : H.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, incl hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this


end PEqualNP.Outside.L_meta_971_aux
namespace Merge9800
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

theorem step (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) :
    (merges n D (carrierT n D P)).card < (merges n D (carrierT n D (insert x P))).card := by
  classical
  let mixed (v : ℕ) := x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : merges n D (carrierT n D P) ⊆ merges n D (carrierT n D (insert x P)) := by
    intro k hk
    obtain ⟨hr,out,oa,ob⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hr,lift out,lift oa,lift ob⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    rw [←eqm] at hk
    exact (Finset.mem_filter.mp hk).2.2
  cases ht : tag D j
  · rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya
      exact nb (joined a b).2
    · exact minimal _ bl ⟨xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    exact minimal _ al ⟨qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩

theorem support_price (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) :
    P.card ≤ (merges n D (carrierT n D P)).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end Merge9800

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} [DecidableRel G]
def nbr (G : Fin n → Fin n → Prop) [DecidableRel G] (v : (Fin n)) := Finset.univ.filter fun i => G v i

def Data (G : Fin n → Fin n → Prop) (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).all fun i => if i ∈ S then p i else true
def someEntry (S : Finset (Fin n)) (p : Fin n → Bool) :=
  (List.finRange n).any fun i => decide (i ∈ S) && p i
theorem every_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : every S p=true)
    {i : Fin n} (mem : i ∈ S) : p i = true := by
  have z := List.all_eq_true.mp h i (by simp)
  simpa [mem] using z
theorem some_ok {S : Finset (Fin n)} {p : Fin n → Bool} (h : someEntry S p=true) :
    ∃ i∈S, p i=true := by
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  exact ⟨i, of_decide_eq_true a,b⟩

def dataBit (G : Fin n → Fin n → Prop) [DecidableRel G] (Z T U H : Finset (Fin n))
    (A : Fin n → Finset (Fin n)) :=
  decide (H ⊆ T) && ((every Z fun i =>
    if i ∈ U then true else
      (someEntry T fun a => decide (G i a)) && every H (fun f =>
        someEntry (A f) (fun a => decide (G i a)))) &&
    every H (fun f => (every (A f) fun a => every (A f) (fun b => !decide (G a b))) &&
      (decide (T.erase f ⊆ A f) && someEntry (A f) (fun a => decide (G f a)))))

theorem dataBit_ok {G : Fin n → Fin n → Prop} [DecidableRel G] {Z T U H : Finset (Fin n)}
    {A : Fin n → Finset (Fin n)} (h : dataBit G Z T U H A=true) : Data G Z T U H A := by
  obtain ⟨sub,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rows,cols⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true sub,?_,?_⟩
  · intro i hz miss
    have q := every_ok rows hz
    simp only [miss,if_false] at q
    obtain ⟨can,visible⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨a,ha,edge⟩ := some_ok can
    refine ⟨⟨a,ha,of_decide_eq_true edge⟩,?_⟩
    intro f hf
    obtain ⟨b,hb,edge⟩ := some_ok (every_ok visible hf)
    exact ⟨b,hb,of_decide_eq_true edge⟩
  · intro f hf
    obtain ⟨ind,rest⟩ := Bool.and_eq_true_iff.mp (every_ok cols hf)
    obtain ⟨sub,occ⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨v,hv,edge⟩ := some_ok occ
    refine ⟨?_,of_decide_eq_true sub,⟨v,hv,of_decide_eq_true edge⟩⟩
    intro a ha b hb e
    have no := every_ok (every_ok ind ha) hb
    simpa [e] using no

inductive Good (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Finset (Fin n) → Prop where
 | done (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good G k Z
 | pivot (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (z : (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr G z ∩ T).card)
     (child : Good G k (Z.erase z)) : Good G k Z

theorem merges_mono {D : Dag} {T P : Finset (Fin n)} (h : P ⊆ T) :
    merges n D (carrierT n D P) ⊆ merges n D (carrierT n D T) := by
  have lift {w : ℕ} (hw : w∈carrierT n D P) : w∈carrierT n D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    {Z T U H : Finset (Fin n)} {A : (Fin n) → Finset (Fin n)} (inc : ineligSet n D ⊆ Z) (dat : Data G Z T U H A) :
    2*n-1+Bzero n D+H.card+(merges n D (carrierT n D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet n D
  let E := eligSet n D
  have total : I.card+E.card=n := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split n D
  have starts := (live.1 0 (List.length_pos_iff.mpr live.2.2)).1
  have positive : 0 < n := by omega
  omega

theorem panelBound {k : ℕ} {Z : Finset (Fin n)} {D : Dag} (hG : sem_Gr G) (live : StrictLive n D)
    (sem : sem_Comp n G D) (inc : ineligSet n D ⊆ Z) (valid : Good G k Z) : 2*n-1+Bzero n D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet n D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr G z ∩ T ⊆ supp n D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr G z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr G z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)


def mask (G : Fin n → Fin n → Prop) [DecidableRel G] (T : Finset (Fin n)) (i : Fin n) :=
  T.filter (G i)
def masks (G : Fin n → Fin n → Prop) [DecidableRel G] (T J : Finset (Fin n)) :=
  (J.image (mask G T)).filter (fun s=>2≤s.card)
def produced (n : Nat) (D : Dag) (T : Finset (Fin n)) :=
  (merges n D (carrierT n D T)).image (fun j=>supp n D (n+j) ∩ T)
theorem witnessMask {D : Dag} (strict : Strict n D)
    (B T : Finset (Fin n)) (sub : T ⊆ B) (i : Fin n) (w : Nat)
    (exactAt : ∀ a∈B,(a∈supp n D w ↔ G i a)) (large : 2 ≤ (mask G T i).card) :
    mask G T i ∈ produced n D T := by
  have eq : supp n D w ∩ T = mask G T i := by
    ext a
    simp only [Finset.mem_inter, mask, Finset.mem_filter]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨k,(exactAt a (sub k)).mp h⟩
    · rintro ⟨k,h⟩
      exact ⟨(exactAt a (sub k)).mpr h,k⟩
  obtain ⟨j,hj,hv⟩ := k4_mask_gate strict T w (eq.symm ▸ large)
  exact Finset.mem_image.mpr ⟨j,hj,hv.trans eq⟩
theorem maskZero {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (zero : Bzero n D=0) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card := by
  classical
  have cover : masks G T J ⊆ produced n D T := by
    intro m mem
    obtain ⟨pair,large⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp pair
    obtain ⟨j,s,-,-,-,eq⟩ := sem_exact_nbhd graph live.1 sem B stable
      (sem_noempty_chain_out graph live sem zero (inc hi))
    exact witnessMask live.1 B T sub i _ eq large
  exact (Finset.card_le_card cover).trans Finset.card_image_le

theorem maskOne {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (one : Bzero n D ≤ 1) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) (allNeighbors : ∀ i∈J,∀ a,G i a → a∈B) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card+1 := by
  classical
  have cover : ∀ a ∈ masks G T J,∀ b ∈ masks G T J,a ≠ b →
      a ∈ produced n D T ∨ b ∈ produced n D T := by
    intro a ha b hb neq
    obtain ⟨ia,la⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib,lb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ia
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ib
    have ki : k≠i := fun e => neq (congrArg (mask G T) e.symm)
    obtain ⟨v,kv,off⟩ := graph.2.2.1 _ _ ki
    rcases sem_shared_empty graph live sem one B stable (inc hi) (inc hk)
      ⟨v,allNeighbors k hk v kv,kv,off⟩ with ⟨j,s,-,-,-,eq⟩|⟨j,s,-,-,-,eq⟩
    · exact Or.inl (witnessMask live.1 B T sub i _ eq la)
    · exact Or.inr (witnessMask live.1 B T sub k _ eq lb)
  obtain ⟨Z,-,count,pr⟩ := sem_all_but_one (masks G T J) (fun m=>m∈produced n D T) cover
  have l : Z.card ≤ (produced n D T).card := Finset.card_le_card pr
  have h : (produced n D T).card ≤ (merges n D (carrierT n D T)).card := Finset.card_image_le
  omega

namespace Minor20
abbrev V := Fin 20
def neighbors : Array Nat := #[659456,270336,540672,36864,77824,155648,282624,565248,114688,196608,425984,851968,89,178,356,1416,2832,1569,3138,2181]
def adj (i j : V) : Prop := neighbors[i.val]!.testBit j.val = true
instance (i j : V) : Decidable (adj i j) := by unfold adj; infer_instance
def mems (z : Nat) : Finset V := Finset.univ.filter (fun i=>z.testBit i.val)
theorem graph : sem_Gr adj := by unfold sem_Gr; decide +kernel
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem row0 : Good adj 6 (mems 2799) := by
  have datum : Data adj (mems 2799) (mems 528384) (mems 546) (mems 4096) (fun i : V => if i.val=12 then mems 573970 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row1 : Good adj 6 (mems 3823) := by
  have datum : Data adj (mems 3823) (mems 393216) (mems 140) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3823).erase 10=mems 2799 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (sub.symm ▸ row0)
theorem row2 : Good adj 6 (mems 4079) := by
  have datum : Data adj (mems 4079) (mems 114688) (mems 3) (mems 65536) (fun i : V => if i.val=16 then mems 704530 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4079).erase 8=mems 3823 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ row1)
theorem row3 : Good adj 6 (mems 4095) := by
  have datum : Data adj (mems 4095) (mems 77824) (mems 1028) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4095).erase 4=mems 4079 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ row2)
theorem row4 : Good adj 6 (mems 8102) := by
  have datum : Data adj (mems 8102) (mems 24576) (mems 7680) (mems 24576) (fun i : V => if i.val=13 then mems 311825 else if i.val=14 then mems 565824 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row5 : Good adj 6 (mems 12109) := by
  have datum : Data adj (mems 12109) (mems 20480) (mems 11776) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 561698 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row6 : Good adj 6 (mems 16132) := by
  have datum : Data adj (mems 16132) (mems 65536) (mems 13316) (mems 65536) (fun i : V => if i.val=16 then mems 409752 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row7 : Good adj 6 (mems 20123) := by
  have datum : Data adj (mems 20123) (mems 12288) (mems 19968) (mems 12288) (fun i : V => if i.val=12 then mems 174148 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row8 : Good adj 6 (mems 24194) := by
  have datum : Data adj (mems 24194) (mems 262144) (mems 21120) (mems 262144) (fun i : V => if i.val=18 then mems 106565 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row9 : Good adj 6 (mems 28169) := by
  have datum : Data adj (mems 28169) (mems 131072) (mems 26632) (mems 131072) (fun i : V => if i.val=17 then mems 102438 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row10 : Good adj 6 (mems 32256) := by
  have datum : Data adj (mems 32256) (mems 0) (mems 32256) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row11 : Good adj 6 (mems 35447) := by
  have datum : Data adj (mems 35447) (mems 12288) (mems 35332) (mems 12288) (fun i : V => if i.val=12 then mems 157704 else if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row12 : Good adj 6 (mems 39462) := by
  have datum : Data adj (mems 39462) (mems 8192) (mems 39428) (mems 8192) (fun i : V => if i.val=13 then mems 279193 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row13 : Good adj 6 (mems 43589) := by
  have datum : Data adj (mems 43589) (mems 524288) (mems 41536) (mems 524288) (fun i : V => if i.val=19 then mems 87170 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row14 : Good adj 6 (mems 47620) := by
  have datum : Data adj (mems 47620) (mems 0) (mems 47620) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row15 : Good adj 6 (mems 51731) := by
  have datum : Data adj (mems 51731) (mems 65536) (mems 49155) (mems 65536) (fun i : V => if i.val=16 then mems 397700 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row16 : Good adj 6 (mems 55810) := by
  have datum : Data adj (mems 55810) (mems 0) (mems 55810) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row17 : Good adj 6 (mems 59905) := by
  have datum : Data adj (mems 59905) (mems 0) (mems 59905) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row18 : Good adj 6 (mems 64000) := by
  have datum : Data adj (mems 64000) (mems 0) (mems 64000) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row19 : Good adj 6 (mems 66799) := by
  have datum : Data adj (mems 66799) (mems 20480) (mems 66690) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row20 : Good adj 6 (mems 70822) := by
  have datum : Data adj (mems 70822) (mems 8192) (mems 70660) (mems 8192) (fun i : V => if i.val=13 then mems 311825 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row21 : Good adj 6 (mems 74829) := by
  have datum : Data adj (mems 74829) (mems 4096) (mems 74756) (mems 4096) (fun i : V => if i.val=12 then mems 182290 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row22 : Good adj 6 (mems 78852) := by
  have datum : Data adj (mems 78852) (mems 0) (mems 78852) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row23 : Good adj 6 (mems 83083) := by
  have datum : Data adj (mems 83083) (mems 32768) (mems 81923) (mems 32768) (fun i : V => if i.val=15 then mems 145668 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row24 : Good adj 6 (mems 87170) := by
  have datum : Data adj (mems 87170) (mems 0) (mems 87170) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row25 : Good adj 6 (mems 91145) := by
  have datum : Data adj (mems 91145) (mems 0) (mems 91145) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row26 : Good adj 6 (mems 98407) := by
  have datum : Data adj (mems 98407) (mems 16384) (mems 98307) (mems 16384) (fun i : V => if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row27 : Good adj 6 (mems 102438) := by
  have datum : Data adj (mems 102438) (mems 0) (mems 102438) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row28 : Good adj 6 (mems 106565) := by
  have datum : Data adj (mems 106565) (mems 0) (mems 106565) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row29 : Good adj 6 (mems 114691) := by
  have datum : Data adj (mems 114691) (mems 0) (mems 114691) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row30 : Good adj 6 (mems 133598) := by
  have datum : Data adj (mems 133598) (mems 12288) (mems 133380) (mems 12288) (fun i : V => if i.val=12 then mems 59905 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row31 : Good adj 6 (mems 137606) := by
  have datum : Data adj (mems 137606) (mems 524288) (mems 135426) (mems 524288) (fun i : V => if i.val=19 then mems 91145 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row32 : Good adj 6 (mems 141644) := by
  have datum : Data adj (mems 141644) (mems 16384) (mems 141320) (mems 16384) (fun i : V => if i.val=14 then mems 561698 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row33 : Good adj 6 (mems 145668) := by
  have datum : Data adj (mems 145668) (mems 0) (mems 145668) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row34 : Good adj 6 (mems 149658) := by
  have datum : Data adj (mems 149658) (mems 8192) (mems 149512) (mems 8192) (fun i : V => if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row35 : Good adj 6 (mems 153730) := by
  have datum : Data adj (mems 153730) (mems 0) (mems 153730) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row36 : Good adj 6 (mems 157704) := by
  have datum : Data adj (mems 157704) (mems 0) (mems 157704) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row37 : Good adj 6 (mems 165974) := by
  have datum : Data adj (mems 165974) (mems 262144) (mems 163860) (mems 262144) (fun i : V => if i.val=18 then mems 78852 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row38 : Good adj 6 (mems 169990) := by
  have datum : Data adj (mems 169990) (mems 0) (mems 169990) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row39 : Good adj 6 (mems 174148) := by
  have datum : Data adj (mems 174148) (mems 0) (mems 174148) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row40 : Good adj 6 (mems 178180) := by
  have datum : Data adj (mems 178180) (mems 0) (mems 178180) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row41 : Good adj 6 (mems 182290) := by
  have datum : Data adj (mems 182290) (mems 0) (mems 182290) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row42 : Good adj 6 (mems 186370) := by
  have datum : Data adj (mems 186370) (mems 0) (mems 186370) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row43 : Good adj 6 (mems 194560) := by
  have datum : Data adj (mems 194560) (mems 0) (mems 194560) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row44 : Good adj 6 (mems 196814) := by
  have datum : Data adj (mems 196814) (mems 4096) (mems 196742) (mems 4096) (fun i : V => if i.val=12 then mems 51731 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row45 : Good adj 6 (mems 200838) := by
  have datum : Data adj (mems 200838) (mems 0) (mems 200838) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row46 : Good adj 6 (mems 204876) := by
  have datum : Data adj (mems 204876) (mems 0) (mems 204876) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row47 : Good adj 6 (mems 213130) := by
  have datum : Data adj (mems 213130) (mems 0) (mems 213130) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row48 : Good adj 6 (mems 217218) := by
  have datum : Data adj (mems 217218) (mems 0) (mems 217218) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row49 : Good adj 6 (mems 229446) := by
  have datum : Data adj (mems 229446) (mems 0) (mems 229446) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row50 : Good adj 6 (mems 233478) := by
  have datum : Data adj (mems 233478) (mems 0) (mems 233478) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row51 : Good adj 6 (mems 237636) := by
  have datum : Data adj (mems 237636) (mems 0) (mems 237636) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row52 : Good adj 6 (mems 263101) := by
  have datum : Data adj (mems 263101) (mems 12288) (mems 262916) (mems 12288) (fun i : V => if i.val=12 then mems 174148 else if i.val=13 then mems 55810 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row53 : Good adj 6 (mems 267172) := by
  have datum : Data adj (mems 267172) (mems 16384) (mems 266880) (mems 16384) (fun i : V => if i.val=14 then mems 565824 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row54 : Good adj 6 (mems 271117) := by
  have datum : Data adj (mems 271117) (mems 4096) (mems 271108) (mems 4096) (fun i : V => if i.val=12 then mems 165974 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row55 : Good adj 6 (mems 275204) := by
  have datum : Data adj (mems 275204) (mems 0) (mems 275204) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row56 : Good adj 6 (mems 279193) := by
  have datum : Data adj (mems 279193) (mems 4096) (mems 279168) (mems 4096) (fun i : V => if i.val=12 then mems 174148 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row57 : Good adj 6 (mems 283264) := by
  have datum : Data adj (mems 283264) (mems 0) (mems 283264) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row58 : Good adj 6 (mems 287241) := by
  have datum : Data adj (mems 287241) (mems 0) (mems 287241) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row59 : Good adj 6 (mems 295477) := by
  have datum : Data adj (mems 295477) (mems 131072) (mems 294932) (mems 131072) (fun i : V => if i.val=17 then mems 78852 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row60 : Good adj 6 (mems 299556) := by
  have datum : Data adj (mems 299556) (mems 0) (mems 299556) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row61 : Good adj 6 (mems 303621) := by
  have datum : Data adj (mems 303621) (mems 0) (mems 303621) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row62 : Good adj 6 (mems 307716) := by
  have datum : Data adj (mems 307716) (mems 0) (mems 307716) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row63 : Good adj 6 (mems 311825) := by
  have datum : Data adj (mems 311825) (mems 0) (mems 311825) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row64 : Good adj 6 (mems 320001) := by
  have datum : Data adj (mems 320001) (mems 0) (mems 320001) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row65 : Good adj 6 (mems 327853) := by
  have datum : Data adj (mems 327853) (mems 524288) (mems 327720) (mems 524288) (fun i : V => if i.val=19 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row66 : Good adj 6 (mems 331940) := by
  have datum : Data adj (mems 331940) (mems 0) (mems 331940) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row67 : Good adj 6 (mems 335885) := by
  have datum : Data adj (mems 335885) (mems 0) (mems 335885) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row68 : Good adj 6 (mems 344201) := by
  have datum : Data adj (mems 344201) (mems 0) (mems 344201) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row69 : Good adj 6 (mems 352265) := by
  have datum : Data adj (mems 352265) (mems 0) (mems 352265) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row70 : Good adj 6 (mems 360485) := by
  have datum : Data adj (mems 360485) (mems 0) (mems 360485) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row71 : Good adj 6 (mems 364580) := by
  have datum : Data adj (mems 364580) (mems 0) (mems 364580) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row72 : Good adj 6 (mems 368645) := by
  have datum : Data adj (mems 368645) (mems 0) (mems 368645) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row73 : Good adj 6 (mems 385025) := by
  have datum : Data adj (mems 385025) (mems 0) (mems 385025) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row74 : Good adj 6 (mems 393628) := by
  have datum : Data adj (mems 393628) (mems 32768) (mems 393236) (mems 32768) (fun i : V => if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row75 : Good adj 6 (mems 397700) := by
  have datum : Data adj (mems 397700) (mems 0) (mems 397700) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row76 : Good adj 6 (mems 401676) := by
  have datum : Data adj (mems 401676) (mems 0) (mems 401676) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row77 : Good adj 6 (mems 405764) := by
  have datum : Data adj (mems 405764) (mems 0) (mems 405764) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row78 : Good adj 6 (mems 409752) := by
  have datum : Data adj (mems 409752) (mems 0) (mems 409752) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row79 : Good adj 6 (mems 426004) := by
  have datum : Data adj (mems 426004) (mems 0) (mems 426004) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row80 : Good adj 6 (mems 458892) := by
  have datum : Data adj (mems 458892) (mems 0) (mems 458892) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row81 : Good adj 6 (mems 462980) := by
  have datum : Data adj (mems 462980) (mems 0) (mems 462980) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row82 : Good adj 6 (mems 466956) := by
  have datum : Data adj (mems 466956) (mems 0) (mems 466956) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row83 : Good adj 6 (mems 475272) := by
  have datum : Data adj (mems 475272) (mems 0) (mems 475272) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row84 : Good adj 6 (mems 479360) := by
  have datum : Data adj (mems 479360) (mems 0) (mems 479360) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row85 : Good adj 6 (mems 503812) := by
  have datum : Data adj (mems 503812) (mems 16) (mems 425988) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row86 : Good adj 6 (mems 526202) := by
  have datum : Data adj (mems 526202) (mems 12288) (mems 526080) (mems 12288) (fun i : V => if i.val=12 then mems 59905 else if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row87 : Good adj 6 (mems 530210) := by
  have datum : Data adj (mems 530210) (mems 131072) (mems 528642) (mems 131072) (fun i : V => if i.val=17 then mems 106565 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row88 : Good adj 6 (mems 534344) := by
  have datum : Data adj (mems 534344) (mems 32768) (mems 533056) (mems 32768) (fun i : V => if i.val=15 then mems 153730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row89 : Good adj 6 (mems 538368) := by
  have datum : Data adj (mems 538368) (mems 0) (mems 538368) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row90 : Good adj 6 (mems 542234) := by
  have datum : Data adj (mems 542234) (mems 4096) (mems 542210) (mems 4096) (fun i : V => if i.val=12 then mems 43589 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row91 : Good adj 6 (mems 546306) := by
  have datum : Data adj (mems 546306) (mems 0) (mems 546306) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row92 : Good adj 6 (mems 550408) := by
  have datum : Data adj (mems 550408) (mems 0) (mems 550408) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row93 : Good adj 6 (mems 554496) := by
  have datum : Data adj (mems 554496) (mems 0) (mems 554496) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row94 : Good adj 6 (mems 557682) := by
  have datum : Data adj (mems 557682) (mems 8192) (mems 557632) (mems 8192) (fun i : V => if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row95 : Good adj 6 (mems 561698) := by
  have datum : Data adj (mems 561698) (mems 0) (mems 561698) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row96 : Good adj 6 (mems 565824) := by
  have datum : Data adj (mems 565824) (mems 0) (mems 565824) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row97 : Good adj 6 (mems 573970) := by
  have datum : Data adj (mems 573970) (mems 0) (mems 573970) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row98 : Good adj 6 (mems 578050) := by
  have datum : Data adj (mems 578050) (mems 0) (mems 578050) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row99 : Good adj 6 (mems 590954) := by
  have datum : Data adj (mems 590954) (mems 262144) (mems 589864) (mems 262144) (fun i : V => if i.val=18 then mems 47620 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row100 : Good adj 6 (mems 594978) := by
  have datum : Data adj (mems 594978) (mems 0) (mems 594978) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row101 : Good adj 6 (mems 599112) := by
  have datum : Data adj (mems 599112) (mems 0) (mems 599112) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row102 : Good adj 6 (mems 607242) := by
  have datum : Data adj (mems 607242) (mems 0) (mems 607242) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row103 : Good adj 6 (mems 611330) := by
  have datum : Data adj (mems 611330) (mems 0) (mems 611330) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row104 : Good adj 6 (mems 615432) := by
  have datum : Data adj (mems 615432) (mems 0) (mems 615432) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row105 : Good adj 6 (mems 619520) := by
  have datum : Data adj (mems 619520) (mems 0) (mems 619520) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row106 : Good adj 6 (mems 622690) := by
  have datum : Data adj (mems 622690) (mems 0) (mems 622690) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row107 : Good adj 6 (mems 626722) := by
  have datum : Data adj (mems 626722) (mems 0) (mems 626722) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row108 : Good adj 6 (mems 655706) := by
  have datum : Data adj (mems 655706) (mems 4096) (mems 655618) (mems 4096) (fun i : V => if i.val=12 then mems 59905 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row109 : Good adj 6 (mems 659714) := by
  have datum : Data adj (mems 659714) (mems 0) (mems 659714) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row110 : Good adj 6 (mems 663880) := by
  have datum : Data adj (mems 663880) (mems 0) (mems 663880) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row111 : Good adj 6 (mems 671770) := by
  have datum : Data adj (mems 671770) (mems 0) (mems 671770) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row112 : Good adj 6 (mems 688210) := by
  have datum : Data adj (mems 688210) (mems 0) (mems 688210) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row113 : Good adj 6 (mems 704530) := by
  have datum : Data adj (mems 704530) (mems 0) (mems 704530) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row114 : Good adj 6 (mems 720970) := by
  have datum : Data adj (mems 720970) (mems 0) (mems 720970) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row115 : Good adj 6 (mems 729160) := by
  have datum : Data adj (mems 729160) (mems 0) (mems 729160) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row116 : Good adj 6 (mems 737290) := by
  have datum : Data adj (mems 737290) (mems 0) (mems 737290) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row117 : Good adj 6 (mems 753730) := by
  have datum : Data adj (mems 753730) (mems 0) (mems 753730) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row118 : Good adj 6 (mems 761920) := by
  have datum : Data adj (mems 761920) (mems 0) (mems 761920) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row119 : Good adj 6 (mems 774146) := by
  have datum : Data adj (mems 774146) (mems 1) (mems 114690) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row120 : Good adj 6 (mems 787256) := by
  have datum : Data adj (mems 787256) (mems 65536) (mems 786472) (mems 65536) (fun i : V => if i.val=16 then mems 153730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row121 : Good adj 6 (mems 791328) := by
  have datum : Data adj (mems 791328) (mems 0) (mems 791328) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row122 : Good adj 6 (mems 795400) := by
  have datum : Data adj (mems 795400) (mems 0) (mems 795400) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row123 : Good adj 6 (mems 799488) := by
  have datum : Data adj (mems 799488) (mems 0) (mems 799488) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row124 : Good adj 6 (mems 803352) := by
  have datum : Data adj (mems 803352) (mems 0) (mems 803352) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row125 : Good adj 6 (mems 811528) := by
  have datum : Data adj (mems 811528) (mems 0) (mems 811528) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row126 : Good adj 6 (mems 819760) := by
  have datum : Data adj (mems 819760) (mems 0) (mems 819760) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row127 : Good adj 6 (mems 823840) := by
  have datum : Data adj (mems 823840) (mems 0) (mems 823840) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row128 : Good adj 6 (mems 836112) := by
  have datum : Data adj (mems 836112) (mems 0) (mems 836112) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row129 : Good adj 6 (mems 848384) := by
  have datum : Data adj (mems 848384) (mems 64) (mems 565760) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row130 : Good adj 6 (mems 852008) := by
  have datum : Data adj (mems 852008) (mems 0) (mems 852008) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row131 : Good adj 6 (mems 888864) := by
  have datum : Data adj (mems 888864) (mems 0) (mems 888864) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row132 : Good adj 6 (mems 917784) := by
  have datum : Data adj (mems 917784) (mems 0) (mems 917784) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row133 : Good adj 6 (mems 925960) := by
  have datum : Data adj (mems 925960) (mems 0) (mems 925960) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row134 : Good adj 6 (mems 930048) := by
  have datum : Data adj (mems 930048) (mems 0) (mems 930048) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row135 : Good adj 6 (mems 933912) := by
  have datum : Data adj (mems 933912) (mems 0) (mems 933912) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row136 : Good adj 6 (mems 966672) := by
  have datum : Data adj (mems 966672) (mems 0) (mems 966672) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row137 : Good adj 6 (mems 1007624) := by
  have datum : Data adj (mems 1007624) (mems 32) (mems 851976) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row138 : Good adj 6 (mems 1040384) := by
  have datum : Data adj (mems 1040384) (mems 32) (mems 884736) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem row139 : Good adj 6 (mems 1044480) := by
  have datum : Data adj (mems 1044480) (mems 17) (mems 311296) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 1044480).erase 12=mems 1040384 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (sub.symm ▸ row138)
def rootMasks : Array Nat := #[4095,8102,12109,16132,20123,24194,28169,32256,35447,39462,43589,47620,51731,55810,59905,64000,66799,70822,74829,78852,83083,87170,91145,98407,102438,106565,114691,133598,137606,141644,145668,149658,153730,157704,165974,169990,174148,178180,182290,186370,194560,196814,200838,204876,213130,217218,229446,233478,237636,263101,267172,271117,275204,279193,283264,287241,295477,299556,303621,307716,311825,320001,327853,331940,335885,344201,352265,360485,364580,368645,385025,393628,397700,401676,405764,409752,426004,458892,462980,466956,475272,479360,503812,526202,530210,534344,538368,542234,546306,550408,554496,557682,561698,565824,573970,578050,590954,594978,599112,607242,611330,615432,619520,622690,626722,655706,659714,663880,671770,688210,704530,720970,729160,737290,753730,761920,774146,787256,791328,795400,799488,803352,811528,819760,823840,836112,848384,852008,888864,917784,925960,930048,933912,966672,1007624,1044480]
def zone (i : Fin 136) := mems (rootMasks[i.val]!)
theorem everyRoot (i : Fin 136) : Good adj 6 (zone i) := by
  fin_cases i
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row139
def picks : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,102,23,24,25,82,26,116,70,135,27,28,29,30,31,32,33,40,34,35,36,37,38,39,40,40,41,42,43,82,44,45,134,135,46,47,48,82,116,116,135,135,49,50,51,52,53,54,55,126,56,57,58,59,60,126,61,126,62,63,64,82,65,81,66,135,67,68,69,82,70,135,70,135,71,72,73,74,75,81,134,135,76,82,82,82,133,135,135,135,77,78,79,82,80,81,134,135,82,82,82,82,135,135,135,135,83,84,85,86,87,88,89,90,91,92,93,126,94,95,126,126,96,97,98,102,99,100,101,102,103,104,115,135,116,116,135,135,105,106,107,131,108,116,134,135,109,116,115,135,110,116,135,135,111,116,112,135,113,116,134,135,114,116,115,135,116,116,135,135,117,118,119,120,121,126,122,126,123,124,126,126,125,126,126,126,127,128,134,135,134,135,134,135,128,128,135,135,135,135,135,135,129,131,130,131,132,135,134,135,133,135,135,135,133,135,135,135,134,135,134,135,134,135,134,135,135,135,135,135,135,135,135,135]

def pick (i : Fin 256) : Fin 136 := Fin.ofNat 136 (picks[i.val]!)
def ln (k : Fin 8) : V := ⟨12+k.val,by have := k.isLt; omega⟩
def legal (k : Fin 256) (v : V) : Prop :=
  if v.val<12 then ∀ i : Fin 8,k.val.testBit i.val=true → ¬adj v (ln i)
  else k.val.testBit (v.val-12)=true
instance (k : Fin 256) (v : V) : Decidable (legal k v) := by unfold legal; infer_instance
def code (I : Finset V) : Fin 256 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 8=>decide (ln i ∈ I)))).toFin.cast (by simp)
theorem bit_code (I : Finset V) (i : Fin 8) : (code I).val.testBit i.val = decide (ln i ∈ I) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 8=>decide (ln j ∈ I)))).getLsbD i.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem legal_mem {I : Finset V} (stable : ∀ u∈I,∀ v∈I,¬adj u v) {v : V} (hv : v∈I) :
    legal (code I) v := by
  unfold legal
  split_ifs with h
  · intro i on
    rw [bit_code] at on
    exact stable v hv _ (of_decide_eq_true on)
  · let j : Fin 8 := ⟨v.val-12,by have := v.isLt; omega⟩
    have eq : ln j=v := Fin.ext (by dsimp [ln,j]; omega)
    change (code I).val.testBit j.val = true
    rw [bit_code,decide_eq_true_eq,eq]
    exact hv
theorem covers0 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (0*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers1 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (1*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers2 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (2*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers3 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (3*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers4 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (4*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers5 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (5*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers6 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (6*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers7 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (7*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers8 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (8*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers9 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (9*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers10 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (10*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers11 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (11*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers12 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (12*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers13 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (13*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers14 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (14*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem covers15 : ∀ j : Fin 16, ∀ v : V, let k := Fin.ofNat 256 (15*16+j.val); legal k v → v∈zone (pick k) := by decide +kernel
theorem cover (k : Fin 256) (v : V) : legal k v → v∈zone (pick k) := by
  let hi : Fin 16 := ⟨k.val/16,by have := k.isLt; omega⟩
  let lo : Fin 16 := ⟨k.val%16,by omega⟩
  have eq : Fin.ofNat 256 (hi.val*16+lo.val)=k := by
    apply Fin.ext
    change (k.val/16*16+k.val%16)%256=k.val
    have := k.isLt
    omega
  rw [←eq]
  generalize hi = i
  fin_cases i
  · exact covers0 lo v
  · exact covers1 lo v
  · exact covers2 lo v
  · exact covers3 lo v
  · exact covers4 lo v
  · exact covers5 lo v
  · exact covers6 lo v
  · exact covers7 lo v
  · exact covers8 lo v
  · exact covers9 lo v
  · exact covers10 lo v
  · exact covers11 lo v
  · exact covers12 lo v
  · exact covers13 lo v
  · exact covers14 lo v
  · exact covers15 lo v

theorem physical {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D) :
    33 + Bzero 20 D ≤ D.length := by
  let I := ineligSet 20 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  have subset : I ⊆ zone (pick (code I)) := fun v hv=> cover _ _ (legal_mem stable hv)
  have p := panelBound graph live sem subset (everyRoot _)
  omega
theorem price0 : Good adj 5 (mems 1774) := by
  have datum : Data adj (mems 1774) (mems 24576) (mems 1544) (mems 24576) (fun i : V => if i.val=13 then mems 311825 else if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price1 : Good adj 5 (mems 1775) := by
  have datum : Data adj (mems 1775) (mems 135168) (mems 134) (mems 4096) (fun i : V => if i.val=12 then mems 182290 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 1775).erase 0=mems 1774 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (sub.symm ▸ price0)
theorem price2 : Good adj 5 (mems 2031) := by
  have datum : Data adj (mems 2031) (mems 114688) (mems 3) (mems 65536) (fun i : V => if i.val=16 then mems 182290 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 2031).erase 8=mems 1775 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ price1)
theorem price3 : Good adj 5 (mems 2047) := by
  have datum : Data adj (mems 2047) (mems 77824) (mems 1028) (mems 65536) (fun i : V => if i.val=16 then mems 178180 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 2047).erase 4=mems 2031 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price2)
theorem price4 : Good adj 5 (mems 2863) := by
  have datum : Data adj (mems 2863) (mems 81920) (mems 11) (mems 81920) (fun i : V => if i.val=14 then mems 599112 else if i.val=16 then mems 409752 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price5 : Good adj 5 (mems 2991) := by
  have datum : Data adj (mems 2991) (mems 532480) (mems 776) (mems 8192) (fun i : V => if i.val=13 then mems 803352 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 2991).erase 7=mems 2863 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (sub.symm ▸ price4)
theorem price6 : Good adj 5 (mems 3055) := by
  have datum : Data adj (mems 3055) (mems 282624) (mems 640) (mems 266240) (fun i : V => if i.val=12 then mems 836112 else if i.val=18 then mems 554496 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3055).erase 6=mems 2991 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price5)
theorem price7 : Good adj 5 (mems 3071) := by
  have datum : Data adj (mems 3071) (mems 77824) (mems 4) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3071).erase 4=mems 3055 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price6)
theorem price8 : Good adj 5 (mems 1263) := by
  have datum : Data adj (mems 1263) (mems 20480) (mems 1154) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price9 : Good adj 5 (mems 3311) := by
  have datum : Data adj (mems 3311) (mems 786432) (mems 40) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3311).erase 11=mems 1263 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (sub.symm ▸ price8)
theorem price10 : Good adj 5 (mems 3567) := by
  have datum : Data adj (mems 3567) (mems 114688) (mems 3) (mems 65536) (fun i : V => if i.val=16 then mems 311825 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3567).erase 8=mems 3311 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ price9)
theorem price11 : Good adj 5 (mems 3583) := by
  have datum : Data adj (mems 3583) (mems 77824) (mems 1028) (mems 65536) (fun i : V => if i.val=16 then mems 307716 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3583).erase 4=mems 3567 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price10)
theorem price12 : Good adj 5 (mems 2798) := by
  have datum : Data adj (mems 2798) (mems 24576) (mems 2568) (mems 24576) (fun i : V => if i.val=13 then mems 311825 else if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price13 : Good adj 5 (mems 2799) := by
  have datum : Data adj (mems 2799) (mems 528384) (mems 546) (mems 4096) (fun i : V => if i.val=12 then mems 573970 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 2799).erase 0=mems 2798 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (sub.symm ▸ price12)
theorem price14 : Good adj 5 (mems 3823) := by
  have datum : Data adj (mems 3823) (mems 425984) (mems 4) (mems 32768) (fun i : V => if i.val=15 then mems 405764 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3823).erase 10=mems 2799 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (sub.symm ▸ price13)
theorem price15 : Good adj 5 (mems 3839) := by
  have datum : Data adj (mems 3839) (mems 77824) (mems 1028) (mems 65536) (fun i : V => if i.val=16 then mems 405764 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3839).erase 4=mems 3823 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price14)
theorem price16 : Good adj 5 (mems 3855) := by
  have datum : Data adj (mems 3855) (mems 98304) (mems 7) (mems 98304) (fun i : V => if i.val=15 then mems 200838 else if i.val=16 then mems 426004 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price17 : Good adj 5 (mems 3887) := by
  have datum : Data adj (mems 3887) (mems 147456) (mems 2058) (mems 16384) (fun i : V => if i.val=14 then mems 688210 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3887).erase 5=mems 3855 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (sub.symm ▸ price16)
theorem price18 : Good adj 5 (mems 3903) := by
  have datum : Data adj (mems 3903) (mems 77824) (mems 1028) (mems 12288) (fun i : V => if i.val=12 then mems 237636 else if i.val=13 then mems 462980 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3903).erase 4=mems 3887 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price17)
theorem price19 : Good adj 5 (mems 3967) := by
  have datum : Data adj (mems 3967) (mems 282624) (mems 512) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3967).erase 6=mems 3903 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price18)
theorem price20 : Good adj 5 (mems 4031) := by
  have datum : Data adj (mems 4031) (mems 565248) (mems 512) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4031).erase 7=mems 3903 := by decide +kernel
  exact .pivot _ _ _ _ _ 7 datum (by decide +kernel) (sub.symm ▸ price18)
theorem price21 : Good adj 5 (mems 3022) := by
  have datum : Data adj (mems 3022) (mems 49152) (mems 2562) (mems 49152) (fun i : V => if i.val=14 then mems 561698 else if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price22 : Good adj 5 (mems 3023) := by
  have datum : Data adj (mems 3023) (mems 528384) (mems 770) (mems 4096) (fun i : V => if i.val=12 then mems 573970 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3023).erase 0=mems 3022 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (sub.symm ▸ price21)
theorem price23 : Good adj 5 (mems 4047) := by
  have datum : Data adj (mems 4047) (mems 425984) (mems 4) (mems 131072) (fun i : V => if i.val=17 then mems 364580 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4047).erase 10=mems 3023 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (sub.symm ▸ price22)
theorem price24 : Good adj 5 (mems 4063) := by
  have datum : Data adj (mems 4063) (mems 77824) (mems 1028) (mems 8192) (fun i : V => if i.val=13 then mems 364580 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4063).erase 4=mems 4047 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price23)
theorem price25 : Good adj 5 (mems 4079) := by
  have datum : Data adj (mems 4079) (mems 114688) (mems 3) (mems 65536) (fun i : V => if i.val=16 then mems 704530 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4079).erase 8=mems 3823 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ price14)
theorem price26 : Good adj 5 (mems 1991) := by
  have datum : Data adj (mems 1991) (mems 49152) (mems 515) (mems 49152) (fun i : V => if i.val=14 then mems 561698 else if i.val=15 then mems 157704 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price27 : Good adj 5 (mems 2007) := by
  have datum : Data adj (mems 2007) (mems 12288) (mems 1796) (mems 12288) (fun i : V => if i.val=12 then mems 157704 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 2007).erase 4=mems 1991 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price26)
theorem price28 : Good adj 5 (mems 4055) := by
  have datum : Data adj (mems 4055) (mems 851968) (mems 0) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4055).erase 11=mems 2007 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 datum (by decide +kernel) (sub.symm ▸ price27)
theorem price29 : Good adj 5 (mems 4087) := by
  have datum : Data adj (mems 4087) (mems 155648) (mems 2048) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4087).erase 5=mems 4055 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (sub.symm ▸ price28)
theorem price30 : Good adj 5 (mems 2987) := by
  have datum : Data adj (mems 2987) (mems 40960) (mems 2561) (mems 40960) (fun i : V => if i.val=13 then mems 311825 else if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price31 : Good adj 5 (mems 3051) := by
  have datum : Data adj (mems 3051) (mems 20480) (mems 2690) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 47620 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3051).erase 6=mems 2987 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price30)
theorem price32 : Good adj 5 (mems 4075) := by
  have datum : Data adj (mems 4075) (mems 425984) (mems 0) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4075).erase 10=mems 3051 := by decide +kernel
  exact .pivot _ _ _ _ _ 10 datum (by decide +kernel) (sub.symm ▸ price31)
theorem price33 : Good adj 5 (mems 4091) := by
  have datum : Data adj (mems 4091) (mems 77824) (mems 1024) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4091).erase 4=mems 4075 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price32)
theorem price34 : Good adj 5 (mems 3772) := by
  have datum : Data adj (mems 3772) (mems 40960) (mems 2564) (mems 40960) (fun i : V => if i.val=13 then mems 55810 else if i.val=15 then mems 145668 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price35 : Good adj 5 (mems 3773) := by
  have datum : Data adj (mems 3773) (mems 655360) (mems 24) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3773).erase 0=mems 3772 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 datum (by decide +kernel) (sub.symm ▸ price34)
theorem price36 : Good adj 5 (mems 4029) := by
  have datum : Data adj (mems 4029) (mems 114688) (mems 1) (mems 16384) (fun i : V => if i.val=14 then mems 753730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4029).erase 8=mems 3773 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ price35)
theorem price37 : Good adj 5 (mems 4093) := by
  have datum : Data adj (mems 4093) (mems 282624) (mems 640) (mems 262144) (fun i : V => if i.val=18 then mems 217218 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4093).erase 6=mems 4029 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price36)
theorem price38 : Good adj 5 (mems 3742) := by
  have datum : Data adj (mems 3742) (mems 40960) (mems 2564) (mems 40960) (fun i : V => if i.val=13 then mems 299556 else if i.val=15 then mems 145668 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price39 : Good adj 5 (mems 3806) := by
  have datum : Data adj (mems 3806) (mems 266240) (mems 644) (mems 4096) (fun i : V => if i.val=12 then mems 303621 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 3806).erase 6=mems 3742 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price38)
theorem price40 : Good adj 5 (mems 4062) := by
  have datum : Data adj (mems 4062) (mems 114688) (mems 2) (mems 16384) (fun i : V => if i.val=14 then mems 626722 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4062).erase 8=mems 3806 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 datum (by decide +kernel) (sub.symm ▸ price39)
theorem price41 : Good adj 5 (mems 4094) := by
  have datum : Data adj (mems 4094) (mems 155648) (mems 2056) (mems 131072) (fun i : V => if i.val=17 then mems 352265 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 4094).erase 5=mems 4062 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (sub.symm ▸ price40)
theorem price42 : Good adj 5 (mems 8070) := by
  have datum : Data adj (mems 8070) (mems 98304) (mems 4102) (mems 98304) (fun i : V => if i.val=15 then mems 204876 else if i.val=16 then mems 426004 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price43 : Good adj 5 (mems 8102) := by
  have datum : Data adj (mems 8102) (mems 24576) (mems 7680) (mems 24576) (fun i : V => if i.val=13 then mems 311825 else if i.val=14 then mems 565824 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 8102).erase 5=mems 8070 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (sub.symm ▸ price42)
theorem price44 : Good adj 5 (mems 12045) := by
  have datum : Data adj (mems 12045) (mems 98304) (mems 8197) (mems 98304) (fun i : V => if i.val=15 then mems 200838 else if i.val=16 then mems 426004 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price45 : Good adj 5 (mems 12109) := by
  have datum : Data adj (mems 12109) (mems 20480) (mems 11776) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 561698 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 12109).erase 6=mems 12045 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price44)
theorem price46 : Good adj 5 (mems 16132) := by
  have datum : Data adj (mems 16132) (mems 65536) (mems 13316) (mems 65536) (fun i : V => if i.val=16 then mems 409752 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price47 : Good adj 5 (mems 20107) := by
  have datum : Data adj (mems 20107) (mems 163840) (mems 18434) (mems 163840) (fun i : V => if i.val=15 then mems 145668 else if i.val=17 then mems 102438 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price48 : Good adj 5 (mems 20123) := by
  have datum : Data adj (mems 20123) (mems 12288) (mems 19968) (mems 12288) (fun i : V => if i.val=12 then mems 174148 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 20123).erase 4=mems 20107 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price47)
theorem price49 : Good adj 5 (mems 24194) := by
  have datum : Data adj (mems 24194) (mems 262144) (mems 21120) (mems 262144) (fun i : V => if i.val=18 then mems 106565 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price50 : Good adj 5 (mems 28169) := by
  have datum : Data adj (mems 28169) (mems 131072) (mems 26632) (mems 131072) (fun i : V => if i.val=17 then mems 102438 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price51 : Good adj 5 (mems 32256) := by
  have datum : Data adj (mems 32256) (mems 16) (mems 19968) (mems 16) (fun i : V => if i.val=4 then mems 66799 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price52 : Good adj 5 (mems 35431) := by
  have datum : Data adj (mems 35431) (mems 147456) (mems 34818) (mems 147456) (fun i : V => if i.val=14 then mems 659714 else if i.val=17 then mems 87170 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price53 : Good adj 5 (mems 35447) := by
  have datum : Data adj (mems 35447) (mems 12288) (mems 35332) (mems 12288) (fun i : V => if i.val=12 then mems 157704 else if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 35447).erase 4=mems 35431 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price52)
theorem price54 : Good adj 5 (mems 39430) := by
  have datum : Data adj (mems 39430) (mems 65536) (mems 36870) (mems 65536) (fun i : V => if i.val=16 then mems 393628 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price55 : Good adj 5 (mems 39462) := by
  have datum : Data adj (mems 39462) (mems 24576) (mems 39424) (mems 24576) (fun i : V => if i.val=13 then mems 279193 else if i.val=14 then mems 534344 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 39462).erase 5=mems 39430 := by decide +kernel
  exact .pivot _ _ _ _ _ 5 datum (by decide +kernel) (sub.symm ▸ price54)
theorem price56 : Good adj 5 (mems 43589) := by
  have datum : Data adj (mems 43589) (mems 524288) (mems 41536) (mems 524288) (fun i : V => if i.val=19 then mems 87170 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price57 : Good adj 5 (mems 47620) := by
  have datum : Data adj (mems 47620) (mems 16) (mems 35332) (mems 16) (fun i : V => if i.val=4 then mems 66799 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price58 : Good adj 5 (mems 51731) := by
  have datum : Data adj (mems 51731) (mems 65536) (mems 49155) (mems 65536) (fun i : V => if i.val=16 then mems 397700 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price59 : Good adj 5 (mems 55810) := by
  have datum : Data adj (mems 55810) (mems 64) (mems 35330) (mems 64) (fun i : V => if i.val=6 then mems 263101 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price60 : Good adj 5 (mems 59905) := by
  have datum : Data adj (mems 59905) (mems 32) (mems 35329) (mems 32) (fun i : V => if i.val=5 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price61 : Good adj 5 (mems 64000) := by
  have datum : Data adj (mems 64000) (mems 16) (mems 51712) (mems 16) (fun i : V => if i.val=4 then mems 66799 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price62 : Good adj 5 (mems 66735) := by
  have datum : Data adj (mems 66735) (mems 40960) (mems 65541) (mems 40960) (fun i : V => if i.val=13 then mems 311825 else if i.val=15 then mems 145668 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price63 : Good adj 5 (mems 66799) := by
  have datum : Data adj (mems 66799) (mems 20480) (mems 66690) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 66799).erase 6=mems 66735 := by decide +kernel
  exact .pivot _ _ _ _ _ 6 datum (by decide +kernel) (sub.symm ▸ price62)
theorem price64 : Good adj 5 (mems 70822) := by
  have datum : Data adj (mems 70822) (mems 8192) (mems 70660) (mems 8192) (fun i : V => if i.val=13 then mems 311825 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price65 : Good adj 5 (mems 74829) := by
  have datum : Data adj (mems 74829) (mems 4096) (mems 74756) (mems 4096) (fun i : V => if i.val=12 then mems 182290 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price66 : Good adj 5 (mems 78852) := by
  have datum : Data adj (mems 78852) (mems 0) (mems 78852) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price67 : Good adj 5 (mems 83083) := by
  have datum : Data adj (mems 83083) (mems 32768) (mems 81923) (mems 32768) (fun i : V => if i.val=15 then mems 145668 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price68 : Good adj 5 (mems 87170) := by
  have datum : Data adj (mems 87170) (mems 16) (mems 17538) (mems 16) (fun i : V => if i.val=4 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price69 : Good adj 5 (mems 91145) := by
  have datum : Data adj (mems 91145) (mems 16) (mems 17417) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price70 : Good adj 5 (mems 98407) := by
  have datum : Data adj (mems 98407) (mems 16384) (mems 98307) (mems 16384) (fun i : V => if i.val=14 then mems 538368 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price71 : Good adj 5 (mems 102438) := by
  have datum : Data adj (mems 102438) (mems 16) (mems 32806) (mems 16) (fun i : V => if i.val=4 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price72 : Good adj 5 (mems 106565) := by
  have datum : Data adj (mems 106565) (mems 16) (mems 32837) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price73 : Good adj 5 (mems 114691) := by
  have datum : Data adj (mems 114691) (mems 0) (mems 114691) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price74 : Good adj 5 (mems 133582) := by
  have datum : Data adj (mems 133582) (mems 49152) (mems 133122) (mems 49152) (fun i : V => if i.val=14 then mems 561698 else if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price75 : Good adj 5 (mems 133598) := by
  have datum : Data adj (mems 133598) (mems 12288) (mems 133380) (mems 12288) (fun i : V => if i.val=12 then mems 59905 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 133598).erase 4=mems 133582 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price74)
theorem price76 : Good adj 5 (mems 137606) := by
  have datum : Data adj (mems 137606) (mems 524288) (mems 135426) (mems 524288) (fun i : V => if i.val=19 then mems 91145 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price77 : Good adj 5 (mems 141644) := by
  have datum : Data adj (mems 141644) (mems 16384) (mems 141320) (mems 16384) (fun i : V => if i.val=14 then mems 561698 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price78 : Good adj 5 (mems 145668) := by
  have datum : Data adj (mems 145668) (mems 1) (mems 10500) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price79 : Good adj 5 (mems 149658) := by
  have datum : Data adj (mems 149658) (mems 8192) (mems 149512) (mems 8192) (fun i : V => if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price80 : Good adj 5 (mems 153730) := by
  have datum : Data adj (mems 153730) (mems 1) (mems 18562) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price81 : Good adj 5 (mems 157704) := by
  have datum : Data adj (mems 157704) (mems 0) (mems 157704) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price82 : Good adj 5 (mems 165974) := by
  have datum : Data adj (mems 165974) (mems 262144) (mems 163860) (mems 262144) (fun i : V => if i.val=18 then mems 78852 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price83 : Good adj 5 (mems 169990) := by
  have datum : Data adj (mems 169990) (mems 1) (mems 34822) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price84 : Good adj 5 (mems 174148) := by
  have datum : Data adj (mems 174148) (mems 32) (mems 34884) (mems 32) (fun i : V => if i.val=5 then mems 20123 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price85 : Good adj 5 (mems 178180) := by
  have datum : Data adj (mems 178180) (mems 1) (mems 43012) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price86 : Good adj 5 (mems 182290) := by
  have datum : Data adj (mems 182290) (mems 32) (mems 34834) (mems 32) (fun i : V => if i.val=5 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price87 : Good adj 5 (mems 186370) := by
  have datum : Data adj (mems 186370) (mems 1) (mems 51202) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price88 : Good adj 5 (mems 194560) := by
  have datum : Data adj (mems 194560) (mems 32) (mems 38912) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price89 : Good adj 5 (mems 196814) := by
  have datum : Data adj (mems 196814) (mems 12288) (mems 196612) (mems 12288) (fun i : V => if i.val=12 then mems 59905 else if i.val=13 then mems 299556 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price90 : Good adj 5 (mems 200838) := by
  have datum : Data adj (mems 200838) (mems 1) (mems 65670) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price91 : Good adj 5 (mems 204876) := by
  have datum : Data adj (mems 204876) (mems 16) (mems 131148) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price92 : Good adj 5 (mems 213130) := by
  have datum : Data adj (mems 213130) (mems 32) (mems 65674) (mems 32) (fun i : V => if i.val=5 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price93 : Good adj 5 (mems 217218) := by
  have datum : Data adj (mems 217218) (mems 1) (mems 82050) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price94 : Good adj 5 (mems 229446) := by
  have datum : Data adj (mems 229446) (mems 256) (mems 131142) (mems 256) (fun i : V => if i.val=8 then mems 20123 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price95 : Good adj 5 (mems 233478) := by
  have datum : Data adj (mems 233478) (mems 1) (mems 98310) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price96 : Good adj 5 (mems 237636) := by
  have datum : Data adj (mems 237636) (mems 16) (mems 163908) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price97 : Good adj 5 (mems 263085) := by
  have datum : Data adj (mems 263085) (mems 49152) (mems 262657) (mems 49152) (fun i : V => if i.val=14 then mems 565824 else if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price98 : Good adj 5 (mems 263101) := by
  have datum : Data adj (mems 263101) (mems 12288) (mems 262916) (mems 12288) (fun i : V => if i.val=12 then mems 174148 else if i.val=13 then mems 55810 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 263101).erase 4=mems 263085 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price97)
theorem price99 : Good adj 5 (mems 267172) := by
  have datum : Data adj (mems 267172) (mems 16384) (mems 266880) (mems 16384) (fun i : V => if i.val=14 then mems 565824 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price100 : Good adj 5 (mems 271117) := by
  have datum : Data adj (mems 271117) (mems 20480) (mems 270848) (mems 20480) (fun i : V => if i.val=12 then mems 182290 else if i.val=14 then mems 561698 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price101 : Good adj 5 (mems 275204) := by
  have datum : Data adj (mems 275204) (mems 16) (mems 262916) (mems 16) (fun i : V => if i.val=4 then mems 66799 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price102 : Good adj 5 (mems 279193) := by
  have datum : Data adj (mems 279193) (mems 4096) (mems 279168) (mems 4096) (fun i : V => if i.val=12 then mems 174148 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price103 : Good adj 5 (mems 283264) := by
  have datum : Data adj (mems 283264) (mems 0) (mems 283264) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price104 : Good adj 5 (mems 287241) := by
  have datum : Data adj (mems 287241) (mems 32) (mems 262665) (mems 32) (fun i : V => if i.val=5 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price105 : Good adj 5 (mems 295477) := by
  have datum : Data adj (mems 295477) (mems 131072) (mems 294932) (mems 131072) (fun i : V => if i.val=17 then mems 78852 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price106 : Good adj 5 (mems 299556) := by
  have datum : Data adj (mems 299556) (mems 64) (mems 33316) (mems 64) (fun i : V => if i.val=6 then mems 20123 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price107 : Good adj 5 (mems 303621) := by
  have datum : Data adj (mems 303621) (mems 128) (mems 262661) (mems 128) (fun i : V => if i.val=7 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price108 : Good adj 5 (mems 307716) := by
  have datum : Data adj (mems 307716) (mems 16) (mems 295428) (mems 16) (fun i : V => if i.val=4 then mems 66799 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price109 : Good adj 5 (mems 311825) := by
  have datum : Data adj (mems 311825) (mems 64) (mems 33297) (mems 64) (fun i : V => if i.val=6 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price110 : Good adj 5 (mems 320001) := by
  have datum : Data adj (mems 320001) (mems 32) (mems 295425) (mems 32) (fun i : V => if i.val=5 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price111 : Good adj 5 (mems 327853) := by
  have datum : Data adj (mems 327853) (mems 524288) (mems 327720) (mems 524288) (fun i : V => if i.val=19 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price112 : Good adj 5 (mems 331940) := by
  have datum : Data adj (mems 331940) (mems 16) (mems 262308) (mems 16) (fun i : V => if i.val=4 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price113 : Good adj 5 (mems 335885) := by
  have datum : Data adj (mems 335885) (mems 16) (mems 262157) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price114 : Good adj 5 (mems 344201) := by
  have datum : Data adj (mems 344201) (mems 64) (mems 65673) (mems 64) (fun i : V => if i.val=6 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price115 : Good adj 5 (mems 352265) := by
  have datum : Data adj (mems 352265) (mems 16) (mems 278537) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price116 : Good adj 5 (mems 360485) := by
  have datum : Data adj (mems 360485) (mems 256) (mems 262181) (mems 256) (fun i : V => if i.val=8 then mems 20123 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price117 : Good adj 5 (mems 364580) := by
  have datum : Data adj (mems 364580) (mems 16) (mems 294948) (mems 16) (fun i : V => if i.val=4 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price118 : Good adj 5 (mems 368645) := by
  have datum : Data adj (mems 368645) (mems 16) (mems 294917) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price119 : Good adj 5 (mems 385025) := by
  have datum : Data adj (mems 385025) (mems 256) (mems 270337) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price120 : Good adj 5 (mems 393628) := by
  have datum : Data adj (mems 393628) (mems 32768) (mems 393236) (mems 32768) (fun i : V => if i.val=15 then mems 32256 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price121 : Good adj 5 (mems 397700) := by
  have datum : Data adj (mems 397700) (mems 1) (mems 262532) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price122 : Good adj 5 (mems 401676) := by
  have datum : Data adj (mems 401676) (mems 32) (mems 262412) (mems 32) (fun i : V => if i.val=5 then mems 20123 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price123 : Good adj 5 (mems 405764) := by
  have datum : Data adj (mems 405764) (mems 1) (mems 270596) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price124 : Good adj 5 (mems 409752) := by
  have datum : Data adj (mems 409752) (mems 32) (mems 262296) (mems 32) (fun i : V => if i.val=5 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price125 : Good adj 5 (mems 426004) := by
  have datum : Data adj (mems 426004) (mems 0) (mems 426004) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price126 : Good adj 5 (mems 458892) := by
  have datum : Data adj (mems 458892) (mems 1024) (mems 65676) (mems 1024) (fun i : V => if i.val=10 then mems 35447 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price127 : Good adj 5 (mems 462980) := by
  have datum : Data adj (mems 462980) (mems 1) (mems 327812) (mems 1) (fun i : V => if i.val=0 then mems 526202 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price128 : Good adj 5 (mems 466956) := by
  have datum : Data adj (mems 466956) (mems 16) (mems 393228) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price129 : Good adj 5 (mems 475272) := by
  have datum : Data adj (mems 475272) (mems 32) (mems 327816) (mems 32) (fun i : V => if i.val=5 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price130 : Good adj 5 (mems 479360) := by
  have datum : Data adj (mems 479360) (mems 64) (mems 196736) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price131 : Good adj 5 (mems 503812) := by
  have datum : Data adj (mems 503812) (mems 1040) (mems 4) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price132 : Good adj 5 (mems 526186) := by
  have datum : Data adj (mems 526186) (mems 49152) (mems 524802) (mems 49152) (fun i : V => if i.val=14 then mems 47620 else if i.val=15 then mems 153730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price133 : Good adj 5 (mems 526202) := by
  have datum : Data adj (mems 526202) (mems 12288) (mems 526080) (mems 12288) (fun i : V => if i.val=12 then mems 59905 else if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 526202).erase 4=mems 526186 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price132)
theorem price134 : Good adj 5 (mems 530210) := by
  have datum : Data adj (mems 530210) (mems 131072) (mems 528642) (mems 131072) (fun i : V => if i.val=17 then mems 106565 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price135 : Good adj 5 (mems 534344) := by
  have datum : Data adj (mems 534344) (mems 32768) (mems 533056) (mems 32768) (fun i : V => if i.val=15 then mems 153730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price136 : Good adj 5 (mems 538368) := by
  have datum : Data adj (mems 538368) (mems 1) (mems 9984) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price137 : Good adj 5 (mems 542218) := by
  have datum : Data adj (mems 542218) (mems 32768) (mems 541186) (mems 32768) (fun i : V => if i.val=15 then mems 137606 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price138 : Good adj 5 (mems 542234) := by
  have datum : Data adj (mems 542234) (mems 12288) (mems 542208) (mems 12288) (fun i : V => if i.val=12 then mems 43589 else if i.val=13 then mems 267172 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 542234).erase 4=mems 542218 := by decide +kernel
  exact .pivot _ _ _ _ _ 4 datum (by decide +kernel) (sub.symm ▸ price137)
theorem price139 : Good adj 5 (mems 546306) := by
  have datum : Data adj (mems 546306) (mems 1) (mems 17922) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price140 : Good adj 5 (mems 550408) := by
  have datum : Data adj (mems 550408) (mems 32) (mems 525832) (mems 32) (fun i : V => if i.val=5 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price141 : Good adj 5 (mems 554496) := by
  have datum : Data adj (mems 554496) (mems 1) (mems 26112) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price142 : Good adj 5 (mems 557682) := by
  have datum : Data adj (mems 557682) (mems 8192) (mems 557632) (mems 8192) (fun i : V => if i.val=13 then mems 283264 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price143 : Good adj 5 (mems 561698) := by
  have datum : Data adj (mems 561698) (mems 1) (mems 33314) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price144 : Good adj 5 (mems 565824) := by
  have datum : Data adj (mems 565824) (mems 0) (mems 565824) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price145 : Good adj 5 (mems 573970) := by
  have datum : Data adj (mems 573970) (mems 128) (mems 16914) (mems 128) (fun i : V => if i.val=7 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price146 : Good adj 5 (mems 578050) := by
  have datum : Data adj (mems 578050) (mems 1) (mems 49666) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price147 : Good adj 5 (mems 590954) := by
  have datum : Data adj (mems 590954) (mems 262144) (mems 589864) (mems 262144) (fun i : V => if i.val=18 then mems 47620 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price148 : Good adj 5 (mems 594978) := by
  have datum : Data adj (mems 594978) (mems 1) (mems 66594) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price149 : Good adj 5 (mems 599112) := by
  have datum : Data adj (mems 599112) (mems 16) (mems 525384) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price150 : Good adj 5 (mems 607242) := by
  have datum : Data adj (mems 607242) (mems 256) (mems 525322) (mems 256) (fun i : V => if i.val=8 then mems 35447 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price151 : Good adj 5 (mems 611330) := by
  have datum : Data adj (mems 611330) (mems 1) (mems 82946) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price152 : Good adj 5 (mems 615432) := by
  have datum : Data adj (mems 615432) (mems 16) (mems 541704) (mems 16) (fun i : V => if i.val=4 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price153 : Good adj 5 (mems 619520) := by
  have datum : Data adj (mems 619520) (mems 16) (mems 541696) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price154 : Good adj 5 (mems 622690) := by
  have datum : Data adj (mems 622690) (mems 128) (mems 65634) (mems 128) (fun i : V => if i.val=7 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price155 : Good adj 5 (mems 626722) := by
  have datum : Data adj (mems 626722) (mems 1) (mems 98338) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price156 : Good adj 5 (mems 655706) := by
  have datum : Data adj (mems 655706) (mems 4096) (mems 655618) (mems 4096) (fun i : V => if i.val=12 then mems 59905 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price157 : Good adj 5 (mems 659714) := by
  have datum : Data adj (mems 659714) (mems 0) (mems 659714) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price158 : Good adj 5 (mems 663880) := by
  have datum : Data adj (mems 663880) (mems 1) (mems 8520) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price159 : Good adj 5 (mems 671770) := by
  have datum : Data adj (mems 671770) (mems 1) (mems 16410) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price160 : Good adj 5 (mems 688210) := by
  have datum : Data adj (mems 688210) (mems 1) (mems 32850) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price161 : Good adj 5 (mems 704530) := by
  have datum : Data adj (mems 704530) (mems 1) (mems 49170) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price162 : Good adj 5 (mems 720970) := by
  have datum : Data adj (mems 720970) (mems 1) (mems 65610) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price163 : Good adj 5 (mems 729160) := by
  have datum : Data adj (mems 729160) (mems 1) (mems 73800) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price164 : Good adj 5 (mems 737290) := by
  have datum : Data adj (mems 737290) (mems 1) (mems 81930) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price165 : Good adj 5 (mems 753730) := by
  have datum : Data adj (mems 753730) (mems 1) (mems 98370) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price166 : Good adj 5 (mems 761920) := by
  have datum : Data adj (mems 761920) (mems 128) (mems 196672) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price167 : Good adj 5 (mems 774146) := by
  have datum : Data adj (mems 774146) (mems 257) (mems 2) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price168 : Good adj 5 (mems 787256) := by
  have datum : Data adj (mems 787256) (mems 65536) (mems 786472) (mems 65536) (fun i : V => if i.val=16 then mems 153730 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price169 : Good adj 5 (mems 791328) := by
  have datum : Data adj (mems 791328) (mems 1) (mems 262944) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price170 : Good adj 5 (mems 795400) := by
  have datum : Data adj (mems 795400) (mems 128) (mems 262920) (mems 128) (fun i : V => if i.val=7 then mems 35447 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price171 : Good adj 5 (mems 799488) := by
  have datum : Data adj (mems 799488) (mems 1) (mems 271104) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price172 : Good adj 5 (mems 803352) := by
  have datum : Data adj (mems 803352) (mems 64) (mems 524824) (mems 64) (fun i : V => if i.val=6 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price173 : Good adj 5 (mems 811528) := by
  have datum : Data adj (mems 811528) (mems 32) (mems 786952) (mems 32) (fun i : V => if i.val=5 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price174 : Good adj 5 (mems 819760) := by
  have datum : Data adj (mems 819760) (mems 128) (mems 262704) (mems 128) (fun i : V => if i.val=7 then mems 12109 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price175 : Good adj 5 (mems 823840) := by
  have datum : Data adj (mems 823840) (mems 1) (mems 295456) (mems 1) (fun i : V => if i.val=0 then mems 133598 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price176 : Good adj 5 (mems 836112) := by
  have datum : Data adj (mems 836112) (mems 64) (mems 557584) (mems 64) (fun i : V => if i.val=6 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price177 : Good adj 5 (mems 848384) := by
  have datum : Data adj (mems 848384) (mems 192) (mems 512) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price178 : Good adj 5 (mems 852008) := by
  have datum : Data adj (mems 852008) (mems 0) (mems 852008) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price179 : Good adj 5 (mems 888864) := by
  have datum : Data adj (mems 888864) (mems 2048) (mems 36896) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price180 : Good adj 5 (mems 917784) := by
  have datum : Data adj (mems 917784) (mems 1) (mems 262424) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price181 : Good adj 5 (mems 925960) := by
  have datum : Data adj (mems 925960) (mems 1) (mems 270600) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price182 : Good adj 5 (mems 930048) := by
  have datum : Data adj (mems 930048) (mems 1) (mems 270592) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price183 : Good adj 5 (mems 933912) := by
  have datum : Data adj (mems 933912) (mems 1) (mems 278552) (mems 1) (fun i : V => if i.val=0 then mems 8102 else ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price184 : Good adj 5 (mems 966672) := by
  have datum : Data adj (mems 966672) (mems 1024) (mems 540688) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price185 : Good adj 5 (mems 1007624) := by
  have datum : Data adj (mems 1007624) (mems 2080) (mems 8) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price186 : Good adj 5 (mems 1032192) := by
  have datum : Data adj (mems 1032192) (mems 256) (mems 917504) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  exact .done _ _ _ _ _ datum (by decide +kernel)
theorem price187 : Good adj 5 (mems 1040384) := by
  have datum : Data adj (mems 1040384) (mems 160) (mems 327680) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 1040384).erase 13=mems 1032192 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 datum (by decide +kernel) (sub.symm ▸ price186)
theorem price188 : Good adj 5 (mems 1044480) := by
  have datum : Data adj (mems 1044480) (mems 81) (mems 32768) (mems 0) (fun i : V => ∅) := by
    exact dataBit_ok (by decide +kernel)
  have sub : (mems 1044480).erase 12=mems 1040384 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 datum (by decide +kernel) (sub.symm ▸ price187)
theorem otherRoot (i : Fin 136) : rootMasks[i.val]! ≠ 4095 → Good adj 5 (zone i) := by
  fin_cases i
  · intro ne; exact False.elim (ne rfl)
  · intro _; exact price43
  · intro _; exact price45
  · intro _; exact price46
  · intro _; exact price48
  · intro _; exact price49
  · intro _; exact price50
  · intro _; exact price51
  · intro _; exact price53
  · intro _; exact price55
  · intro _; exact price56
  · intro _; exact price57
  · intro _; exact price58
  · intro _; exact price59
  · intro _; exact price60
  · intro _; exact price61
  · intro _; exact price63
  · intro _; exact price64
  · intro _; exact price65
  · intro _; exact price66
  · intro _; exact price67
  · intro _; exact price68
  · intro _; exact price69
  · intro _; exact price70
  · intro _; exact price71
  · intro _; exact price72
  · intro _; exact price73
  · intro _; exact price75
  · intro _; exact price76
  · intro _; exact price77
  · intro _; exact price78
  · intro _; exact price79
  · intro _; exact price80
  · intro _; exact price81
  · intro _; exact price82
  · intro _; exact price83
  · intro _; exact price84
  · intro _; exact price85
  · intro _; exact price86
  · intro _; exact price87
  · intro _; exact price88
  · intro _; exact price89
  · intro _; exact price90
  · intro _; exact price91
  · intro _; exact price92
  · intro _; exact price93
  · intro _; exact price94
  · intro _; exact price95
  · intro _; exact price96
  · intro _; exact price98
  · intro _; exact price99
  · intro _; exact price100
  · intro _; exact price101
  · intro _; exact price102
  · intro _; exact price103
  · intro _; exact price104
  · intro _; exact price105
  · intro _; exact price106
  · intro _; exact price107
  · intro _; exact price108
  · intro _; exact price109
  · intro _; exact price110
  · intro _; exact price111
  · intro _; exact price112
  · intro _; exact price113
  · intro _; exact price114
  · intro _; exact price115
  · intro _; exact price116
  · intro _; exact price117
  · intro _; exact price118
  · intro _; exact price119
  · intro _; exact price120
  · intro _; exact price121
  · intro _; exact price122
  · intro _; exact price123
  · intro _; exact price124
  · intro _; exact price125
  · intro _; exact price126
  · intro _; exact price127
  · intro _; exact price128
  · intro _; exact price129
  · intro _; exact price130
  · intro _; exact price131
  · intro _; exact price133
  · intro _; exact price134
  · intro _; exact price135
  · intro _; exact price136
  · intro _; exact price138
  · intro _; exact price139
  · intro _; exact price140
  · intro _; exact price141
  · intro _; exact price142
  · intro _; exact price143
  · intro _; exact price144
  · intro _; exact price145
  · intro _; exact price146
  · intro _; exact price147
  · intro _; exact price148
  · intro _; exact price149
  · intro _; exact price150
  · intro _; exact price151
  · intro _; exact price152
  · intro _; exact price153
  · intro _; exact price154
  · intro _; exact price155
  · intro _; exact price156
  · intro _; exact price157
  · intro _; exact price158
  · intro _; exact price159
  · intro _; exact price160
  · intro _; exact price161
  · intro _; exact price162
  · intro _; exact price163
  · intro _; exact price164
  · intro _; exact price165
  · intro _; exact price166
  · intro _; exact price167
  · intro _; exact price168
  · intro _; exact price169
  · intro _; exact price170
  · intro _; exact price171
  · intro _; exact price172
  · intro _; exact price173
  · intro _; exact price174
  · intro _; exact price175
  · intro _; exact price176
  · intro _; exact price177
  · intro _; exact price178
  · intro _; exact price179
  · intro _; exact price180
  · intro _; exact price181
  · intro _; exact price182
  · intro _; exact price183
  · intro _; exact price184
  · intro _; exact price185
  · intro _; exact price188
theorem shrink (v : V) : v∈mems 4095 → Good adj 5 ((mems 4095).erase v) := by
  fin_cases v
  · intro _; have eq : (mems 4095).erase 0=mems 4094 := by decide +kernel
    exact eq.symm ▸ price41
  · intro _; have eq : (mems 4095).erase 1=mems 4093 := by decide +kernel
    exact eq.symm ▸ price37
  · intro _; have eq : (mems 4095).erase 2=mems 4091 := by decide +kernel
    exact eq.symm ▸ price33
  · intro _; have eq : (mems 4095).erase 3=mems 4087 := by decide +kernel
    exact eq.symm ▸ price29
  · intro _; have eq : (mems 4095).erase 4=mems 4079 := by decide +kernel
    exact eq.symm ▸ price25
  · intro _; have eq : (mems 4095).erase 5=mems 4063 := by decide +kernel
    exact eq.symm ▸ price24
  · intro _; have eq : (mems 4095).erase 6=mems 4031 := by decide +kernel
    exact eq.symm ▸ price20
  · intro _; have eq : (mems 4095).erase 7=mems 3967 := by decide +kernel
    exact eq.symm ▸ price19
  · intro _; have eq : (mems 4095).erase 8=mems 3839 := by decide +kernel
    exact eq.symm ▸ price15
  · intro _; have eq : (mems 4095).erase 9=mems 3583 := by decide +kernel
    exact eq.symm ▸ price11
  · intro _; have eq : (mems 4095).erase 10=mems 3071 := by decide +kernel
    exact eq.symm ▸ price7
  · intro _; have eq : (mems 4095).erase 11=mems 2047 := by decide +kernel
    exact eq.symm ▸ price3
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
  · exact fun h=>False.elim ((by decide +kernel : ¬ _ ) h)
theorem allLeft {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D)
    (zero : Bzero 20 D=0) (equal : ineligSet 20 D=mems 4095) : 37 ≤ D.length := by
  have dataOK : Data adj (mems 4095) (mems 503808) (mems 4) ∅ (fun _=>∅) := by
    exact dataBit_ok (by decide +kernel)
  have c := charge graph live sem (show ineligSet 20 D ⊆ mems 4095 from by rw [equal]) dataOK
  have p := maskZero graph live sem zero (mems 503808) (mems 503808) (mems 4095)
    (by decide +kernel) (Finset.Subset.refl _) (by rw [equal])
  have num : 37+(mems 4).card+2*(mems 503808).card ≤ 39+(masks adj (mems 503808) (mems 4095)).card := by decide +kernel
  simp only [Finset.card_empty,Nat.add_zero] at c
  omega

theorem physical34 {D : Dag} (live : StrictLive 20 D) (sem : sem_Comp 20 adj D) :
    34 ≤ D.length := by
  classical
  by_contra! small
  have base := physical live sem
  have zero : Bzero 20 D=0 := by omega
  let I := ineligSet 20 D
  have stable : ∀ u∈I,∀ v∈I,¬adj u v := by
    intro u hu v hv h
    rcases sem_elig_cover graph live sem h with a|a
    · exact sem_mem_inelig.mp hu a
    · exact sem_mem_inelig.mp hv a
  let i := pick (code I)
  have inc : I ⊆ zone i := fun v hv=>cover _ _ (legal_mem stable hv)
  by_cases special : rootMasks[i.val]! = 4095
  · change I ⊆ mems (rootMasks[i.val]!) at inc
    rw [special] at inc
    by_cases eq : I=mems 4095
    · have p := allLeft live sem zero eq
      omega
    · obtain ⟨v,vm,missing⟩ : ∃v∈mems 4095,v∉I := by
        by_contra! all
        exact eq (Finset.Subset.antisymm inc all)
      have subset : I ⊆ (mems 4095).erase v := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun e=>missing (e ▸ ha),inc ha⟩
      have q := panelBound graph live sem subset (shrink v vm)
      omega
  · have q := panelBound graph live sem inc (otherRoot i special)
    omega
end Minor20
end PEqualNP.Outside.L_meta_9792.GeneralPanel
