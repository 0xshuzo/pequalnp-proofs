import PEqualNP.Defs

namespace PencilAction9341
open Finset
variable {U H : Type} [DecidableEq U] [DecidableEq H]

def HasBank (one zero : U → U → Prop) (label : H → Finset U)
    (budget : Nat) (roots : Finset H) : Prop :=
  ∃ bank : Finset (Finset U), bank.card ≤ budget ∧
    (∀ tile ∈ bank, ∀ u ∈ tile, ∀ v ∈ tile, ¬one u v) ∧
    (∀ u v, zero u v → ∃ tile ∈ bank, u ∈ tile ∧ v ∈ tile) ∧
    ∀ i ∈ roots, label i ∈ bank

theorem move (one zero : U → U → Prop) (label : H → Finset U)
    (perm : U → U) (onto : Function.Surjective perm)
    (acts : H → H)
    (oneBack : ∀ u v, one (perm u) (perm v) → one u v)
    (zeroBack : ∀ u v, zero (perm u) (perm v) → zero u v)
    (labels : ∀ i, label (acts i) = (label i).image perm)
    {n : Nat} {R : Finset H} (ok : HasBank one zero label n R) :
    HasBank one zero label n (R.image acts) := by
  classical
  obtain ⟨bank,card,valid,cover,anchored⟩ := ok
  let act : Finset U → Finset U := fun tile => tile.image perm
  refine ⟨bank.image act, Finset.card_image_le.trans card, ?_, ?_, ?_⟩
  · intro tile mem u hu v hv bad
    obtain ⟨src,hs,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact valid _ hs _ ha _ hb (oneBack _ _ bad)
  · intro u v good
    obtain ⟨a,rfl⟩ := onto u
    obtain ⟨b,rfl⟩ := onto v
    obtain ⟨tile,ht,ha,hb⟩ := cover a b (zeroBack a b good)
    exact ⟨act tile, Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ hb⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [labels]
    exact Finset.mem_image_of_mem act (anchored _ hj)

theorem descent (P : Nat → Prop) (next : Nat → Nat) (base : ¬P 0)
    (lower : ∀ i, 0 < i → next i < i)
    (step : ∀ i, 0 < i → P i → P (next i)) : ∀ i, ¬P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hz : i = 0
    · subst i
      exact base hi
    · exact ih (next i) (lower i (by omega)) (step i (by omega) hi)
end PencilAction9341

namespace PencilGeom9341
open Finset PencilAction9341
abbrev G := Fin 5
abbrev U := Fin 42
abbrev O := Fin 168
def word (a : Array Nat) (bits i : Nat) := (a[i/16]! >>> (bits*(i%16))) % 2^bits
def pTable : Array Nat := #[0x483c438d0d33101804541c2,0x8a96288576a695b70548928b,0x9669e8a555998de7e7764815,0x165d865a6dc75e7e08628e4,0x1461c824a2cc34e3d04524d4,0xd021434709348f1400420c4,0x85ca278d668c2ce049446284,0x9969a07d576589b7985e4669,0x7225586d79286638216a59e9,0x1904d448f30524b34045d7de,0x6687239daa5604328220e107,0x4c03db5d89a45607627e57a1,0xd129010c20e2c93455021d2,0x46]
def invTable : Array Nat := #[0x34b28741148e04550c2403c4,0x9668d5599a1d6a98022130c6,0x9669e8a5579c9185e29df6e1,0x165d865a6dc75e7e08628e4,0x1461c824a2cc34e3d04524d4,0x4cd40918e04c2c54400420c4,0x8957607d69881033ca0921d4,0xa5671962991e5e36e89e195a,0x5607245db6276658a16a3a26,0x1874d251134524e3003de7dd,0x6687239daa5608a0c110b210,0x4c03db5d89a45607627e57a1,0xd129010c20e2c93455021d2,0x46]
def oTable : Array Nat := #[0x76d1491593489868a386037a28c0a6e,0x1c9c246c81662b65125488a3615f8f0c,0x550b008d921511875d365a8421792e26,0x6b227e7a672c28271b7d319d1d681735,0x301f19095c5e0d069f2329632f82189e,0x3c9b4771705373a7433e9aa610576a7f,0x95974940453f7298514b509694445299,0x5832628b0802908e3ba53a4d934a7675,0xf33a4851a7b69a02a647c5b04a1160e,0x3974427725830113801e202d78055603,0x4e8c6f08390e5478483d4f466f4c4e41,0x77744f20736432765802a733a18e4d04,0x63285553505134149b459a8a523c8d79,0x2b3536210c116e2c5e6d613037606826,0x4c421e3d8b464148857c441a93820338,0xa35b2501241b22231507094799978840,0x928f911227622d2a692fa49f5690a00f,0x171084161380837b05312e6b6c6a5f29,0x89943f75713aa272a57ea63e709c1800,0x4a9596863b67655a660a1906431c8749,0xd7d7f5d57810b595c9d9e7a1f1d4b98,0x6e9a0046a23e0e600f3f856f8a7358a6,0x188219a520784a9e338c37a78da45332,0xa304544445550512a1398830252f4f76,0x985d14628971424d2923489f63933552,0x400c5b2c7e7f671e923677907215088b,0x2a511d9c7c499d971c644ca06a809b61,0x24100126271a79213b063a5e13684e31,0x867087110259744709845c506c669681,0x563c995f286b9583757a228e34915a03,0x697d659441172d1f380a0b43166d8f07,0x5c2c1c14270b0c002e0d4b1b7b573d2b,0x137d3b032b5825063f8d0d1e057f0940,0x47e353d5e577811101b3a0201791955,0xa548205645874f305a80171f2d43676a,0x69510e9c164b841a32712e5b260a8983,0x2912185474a18e41389b61947b653921,0x22937a3c634782769e284a07882f5934,0x996d5f91704486a352759f956b238f4d,0xf9d497c316842241d152a50815d0836,0x4e966c906646a49862923372976f8564,0xa7a63753a2738a9a606e3e8c8b77a04c,0x5a30a636551952354937723345876d00,0x399b3e8c3c4d0a266fa53f8da7681170,0x9c63a1898aa266215418619a4e94288e,0x151d991b44861f78060c0879047e600e,0x8b231a95939607419746033b85984840,0x57915da36a0f9d925f560b277c098288,0x1781019ea05b9f1290297a8f2ea42531,0x713273537565343880847b837d057f10,0x6420141c4f2b2c50023a437674516e77,0x696c592f1e243d42474a4c224b585e67,0x130d16625c2a2d6b]
def tileTable : Array Nat := #[0x690820212c5e0402081e80402f01e804710600608ea8013015640b0424050c99480c01291af0200040f40e20c00c11d5002602ac84a40600948d781000207aaa004805590bc0800103dd5002002ac9aa00400559,0xa004d055902c1090143244208d04b105480c4129188301c04701b484101096261409041a27c0804103d00805e03d008a04980d1212888c031114e20c00c11c5002682ac81608480a192290188252310603808e03,0x60a220a0c461046825882a40620948c0930a02420d0603888e03118288228314460a088a0e90822212c4c28120834491a4202084be0402881e80402f01e8045024c068908848b01920551118062229c418018238,0x4841190962130a04420d1850249068923484041096c0805903d011608440a194d5001002ac805e03d008603880e03068126034484424580c902a888c031114e20c00c11c189480301294009a8ab2018212228648,0x444609888a310602608e0c4a401809490469058821801351564010189452301c109114324305110506220823492c411203124a4604985012106922c10481430c07111c06031290460258c14411418a2305044506,0x930a22420c460a288a0c0848b2192064208c84b109850221068828126834480a22320c444690828212c8100ba07a022c108814320bc0820103e6a80080156402f01e804301c4070182409309a2422122c064814,0x89480b0129009aa0b2005823482c4108026a8ac8010026aaac80203128a460282122a864820a222a0c441046925882240624948c0031292460264c2809083491608240a18603888e0301894823012860a228a0c4,0x20c07411c04d21050425802017c0f40058213028640710640608c9480d0129117810402078d5003002ac805e03d008203882e03048126134484024582c902809aa032005622304c445008d2131042620c06c11c0,0x625248c048985032106822c10c814309aa0120055301c4470180c4a41180943051145062049851121062305144506088c151114123484441094424590c90221046c25880c2813083441409341a2405111906222,0x11a426208484180f82380038836030444a4078094804d5059002811a436208401354564008013555640001894d23010126154484104245d0c900144474188805e0450081c823492c41020312ca460091609240a1,0xbc0fa010005e05d008101c41f018200930ba242002f0268040c48b0592050135406400a84460b888a0]
def rows : Array Nat := #[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]

def point (g : G) (a : U) : U := ((word pTable 6 (g.val*42+a.val)) : U)
def invp (g : G) (a : U) : U := ((word invTable 6 (g.val*42+a.val)) : U)
def oval (g : G) (a : O) : O := ((word oTable 8 (g.val*168+a.val)) : O)
def tileBit (h : O) (a : U) := (word tileTable 42 h.val).testBit a.val
def label (h : O) : Finset U := univ.filter (tileBit h · = true)
def color (a b : U) : Nat :=
  if a.val < 21 then
    if b.val < 21 then 2 else if rows[a.val]!.testBit (b.val-21) then 1 else 0
  else if b.val < 21 then if rows[b.val]!.testBit (a.val-21) then 1 else 0 else 2
def one (a b : U) := color a b = 1
def zero (a b : U) := color a b = 0

end PencilGeom9341
namespace PhysicalPencil9341
open Finset PencilGeom9341 PencilAction9341
abbrev V := Fin 21
abbrev Box := Finset V × Finset V
def r (a : V) : U := ⟨a.val,by have h:=a.isLt; omega⟩
def c (a : V) : U := ⟨a.val+21,by have h:=a.isLt; omega⟩
def official (a b : V) := ([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List Nat).getD a.val 0 |>.testBit b.val
def enc (b : Box) := b.1.image r ∪ b.2.image c
def readTile (s : Finset U) : Box :=
  (univ.filter (fun a => r a ∈ s),univ.filter (fun b => c b ∈ s))
theorem disjointRC (a b : V) : r a ≠ c b := by
  intro h
  have v := congrArg Fin.val h
  change a.val=b.val+21 at v
  have k:=a.isLt
  omega
theorem rinj : Function.Injective r := fun _ _ h => Fin.ext (congrArg Fin.val h)
theorem cinj : Function.Injective c := by
  intro a b h
  have v:=congrArg Fin.val h
  change a.val+21=b.val+21 at v
  exact Fin.ext (by omega)
theorem rEnc (t : Box) (a : V) : r a ∈ enc t ↔ a ∈ t.1 := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hr|hc
    · obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hr
      exact rinj eq ▸ hb
    · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hc
      exact (disjointRC a b eq.symm).elim
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem r h)
theorem cEnc (t : Box) (a : V) : c a ∈ enc t ↔ a ∈ t.2 := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hr|hc
    · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hr
      exact (disjointRC b a eq).elim
    · obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hc
      exact cinj eq ▸ hb
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem c h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem splits : ∀ u : U, ∃ a : V, u=r a ∨ u=c a := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem colors : ∀ a b : V,
    color (r a) (r b) = 2 ∧ color (c a) (c b) = 2 ∧
    color (r a) (c b) = (if official a b then 1 else 0) ∧
    color (c b) (r a) = (if official a b then 1 else 0) := by decide +kernel

theorem encodeDecode (s : Finset U) : enc (readTile s) = s := by
  ext u
  obtain ⟨a,h|h⟩ := splits u
  · rw [h,rEnc]; simp [readTile]
  · rw [h,cEnc]; simp [readTile]

def legal (b : Box) := ∀ i ∈ b.1, ∀ j ∈ b.2, official i j = false
def complete (T : Finset Box) := ∀ i j, official i j = false →
    ∃ b ∈ T, i ∈ b.1 ∧ j ∈ b.2
def possible (n : Nat) (R : Finset O) := ∃ T : Finset Box, T.card ≤ n ∧
    (∀ b ∈ T, legal b) ∧ complete T ∧ ∀ h ∈ R, readTile (label h) ∈ T

theorem fromBank {n R} (ok : HasBank one zero label n R) : possible n R := by
  obtain ⟨T,small,good,cover,anchors⟩ := ok
  refine ⟨T.image readTile,Finset.card_image_le.trans small,?_,?_,?_⟩
  · rintro b hb i hi j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    have neg := good s hs (r i) (Finset.mem_filter.mp hi).2 (c j) (Finset.mem_filter.mp hj).2
    cases e : official i j
    · rfl
    · exact (neg (by simpa [one,e] using (colors i j).2.2.1)).elim
  · intro i j e
    obtain ⟨s,hs,ri,cj⟩ := cover (r i) (c j) (by simpa [zero,e] using (colors i j).2.2.1)
    exact ⟨readTile s,Finset.mem_image_of_mem _ hs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ri⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cj⟩⟩
  · intro i hi
    exact Finset.mem_image_of_mem _ (anchors i hi)

theorem toBank {n R} (ok : possible n R) : HasBank one zero label n R := by
  obtain ⟨T,small,good,cover,anchors⟩ := ok
  refine ⟨T.image enc,Finset.card_image_le.trans small,?_,?_,?_⟩
  · rintro s hs u hu v hv bad
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a,h|h⟩ := splits u <;> obtain ⟨j,k|k⟩ := splits v <;> subst u <;> subst v
    · exact (by have h := (colors a j).1; unfold one at bad; omega : False)
    · have e := good b hb a ((rEnc b a).mp hu) j ((cEnc b j).mp hv)
      have n := (colors a j).2.2.1
      simp [e] at n
      unfold one at bad
      omega
    · have e := good b hb j ((rEnc b j).mp hv) a ((cEnc b a).mp hu)
      have n := (colors j a).2.2.2
      simp [e] at n
      unfold one at bad
      omega
    · exact (by have h := (colors a j).2.1; unfold one at bad; omega : False)
  · intro u v hz
    unfold zero at hz
    obtain ⟨a,h|h⟩ := splits u <;> obtain ⟨j,k|k⟩ := splits v <;> subst u <;> subst v
    · have h:=(colors a j).1; omega
    · have e : official a j=false := by
        cases b : official a j
        · rfl
        · have h:=(colors a j).2.2.1; simp [b] at h; omega
      obtain ⟨t,ht,ha,hj⟩ := cover _ _ e
      exact ⟨enc t, Finset.mem_image_of_mem _ ht,(rEnc _ _).mpr ha,(cEnc _ _).mpr hj⟩
    · have e : official j a=false := by
        cases b : official j a
        · rfl
        · have h:=(colors j a).2.2.2; simp [b] at h; omega
      obtain ⟨t,ht,hj,ha⟩ := cover _ _ e
      exact ⟨enc t, Finset.mem_image_of_mem _ ht,(cEnc _ _).mpr ha,(rEnc _ _).mpr hj⟩
    · have h:=(colors a j).2.1; omega
  · intro i hi
    have h := Finset.mem_image_of_mem enc (anchors i hi)
    rwa [encodeDecode] at h
end PhysicalPencil9341
namespace PencilTerminal9341
open Finset
variable {α β : Type} [DecidableEq α]

/-- Removing a known anchor set leaves at most n slots. Empty slots may
be filled by any legal default. -/
theorem fill (T S : Finset α) (sub : S ⊆ T) (n : Nat) (room : T.card ≤ n + S.card)
    (ok : α → Prop) (legal : ∀ t ∈ T, ok t) (dummy : α) (okD : ok dummy) :
    ∃ f : Fin n → α, (∀ j, ok (f j)) ∧ ∀ t ∈ T, t ∈ S ∨ ∃ j, f j = t := by
  classical
  let R := T \ S
  have money := Finset.card_sdiff_add_card_eq_card sub
  have bound : R.card ≤ n := by dsimp [R]; omega
  let code := Fintype.equivFin R
  have cc : Fintype.card R = R.card := Fintype.card_coe _
  let f : Fin n → α := fun j => if h : j.val < Fintype.card R then
      (code.symm ⟨j.val,h⟩).val else dummy
  refine ⟨f,?_,?_⟩
  · intro j
    unfold f
    split
    · rename_i h
      have member := (code.symm ⟨j.val,h⟩).property
      exact legal _ (Finset.mem_sdiff.mp member).1
    · exact okD
  · intro t ht
    by_cases hs : t ∈ S
    · exact Or.inl hs
    · let u : R := ⟨t,Finset.mem_sdiff.mpr ⟨ht,hs⟩⟩
      let k := code u
      have small : k.val < Fintype.card R := k.isLt
      let j : Fin n := ⟨k.val,by omega⟩
      refine Or.inr ⟨j,?_⟩
      change (if h : k.val < Fintype.card R then (code.symm ⟨k.val,h⟩).val else dummy) = t
      rw [dif_pos small]
      exact congrArg Subtype.val (code.symm_apply_apply u)

theorem leftover (T S : Finset α) (k n : Nat) (sub : S ⊆ T)
    (size : T.card ≤ n) (count : S.card = k) (nk : k ≤ n)
    (legal : α → Prop) (ok : ∀ b ∈ T, legal b) (empty : α) (le : legal empty)
    (zone : β → Prop) (hit : α → β → Prop)
    (cover : ∀ x, zone x → ∃ b ∈ T, hit b x) :
    ∃ f : Fin (n-k) → α, (∀ i, legal (f i)) ∧
       ∀ x, zone x → (∃ b ∈ S, hit b x) ∨ ∃ i, hit (f i) x := by
  obtain ⟨f,lf,hf⟩ := fill T S sub (n-k) (by omega) legal ok empty le
  refine ⟨f,lf,?_⟩
  intro x hx
  obtain ⟨b,hb,hits⟩ := cover _ hx
  rcases hf b hb with hs|⟨j,eq⟩
  · exact Or.inl ⟨b,hs,hits⟩
  · exact Or.inr ⟨j,eq ▸ hits⟩
end PencilTerminal9341
