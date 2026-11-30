import PEqualNP.Defs
namespace FailBoards
abbrev Step := Option (Nat × Nat)
def endAt (x : Nat) : Step → Nat
  | none => x
  | some (a,b) => x ^^^ a ^^^ b
def seeds (ok : Nat → Bool) : Step → Bool
  | none => true
  | some (a,b) => ok a && ok b
theorem travel {P : Nat → Prop} {ok : Nat → Bool} (known : ∀ x, ok x=true → P x)
    (closed : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c))
    (x : Nat) (s : Step) (valid : seeds ok s=true) (px : P x) : P (endAt x s) := by
  rcases s with _|⟨a,b⟩
  · exact px
  · have h : ok a=true ∧ ok b=true := by simpa only [seeds,Bool.and_eq_true] using valid
    exact closed x a b px (known a h.1) (known b h.2)

def axis : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]
def bits (x : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (m,b)::rest =>
    (if x &&& m = (if b then m else 0) then 1 else 0) + 2 * bits x rest
def faults (x : Nat) := bits x axis
def only (g x : Nat) := faults x &&& g == faults x
def hit (g x : Nat) := (faults x &&& g) != 0
def excludes (g x : Nat) (s : Step) := seeds (only g) s && !hit g (endAt x s)
theorem exclude {P : Nat → Prop} {g : Nat} (lo : ∀ x, only g x=true → P x)
    (cl : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c)) (hi : ∀ x, P x → hit g x=true)
    (x : Nat) (s : Step) (hs : excludes g x s=true) : ¬ P x := by
  intro px
  have h : seeds (only g) s=true ∧ (!hit g (endAt x s))=true := by simpa only [excludes,Bool.and_eq_true] using hs
  have t := hi _ (travel lo cl x s h.1 px)
  simpa [t] using h.2

structure Case where
  g : Nat
  h : Nat
  x : Nat
  left : Step
  right : Step
  finish : Step

def check (r : Case) :=
  (only (r.g ||| r.h) r.x && excludes r.g r.x r.left) &&
  ((seeds (only r.h) r.right && !hit r.h (endAt r.x r.right)) &&
    excludes r.g (endAt r.x r.right) r.finish)

theorem obstruction (r : Case) (ok : check r=true) (P Q : Nat → Prop)
    (gmin : ∀ x, only r.g x=true → P x) (hmin : ∀ x, only r.h x=true → Q x)
    (pcl : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c))
    (qcl : ∀ a b c, Q a → Q b → Q c → Q (a ^^^ b ^^^ c))
    (pcap : ∀ x, P x → hit r.g x=true)
    (qcap : ∀ x, Q x → P x ∨ hit r.h x=true)
    (routing : ∀ x, only (r.g ||| r.h) x=true → P x ∨ Q x) : False := by
  simp only [check,Bool.and_eq_true] at ok
  rcases routing r.x ok.1.1 with p|q
  · exact exclude gmin pcl pcap _ _ ok.1.2 p
  · have qy := travel hmin qcl r.x r.right ok.2.1.1 q
    rcases qcap _ qy with py|hy
    · exact exclude gmin pcl pcap _ _ ok.2.2 py
    · simpa [hy] using ok.2.1.2

def deck : List Case := [
⟨48,192,1097,(some (1121,1289)),(some (673,1100)),none⟩,
⟨48,4160,2137,(some (1121,1289)),(some (660,1100)),none⟩,
⟨48,322,1097,(some (1121,1289)),(some (1092,1281)),none⟩,
⟨48,448,1097,(some (1121,1289)),(some (652,673)),none⟩,
⟨48,266304,1129,(some (1121,1289)),(some (802,1100)),none⟩,
⟨48,21826,1097,(some (1121,1289)),(some (1092,1281)),none⟩,
⟨48,1398082,1097,(some (1121,1289)),(some (644,1132)),none⟩,
⟨176,4160,2137,(some (1121,1289)),(some (1100,2193)),none⟩,
⟨176,322,649,(some (673,1289)),(some (644,1281)),none⟩,
⟨176,266304,1129,(some (1121,1289)),(some (1100,1313)),none⟩,
⟨176,21826,649,(some (673,1289)),(some (644,1281)),none⟩,
⟨176,1398082,649,(some (673,1289)),(some (644,1281)),none⟩,
⟨177,4160,2136,(some (1120,1289)),(some (660,2122)),none⟩,
⟨177,322,644,none,(some (778,1281)),(some (672,673))⟩,
⟨177,266304,1128,(some (1120,1289)),(some (802,1100)),none⟩,
⟨177,21826,644,none,(some (778,1281)),(some (672,673))⟩,
⟨177,1398082,644,none,(some (778,1281)),(some (672,673))⟩,
⟨192,48,1097,(some (673,1100)),(some (1121,1289)),none⟩,
⟨192,49,1097,(some (673,1100)),(some (1120,1288)),none⟩,
⟨192,816,585,(some (673,1100)),(some (596,1289)),none⟩,
⟨192,11313,1097,(some (673,1100)),(some (1120,1288)),none⟩,
⟨192,732209,1097,(some (673,1100)),(some (672,1125)),none⟩,
⟨480,17,649,(some (652,673)),(some (672,1288)),none⟩,
⟨480,528,585,(some (652,673)),(some (596,1289)),none⟩,
⟨480,1040,779,(some (652,673)),(some (786,1289)),none⟩,
⟨480,66576,653,(some (652,673)),(some (676,1289)),none⟩,
⟨480,11281,649,(some (652,673)),(some (672,1288)),none⟩,
⟨480,732177,649,(some (652,673)),(some (672,1288)),none⟩,
⟨1040,96,2123,(some (786,1289)),(some (1100,1121)),none⟩,
⟨1040,2080,2131,(some (786,1289)),(some (674,1121)),none⟩,
⟨1040,161,672,none,(some (785,1288)),(some (786,1289))⟩,
⟨1040,608,2123,(some (786,1289)),(some (1100,1121)),none⟩,
⟨1040,704,596,none,(some (673,1100)),(some (786,1289))⟩,
⟨1040,133152,2131,(some (786,1289)),(some (674,1121)),none⟩,
⟨1040,480,779,(some (786,1289)),(some (652,673)),none⟩,
⟨1040,612,2059,(some (786,1289)),(some (1036,1121)),none⟩,
⟨1040,10401,672,none,(some (784,2186)),(some (786,1289))⟩,
⟨1040,721057,672,none,(some (785,1288)),(some (786,1289))⟩,
⟨1040,39524,2059,(some (786,1289)),(some (1036,1121)),none⟩,
⟨1040,2490980,2059,(some (786,1289)),(some (1036,1121)),none⟩,
⟨1040,731297,672,none,(some (784,2186)),(some (786,1289))⟩,
⟨1040,2529892,2059,(some (786,1289)),(some (1036,1121)),none⟩,
⟨11441,4160,2136,(some (1120,1289)),(some (660,1100)),(some (672,1122))⟩,
⟨11441,262208,1128,(some (1120,1289)),(some (802,1100)),none⟩,
⟨11441,322,644,none,(some (778,1281)),(some (672,675))⟩,
⟨11441,266304,688,(some (672,786)),(some (660,802)),none⟩,
⟨11441,20802,644,none,(some (770,2193)),(some (672,674))⟩,
⟨11441,1376578,644,none,(some (778,1281)),(some (672,675))⟩,
⟨11441,1397058,644,none,(some (770,2193)),(some (672,674))⟩,
⟨66576,96,1101,(some (676,1289)),(some (1100,1121)),none⟩,
⟨66576,2080,2131,(some (786,1289)),(some (674,1121)),none⟩,
⟨66576,161,672,none,(some (785,1288)),(some (676,1289))⟩,
⟨66576,608,1101,(some (676,1289)),(some (1100,1121)),none⟩,
⟨66576,704,596,none,(some (673,1100)),(some (676,1289))⟩,
⟨66576,133152,678,(some (676,786)),(some (674,788)),none⟩,
⟨66576,480,653,(some (676,1289)),(some (652,673)),none⟩,
⟨66576,612,1037,(some (676,1289)),(some (1036,1121)),none⟩,
⟨66576,10401,672,none,(some (784,2186)),(some (676,786))⟩,
⟨66576,39524,534,(some (676,786)),(some (532,674)),none⟩,
⟨66576,665761,672,none,(some (784,1292)),(some (676,786))⟩,
⟨66576,2529892,534,(some (676,786)),(some (532,674)),none⟩,
⟨732337,4160,2136,(some (1120,1289)),(some (660,1100)),(some (672,1122))⟩,
⟨732337,322,640,(some (672,676)),(some (778,1281)),(some (672,679))⟩,
⟨732337,266304,688,(some (672,786)),(some (660,802)),(some (672,676))⟩,
⟨732337,20802,640,(some (672,676)),(some (770,2193)),(some (672,674))⟩,
⟨732337,1331522,640,(some (672,676)),(some (770,1313)),(some (672,674))⟩
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem deck_ok : deck.all check = true := by decide +kernel
theorem available (r : Case) (mem : r∈deck) : check r=true := List.all_eq_true.mp deck_ok r mem
end FailBoards
