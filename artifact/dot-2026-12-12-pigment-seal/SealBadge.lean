import SealPose
import SealTable

/-!
# The fourteen-dot stencil and a three-stripe checksum

The prescribed black sites are exactly the fourteen offsets in
`dots`. All other sites in the future live half-strip must be white.
Only colors in that footprint and on the three stripes are reported;
the three residues in the test are not a claim about an
arbitrary selection of fourteen black points.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {b : Board} {X Y : Int} {ps : List Point} {i j : Nat} {s : State} {n : Nat}

def site (X Y : Int) (d : Nat × Nat) : Point :=
  seedPoint X (X+Y-2) d.1 d.2

def address (X Y : Int) (p : Point) : Nat × Nat :=
  ((p.1-X).toNat,(weight p-(X+Y-2)).toNat)

theorem address_site (X Y : Int) (d : Nat × Nat) : address X Y (site X Y d)=d := by
  apply Prod.ext <;> simp only [site,address,seedPoint,weight] <;> omega

def Legal (X Y : Int) (p : Point) : Prop :=
  let d := address X Y p
  (site X Y d=p ∧ d.2≤10 ∧ seedStart d.2≤d.1) → d∈dots

instance (X Y : Int) (p : Point) : Decidable (Legal X Y p) := by
  unfold Legal
  dsimp only
  infer_instance

def paint (X Y : Int) (ps : List Point) : Bool :=
  dots.all (fun d => decide (site X Y d∈ps)) && ps.all (fun p => decide (Legal X Y p))

def badge (X Y : Int) (ps : List Point) : Bool :=
  stamp X Y ps && paint X Y ps

def Field (b : Board) (X Y : Int) (ps : List Point) : Prop :=
  ∀ i j, j≤10 → seedStart j≤i → (b (site X Y (i,j))=true ↔ site X Y (i,j)∈ps)

def Reports (b : Board) (X Y : Int) (ps : List Point) : Prop :=
  Listed b X Y ps ∧ Field b X Y ps

theorem dots_iff (hj : j≤10) (start : seedStart j≤i) :
    (i,j)∈dots ↔ (seedColumn i).testBit j=true := by
  by_cases hi : i<6
  · have z := dots_table.2.2.2 ⟨i,hi⟩ ⟨j,by omega⟩
    exact z.trans (and_iff_right start)
  have off : (i,j)∉dots := fun z => hi (dots_table.2.2.1 _ z).1
  have zero : seedColumn i=0 := by
    obtain ⟨k,rfl⟩ : ∃ k, i=k+6 := ⟨i-6,by omega⟩
    rfl
  simp [off,zero]

theorem paint_iff (h : Field b X Y ps) :
    paint X Y ps=true ↔ SeedMatch X (X+Y-2) b := by
  unfold paint
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨showDots,onlyDots⟩ i j hj e
    apply Bool.eq_iff_iff.mpr
    change b (site X Y (i,j))=true ↔ _
    rw [h _ _ hj e,←dots_iff hj e]
    constructor
    · intro k
      have m := onlyDots _ k
      unfold Legal at m
      rw [address_site] at m
      exact m ⟨rfl,hj,e⟩
    exact fun k => showDots _ k
  intro a
  have test (d : Nat × Nat) (hj : d.2≤10) (e : seedStart d.2≤d.1) :
      site X Y d∈ps ↔ d∈dots := by
    obtain ⟨i,j⟩ := d
    rw [←h _ _ hj e,dots_iff hj e]
    exact Bool.eq_iff_iff.mp (a i j hj e)
  constructor
  · intro d m
    obtain ⟨_,hj,e⟩ := dots_table.2.2.1 d m
    exact (test _ hj e).mpr m
  intro p m
  unfold Legal
  dsimp only
  rintro ⟨r,hj,e⟩
  exact (test _ hj e).mp (r.symm ▸ m)

theorem badge_iff (old : Fresh s X Y) (h : Reports (run s n).board X Y ps) :
    badge X Y ps=true ↔
      (run s n).pos=(X,Y) ∧ (run s n).dir=.east ∧ SeedMatch X (X+Y-2) (run s n).board := by
  rw [badge,Bool.and_eq_true,paint_iff h.2]
  constructor
  · rintro ⟨stamp_ok,mask⟩
    obtain ⟨p,d,_⟩ := capture old h.1 mask stamp_ok
    exact ⟨p,d,mask⟩
  rintro ⟨p,d,mask⟩
  refine ⟨(old.sealed h.1).mpr ?_,mask⟩
  simp [BoardTrace.middle,d,p,move]

theorem positive (old : Fresh s X Y) (h : Reports (run s n).board X Y ps)
    (yes : badge X Y ps=true) : EventuallyStandard s := by
  obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp yes
  exact (capture old h.1 ((paint_iff h.2).mp k) e).2.2

#print axioms address_site
#print axioms paint_iff
#print axioms badge_iff
#print axioms positive
end LangtonsAnt.Pigment.Seal
