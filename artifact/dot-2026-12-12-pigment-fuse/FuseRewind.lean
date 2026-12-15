import DialLock

/-!
# A backwards construction of the remaining black stencil

At the end of the block the fourteen dots are known. On prepending
a read the queried site is removed from the later list, then inserted
exactly when this first read was black. This builds masks for the
remaining reads and next live strip, not for the locator stripes.
-/
namespace LangtonsAnt.Pigment.Fuse
open Fourteen Seal Dial
set_option maxHeartbeats 0
variable {n : Nat} {p : Point}

def Zone (start : Nat) (p : Point) : Prop :=
  (∃ j : Fin 104, start≤j.val ∧ point j=p) ∨ SeedLive 2 (-2) p

instance (k : Nat) (p : Point) : Decidable (Zone k p) := by
  unfold Zone SeedLive
  infer_instance

theorem zone_last : Zone 104 p ↔ SeedLive 2 (-2) p := by
  apply or_iff_right
  rintro ⟨j,le,_⟩
  omega

theorem zone_step (h : n<104) : Zone n p ↔ p=(puppet n).1 ∨ Zone (n+1) p := by
  constructor
  · rintro (⟨j,e,a⟩|live)
    · by_cases q : j.val=n
      · left;rw [←a,←q];rfl
      exact Or.inr (Or.inl ⟨j,by omega,a⟩)
    exact Or.inr (Or.inr live)
  rintro (q|⟨j,e,a⟩|live)
  · exact Or.inl ⟨⟨n,h⟩,Nat.le_refl _,q.symm⟩
  · exact Or.inl ⟨j,by omega,a⟩
  exact Or.inr live

def replace (p : Point) (ink : Bool) (ps : List Point) : List Point :=
  let cleaned := ps.filter (fun q => q != p)
  if ink then p::cleaned else cleaned

theorem replace_mem {q : Point} {ink : Bool} {ps : List Point} :
    p∈replace q ink ps ↔ if p=q then ink=true else p∈ps := by
  by_cases e : p=q <;> cases ink <;> simp [replace,e]

def rewind : Nat → List Point
  | 0 => dots.map (site 2 (-2))
  | k+1 => replace (puppet (103-k)).1 (hue (103-k)) (rewind k)

private theorem base {b : Board} (m : SeedMatch 2 (-2) b) :
    p∈rewind 0 ↔ Zone 104 p ∧ b p=true := by
  rw [rewind,List.mem_map,zone_last]
  constructor
  · rintro ⟨⟨i,j⟩,e,rfl⟩
    obtain ⟨_,hi,st⟩ := dots_table.2.2.1 _ e
    change j≤10 at hi
    change seedStart j≤i at st
    have t := (dots_iff hi st).mp e
    refine ⟨?_,(m i j hi st).trans t⟩
    have x : ((site 2 (-2) (i,j)).1-2).toNat=i := by simp only [site,seedPoint];omega
    have y : (weight (site 2 (-2) (i,j))- (-2)).toNat=j := by
      simp only [site,seedPoint,weight];omega
    unfold SeedLive
    rw [x,y]
    simp only [site,seedPoint,weight];omega
  rintro ⟨⟨x,lo,hi,st⟩,b⟩
  let i := (p.1-2).toNat
  let j := (weight p-(-2)).toNat
  have q : site 2 (-2) (i,j)=p := by
    apply Prod.ext <;> simp only [site,seedPoint,i,j,weight] at * <;> omega
  have hj : j≤10 := by unfold j;omega
  refine ⟨(i,j), (dots_iff hj st).mpr ?_,q⟩
  rw [←q] at b
  exact (m i j hj st).symm.trans b

theorem last :
    p∈rewind 0 ↔ Zone 104 p ∧ (run root 104).board p=true := by
  apply base
  have m := root_track.next.1.matches
  rw [root_next] at m
  exact m

theorem rewind_exact (h : n≤104) :
    p∈rewind n ↔ Zone (104-n) p ∧ (run root (104-n)).board p=true := by
  induction n with
  | zero => exact last
  | succ k ih =>
    specialize ih (by omega)
    let t := 103-k
    have e : t<104 := by unfold t;omega
    rw [rewind,replace_mem,show 104-(k+1)=t by unfold t;omega,zone_step e]
    have a : (run root t).pos=(puppet t).1 := (placed root_track root_start _).1
    by_cases q : p=(puppet t).1
    · rw [ite_eq_left q,q]
      have read : (run root t).board (puppet t).1=hue t := by
        rw [←a];exact root_track.reads t
      simp only [true_or,read,true_and,t]
    rw [ite_eq_right q,ih,show 104-k=t+1 by unfold t;omega,run_succ,step]
    have ne : p≠(run root t).pos := by rwa [a]
    simp only [flip_other _ ne,q,false_or]

theorem rewind_nodup (k : Nat) : (rewind k).Nodup := by
  induction k with
  | zero =>
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ dots_table.2.1
    intro a b ne eq
    have h := congrArg (address 2 (-2)) eq
    rw [address_site,address_site] at h
    exact ne h
  | succ k ih =>
    unfold rewind replace
    dsimp only
    split
    · exact List.nodup_cons.mpr ⟨by simp,ih.filter _⟩
    exact ih.filter _

def mask (i : Fin 104) := rewind (104-i.val)

theorem mem_mask {i : Fin 104} :
    p∈mask i ↔ Zone i.val p ∧ (face i).board p=true := by
  rw [mask,rewind_exact (by omega),show 104-(104-i.val)=i.val by omega]
  rfl

#print axioms zone_step
#print axioms last
#print axioms rewind_exact
#print axioms rewind_nodup
#print axioms mem_mask
end LangtonsAnt.Pigment.Fuse
