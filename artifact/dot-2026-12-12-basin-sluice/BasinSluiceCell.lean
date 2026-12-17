import BasinSluiceApproach

/-!
# Turns at an internal upper hub

Both lower neighbors of an internal hub belong to the peak
slab. A white query uses exactly one, a black query both or
neither. The assertion is restricted to internal hubs.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

def Cell (s : State) (q : Bool) (x r : Int) (m i : Nat) :=
  x+2≤(run s i).pos.1 ∧ (run s i).pos.1≤x+m ∧ rank s q i=r+3

theorem same (p : Cell s q x r m i) (e : (run s j).pos=(run s i).pos) :
    Cell s q x r m j := by
  unfold Cell rank at p ⊢
  rwa [e]

theorem positive (a : Line s q x r m) (v : Cell s q x r m i) : 0<i := by
  have := a.chain.start
  have := (Delta.distance s i).2
  unfold Cell at v
  omega

theorem here (p : Cell s q x r m i) :
    Touch s q (run s i).pos.1 (r+2-(run s i).pos.1+1) i := by
  have v := p.2.2
  unfold rank height at v
  unfold Touch
  rw [show r+2-(run s i).pos.1+1=sign q (run s i).pos.2 by omega,sign_twice]

theorem legs (a : First s q x r m t) (p : Cell s q x r m i) :
    if readColor s i then
      (EvenLayer s q x r m (i-1) ↔ EvenLayer s q x r m (i+1))
    else (¬EvenLayer s q x r m (i-1) ↔ EvenLayer s q x r m (i+1)) := by
  let z := (run s i).pos.1
  have lo : x+2≤z := p.1
  have hi : z≤x+m := p.2.1
  have hm : Mark s q z (r+2-z) := by
    have d := a.mark
    cases q <;> simp [Mark,sign] at d ⊢ <;> omega
  have route := Pier.route hm (here p) (positive a.link p)
  have side {j : Nat} {u v : Int} (hit : Touch s q u v j) :
      EvenLayer s q x r m j ↔
        (x≤u ∧ u<x+m ∧ u+v=r) ∨ (x+1≤u ∧ u≤x+m ∧ u+v=r+2) := by
    unfold EvenLayer rank height
    unfold Touch at hit
    rw [hit]
    simp only [sign_twice]
  have se : South s q z (r+2-z) i → EvenLayer s q x r m (arm q i) :=
    fun h => (side h).mpr (by omega)
  have we : West s q z (r+2-z) i → EvenLayer s q x r m (leg q i) :=
    fun h => (side h).mpr (by omega)
  have no : North s q z (r+2-z) i → ¬EvenLayer s q x r m (arm q i) :=
    fun h e => by have := (side h).mp e;omega
  have ne : Right s q z (r+2-z) i → ¬EvenLayer s q x r m (leg q i) :=
    fun h e => by have := (side h).mp e;omega
  split at route <;> rename_i color
  · rw [ite_eq_left color]
    rcases route with ⟨s,w⟩|⟨n,r⟩
    · have h := se s
      have v := we w
      cases q <;> simp only [arm,leg,ite_true,ite_false,Bool.false_eq_true] at h v <;>
        exact ⟨fun _ => by assumption,fun _ => by assumption⟩
    have h := no n
    have v := ne r
    cases q <;> simp only [arm,leg,ite_true,ite_false,Bool.false_eq_true] at h v <;>
      exact iff_of_false (by assumption) (by assumption)
  rw [ite_eq_right color]
  rcases route with ⟨s,r⟩|⟨n,w⟩
  · have h := se s
    have v := ne r
    cases q <;> simp only [arm,leg,ite_true,ite_false,Bool.false_eq_true] at h v <;>
      simp only [h,v,not_true_eq_false,not_false_eq_true]
  have h := no n
  have v := we w
  cases q <;> simp only [arm,leg,ite_true,ite_false,Bool.false_eq_true] at h v <;>
    simp only [h,v,not_true_eq_false,not_false_eq_true]

end LangtonsAnt.Basin.Sluice
