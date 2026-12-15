import ChronicleSites

/-!
# Synchronization at exactly the visible number of discoveries

The chronology records only the initial color at first visits.
Agreement of n physical reads is equivalent to agreement of just
the first k discoveries, where k is read from either physical prefix.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse Scribe
set_option maxHeartbeats 0
variable {s t : State} {x y z w : Stream} {i j k n : Nat}

def Follows (s : State) (z : Stream) : Prop :=
  ∀ i, First s i → readColor s i=z (total s i)

def FollowsTo (s : State) (z : Stream) (n : Nat) : Prop :=
  ∀ i<n, First s i → readColor s i=z (total s i)

theorem original : Follows s z ↔ ∀ i, First s i → s.board (run s i).pos=z (total s i) := by
  constructor
  · exact fun h i u => u.untoggled.symm.trans (h i u)
  exact fun h i u => u.untoggled.trans (h i u)

theorem collisions (h : Same s t n) (a : i≤n) (b : j≤n) :
    (run s i).pos=(run s j).pos ↔ (run t i).pos=(run t j).pos := by
  obtain ⟨r,v,x,d⟩ := align s t
  have path (l : Nat) (u : l≤n) :
      addPoint v (rotatePoint r (run s l).pos)=(run t l).pos := by
    have e : Same (translate v (rotateState r s)) t l := by
      intro p m
      rw [translate_readColor,rotate_readColor]
      exact h p (by omega)
    have q := (route x d e).1
    rw [translate_run,rotate_run] at q
    exact q
  rw [←path i a,←path j b]
  constructor
  · exact fun e => by rw [e]
  intro e
  simp only [addPoint,Prod.mk.injEq] at e
  have q : rotatePoint r (run s i).pos=rotatePoint r (run s j).pos := by
    apply Prod.ext <;> omega
  simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation r)) q

theorem synced (h : Same s t n) : First s n ↔ First t n := by
  constructor
  · exact fun r i l e => r i l ((collisions h (Nat.le_of_lt l) (Nat.le_refl _)).mpr e)
  exact fun r i l e => r i l ((collisions h (Nat.le_of_lt l) (Nat.le_refl _)).mp e)

theorem count_eq (h : Same s t n) : total s n=total t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p : Same s t n := fun i l => h i (by omega)
    have b : fresh s n=fresh t n := Bool.eq_iff_iff.mpr (fresh_iff.trans ((synced p).trans fresh_iff.symm))
    rw [advance,advance,ih p,b]

theorem recolor (a : FollowsTo s z n) (h : Same s t n) : FollowsTo t z n := by
  intro i l b
  have p : Same s t i := fun j u => h j (by omega)
  rw [←count_eq p,←h i l]
  exact a i l ((synced p).mpr b)

theorem forced (a : ¬First s i) : online s i=readColor s i :=
  Classical.byContradiction (fun e => a (hit_iff.mp e).1)

theorem match_to (a : FollowsTo s z n) (b : FollowsTo t w n) :
    Same s t n ↔ Near z w (total s n) := by
  constructor
  · intro h i l
    obtain ⟨j,u,p,rfl⟩ := by_time l
    exact (a j u p).symm.trans (recolor b (fun k m => (h k m).symm) j u p)
  intro h
  induction n with
  | zero => exact fun i u => (Nat.not_lt_zero _ u).elim
  | succ n ih =>
    have p := ih (fun i u => a i (by omega)) (fun i u => b i (by omega))
      (h.short (mono s (Nat.le_succ _)))
    intro i l
    by_cases e : i=n
    · subst i
      by_cases u : First s n
      · rw [a n l u,b n l ((synced p).mp u),←count_eq p]
        exact h _ (increase u l)
      have v : ¬First t n := fun g => u ((synced p).mpr g)
      rw [←forced u,←forced v,online,online,tape_eq.mpr p]
    exact p i (by omega)

theorem cylinder_iff (a : Follows s z) (b : Follows t w) :
    Near (readColor s) (readColor t) n ↔ Near z w (total s n) :=
  match_to (n:=n) (fun i _ => a i) (fun i _ => b i)

theorem equality (a : Follows s z) (b : Follows t w) :
    readColor s=readColor t ↔ z=w := by
  constructor
  · intro e
    funext i
    obtain ⟨n,l⟩ := unbounded s (i+1)
    exact (cylinder_iff (n:=n) a b).mp (fun j _ => congrFun e j) i l
  intro e
  funext i
  exact (cylinder_iff (n:=i+1) a b).mpr (fun j _ => congrFun e j) i (Nat.lt_succ_self _)

#print axioms original
#print axioms synced
#print axioms count_eq
#print axioms recolor
#print axioms match_to
#print axioms cylinder_iff
#print axioms equality
end LangtonsAnt.Pigment.Chronicle
