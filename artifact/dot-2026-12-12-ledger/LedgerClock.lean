import LedgerPin

/-!
# Bounded families of translating clocks

The clock includes positions and headings. Neither the drift nor the
starting pose is fixed. Only a bound on onset and a finite set of
positive candidate periods are used; there is no statement about a
union over arbitrary later onset times.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {s t : State} {T P B n : Nat}

def Clock (T P : Nat) (s : State) := ∃ v, HighwayFrom s T P v
def By (T B : Nat) (s : State) := ∃ p, 0<p ∧ p≤B ∧ Clock T p s

theorem align (s t : State) :
    ∃ r v, (translate v (rotateState r s)).pos=t.pos ∧
      (translate v (rotateState r s)).dir=t.dir := by
  let r := rotateDir t.dir (inverseRotation s.dir)
  let v := subPoint t.pos (rotatePoint r s.pos)
  refine ⟨r,v,?_,?_⟩
  · change addPoint v (rotatePoint r s.pos)=t.pos
    apply Prod.ext <;> simp only [addPoint,v,subPoint] <;> omega
  change rotateDir r s.dir=t.dir
  unfold r
  cases s.dir <;> cases t.dir <;> rfl

theorem Clock.invariant (T P : Nat) : Invariant (Clock T P) := by
  rintro s t eq ⟨v,a⟩
  obtain ⟨r,u,x,d⟩ := align s t
  let z := translate u (rotateState r s)
  have pose (n : Nat) : (run z n).pos=(run t n).pos ∧ (run z n).dir=(run t n).dir := by
    have w : Same z t n := by
      intro k _
      rw [show z=translate u (rotateState r s) from rfl,translate_readColor,rotate_readColor,eq]
    obtain ⟨h,e,_⟩ := route x d w
    exact ⟨h,e⟩
  have b : HighwayFrom z T P (rotatePoint r v) := (a.rotate r).translate u
  refine ⟨rotatePoint r v,fun n l => ?_⟩
  rw [←(pose n).1,←(pose n).2,←(pose (n+P)).1,←(pose (n+P)).2]
  exact b n l

theorem Clock.separates (p : 0<P) : Separates (Clock T P) (T+P) := by
  rintro s t w ⟨v,a⟩ ⟨u,b⟩ k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k<T+P
    · exact w k l
    have m : T≤k-P := by omega
    have r := (a.reads_periodic m).trans ((ih (k-P) (by omega)).trans (b.reads_periodic m).symm)
    rwa [Nat.sub_add_cancel (by omega : P≤k)] at r

theorem By.pinned (T B : Nat) : Pinned (By T B) := by
  induction B with
  | zero =>
    intro s
    refine ⟨0,?_⟩
    rintro t _ ⟨p,_,_,_⟩
    omega
  | succ b ih =>
    apply (ih.or (Separates.pinned (Clock.separates (T:=T) (Nat.succ_pos b)))).sub
    rintro s ⟨p,l,h,a⟩
    by_cases e : p=b+1
    · subst p;exact Or.inr a
    exact Or.inl ⟨p,l,by omega,a⟩

theorem By.invariant (T B : Nat) : Invariant (By T B) := by
  rintro s t e ⟨p,l,u,h⟩
  exact ⟨p,l,u,Clock.invariant _ _ e h⟩

theorem By.early : By T B s ↔
    ∃ t≤T, ∃ p, 0<p ∧ p≤B ∧ ∃ v, HighwayFrom s t p v := by
  constructor
  · rintro ⟨p,l,u,a⟩
    exact ⟨T,by omega,p,l,u,a⟩
  rintro ⟨t,h,p,l,u,v,a⟩
  exact ⟨p,l,u,v,fun k m => a k (by omega)⟩

#print axioms Clock.invariant
#print axioms Clock.separates
#print axioms By.pinned
#print axioms By.invariant
#print axioms By.early
end LangtonsAnt.Pigment.Ledger
