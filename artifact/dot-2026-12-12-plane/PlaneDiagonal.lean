import PlaneRing

/-!
# Sharp diagonal launch deadlines for budgets zero, one, two

All offsets in plus/minus use the frame in which the initial heading
is east. The deadline is the index of the first strict violation;
observations with smaller indices can all remain on the closed side.
-/
namespace LangtonsAnt.Pigment.Plane
set_option maxHeartbeats 760000
variable {n c m : Nat} {goal : Point → Bool} {ns : List Nat}

def Confined (goal : Point → Bool) (s : State) (m : Nat) :=
  ∀ j<m, goal (v s j)=false

def Sharp (goal : Point → Bool) (c n : Nat) :=
  (∀ s ps, Covers s n ps → ps.length≤c → ∃ j≤n, goal (v s j)=true) ∧
  (∃ f : FiniteState, f.dir=.east ∧ f.black.Nodup ∧ f.black.length=c ∧
    Confined goal f.toState n ∧ goal (v f.toState n)=true)

theorem deadline (h : verified goal n c)
    (u : ns.Nodup) (l : ns.length=c) (w : stays goal n ns) :
    Sharp goal c n := by
  have len : (sample ns).black.length=c := by simp [sample,l]
  have a : Confined goal (sample ns).toState n := realized w
  refine ⟨fun _ _ e b => crosses h e b, sample ns,rfl,?_,len,a,?_⟩
  · change (ns.map Jetty.point).Nodup
    apply u.map
    intro i j p b
    exact p (Jetty.inject b)
  obtain ⟨k,b,y⟩ := crosses (goal:=goal) h (full (sample ns) n) (Nat.le_of_eq len)
  by_cases z : k<n
  · rw [a k z] at y;contradiction
  rw [show n=k by omega]
  exact y

theorem Sharp.criterion (e : Sharp goal c n) :
    (∃ f : FiniteState, f.black.length≤c ∧ Confined goal f.toState m) ↔ m≤n := by
  constructor
  · rintro ⟨f,l,a⟩
    obtain ⟨j,b,q⟩ := e.1 _ _ (full f n) l
    by_cases t : m≤n
    · exact t
    rw [a j (by omega)] at q
    contradiction
  obtain ⟨f,_,_,p,a,_⟩ := e.2
  exact fun b => ⟨f,Nat.le_of_eq p,fun i l => a i (by omega)⟩

theorem plus_bounds : Sharp plus 0 1 ∧ Sharp plus 1 11 ∧ Sharp plus 2 73 :=
  ⟨deadline (ns:=[]) testPlus.1 (by decide) rfl holdPlus.1,
   deadline (ns:=[351]) testPlus.2.1 (by decide) rfl holdPlus.2.1,
   deadline (ns:=[351,352]) testPlus.2.2 (by decide) rfl holdPlus.2.2⟩

theorem minus_bounds : Sharp minus 0 3 ∧ Sharp minus 1 23 ∧ Sharp minus 2 75 :=
  ⟨deadline (ns:=[]) testMinus.1 (by decide) rfl holdMinus.1,
   deadline (ns:=[331]) testMinus.2.1 (by decide) rfl holdMinus.2.1,
   deadline (ns:=[331,311]) testMinus.2.2 (by decide) rfl holdMinus.2.2⟩

theorem latest : Sharp reverseSum 2 253 := by
  have e : ∀ s ps, Covers s 253 ps → ps.length≤2 → ∃ j≤253, reverseSum (v s j)=true := by
    intro s ps h l
    obtain ⟨js,_,a,b⟩ := common h l
    obtain ⟨i,u,w⟩ := b ne (by simp [events])
    rw [ne,strict,decide_eq_true_eq] at w
    exact ⟨i,a i u,by rw [reverseSum,decide_eq_true_eq];omega⟩
  let z : List Nat := [350,327]
  have a : Confined reverseSum (sample z).toState 253 := realized holdSum
  refine ⟨e,sample z,rfl,by decide,rfl,a,?_⟩
  obtain ⟨i,b,t⟩ := e _ _ (full (sample z) _) (Nat.le_refl _)
  by_cases p : i<253
  · rw [a i p] at t;contradiction
  rwa [show i=253 by omega] at t

#print axioms deadline
#print axioms Sharp.criterion
#print axioms plus_bounds
#print axioms minus_bounds
#print axioms latest
end LangtonsAnt.Pigment.Plane
