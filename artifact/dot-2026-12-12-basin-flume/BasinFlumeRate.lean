import BasinFlumeDivide

/-!
# Eight times per low, before n+3, for any observed contiguous run

A gap between participating even events gives the two extra
odd times. When either immediate neighbor is observed we
instead use one ordinary end credit and one disjoint spare.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

def Slab (s : State) (q : Bool) (A B r : Int) (n i : Nat) :=
  i<n+3 ∧ Fence s q A B r i

theorem Strip.spare (a : Strip s q x r m n) (e : Credit k (Even s q x r m n))
    (p : 1≤k) (g : ∃ i, i<n+3 ∧ Cove.Spare s q x r m i) :
    Credit (k+2) (Odd s q x r m n) := by
  obtain ⟨j,t,u⟩ := g
  have near : Credit (k+1) (fun i => Odd s q x r m n i ∧
      (EvenLayer s q x r m (i-1) ∨ EvenLayer s q x r m (i+1))) := by
    apply e.neighbors p (fun _ z => a.pos z)
    · intro i b
      have := a.pos b
      exact ⟨a.before b,.inr (by rw [show i-1+1=i by omega];exact b.2)⟩
    intro i b
    exact ⟨a.after b,.inl b.2⟩
  have rest : Credit 1 (fun i => i<n+3 ∧ Cove.Spare s q x r m i) :=
    ⟨[j],by simp,rfl,fun _ b => by rw [List.mem_singleton.mp b];exact ⟨t,u⟩⟩
  apply Credit.join near rest (fun _ v => v.1) (fun _ v => ⟨v.1,v.2.1,v.2.2.1⟩)
  exact fun _ u v => u.2.elim v.2.2.2.1 v.2.2.2.2

theorem Strip.odd (a : Strip s q x r m n) (h : 1≤m) (e : Credit k (Even s q x r m n))
    (p : 1≤k) : Credit (k+2) (Odd s q x r m n) := by
  by_cases w : observed s q r n (x-1)
  · exact a.spare e p (a.shelf.west w)
  by_cases b : observed s q r n (x+m)
  · exact a.spare e p (a.shelf.east b)
  obtain ⟨i,g⟩ := a.begin h w b
  exact Cove.both e g.gap (fun _ v => a.pos v)
    (fun _ v => a.before v) (fun _ v => a.after v)

theorem Strip.rate (a : Strip s q x r m n) (h : 1≤m) :
    Credit (8*m) (Slab s q x (x+m) r n) := by
  have e := a.even h
  have o := a.odd h e (by omega)
  rw [show 8*m=(4*m-1)+(4*m-1+2) by omega]
  apply Credit.join e o
  · intro i v
    unfold Even EvenLayer at v
    unfold Slab Fence;omega
  · exact fun _ v => ⟨v.1,v.2.2⟩
  intro i u v
  unfold Even EvenLayer at u
  unfold Odd OddLayer at v
  omega

end LangtonsAnt.Basin.Flume
