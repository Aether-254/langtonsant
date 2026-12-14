import FoldAutomatic

/-!
# Rigidity of the recurring launch signature

When two synthesized tails agree after a fixed translation, an
x-offset divisible by the panel width aligns sufficiently distant
copies of their exact signatures. Consequently their inputs coincide
and the vertical displacement is forced by the same multiplier.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Synced (s u : State) (i j : Nat) (w : Point) : Prop :=
  ∀ n, (run s (i+n)).pos=addPoint (run u (j+n)).pos w ∧
    (run s (i+n)).dir=(run u (j+n)).dir

variable {v w : Point} {s u : State} {i j P k n : Nat}
  {l r : List Int} {z X : Int}

theorem Synced.arrivals (h : Synced s u i j w)
    (hs : s.pos.1+(i:Int)≤X+w.1) (hu : u.pos.1+(j:Int)≤X) (n : Nat) :
    visits s (X+w.1) (i+n)=(visits u X (j+n)).map (·+w.2) := by
  rw [visits_add,visits_add u,visits_off hs,visits_off hu,List.nil_append,List.nil_append]
  apply visits_shift
  intro t _
  rw [←run_add,←run_add]
  exact h t

theorem test_arrivals (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1)
    (hn : P*k<n) : visits (seed P l) ((k:Int)*v.1) n=
      (0::l).map (fun y => y+(k:Int)*v.2) := by
  have he := test_visits ht k (n-P*k-1)
  rwa [show P*k+(n-P*k-1+1)=n by omega,prior,past_off hk,List.nil_append] at he

private theorem aligned (z : Int) (N : Nat) :
    ∃ a b : Nat, N≤a ∧ N≤b ∧ (a:Int)=b+z := by
  exact ⟨N+z.toNat,N+(-z).toNat,by omega,by omega,by omega⟩

private theorem offset (h : (i:Int)=j+z) (m : Int) :
    (i:Int)*m=(j:Int)*m+z*m := by rw [h,Int.add_mul]

private theorem match_lists {y y' d : Int}
    (h : (0::l).map (fun x => x+y) = ((0::r).map (fun x => x+y')).map (·+d)) :
    y=y'+d ∧ l=r := by
  rw [List.map_map] at h
  simp only [List.map_cons,Function.comp_def,Int.zero_add,Int.add_assoc] at h
  obtain ⟨he,hl⟩ := List.cons.inj h
  rw [←he] at hl
  exact ⟨he,(List.map_inj_right (f:=fun x:Int => x+y) (fun _ _ h => by omega)).mp hl⟩

/-- No read, width or palette hypotheses are needed beyond the
successful tests and the exact translated pose relation. -/
theorem Synced.rigid (h : Synced (seed P l) (seed P r) i j w)
    (hl : test v P l=true) (hr : test v P r=true) (hw : w.1=z*v.1) :
    l=r ∧ w.2=z*v.2 := by
  have hm := (test_positive hl).1
  obtain ⟨a,b,ha,hb,hab⟩ := aligned z (P+i+j)
  have hm₁ := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from hm) (Int.natCast_nonneg a)
  have hm₂ := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from hm) (Int.natCast_nonneg b)
  rw [Int.mul_one] at hm₁ hm₂
  have hx := offset hab v.1
  have hy := offset hab v.2
  rw [←hw] at hx
  have hs := (seed_pose P l).1
  have hu := (seed_pose P r).1
  have hh := h.arrivals (X:=(b:Int)*v.1) (by omega) (by omega) (P*a+P*b+1)
  rw [←hx,test_arrivals hl (by omega) (by omega),test_arrivals hr (by omega) (by omega)] at hh
  obtain ⟨he,hlr⟩ := match_lists hh
  exact ⟨hlr,by omega⟩

#print axioms Synced.arrivals
#print axioms test_arrivals
#print axioms Synced.rigid

end LangtonsAnt.FreshPieces.Fold
