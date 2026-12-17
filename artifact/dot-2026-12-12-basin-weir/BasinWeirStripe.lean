import BasinCoveReport

/-!
# Sorting exactly three visits

The low-contact argument does not assume any bound on visit
times. If there are three visits but not four, their three
indices exhaust the timeline at this site, and initial whiteness
forces the pattern white, black, white.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

variable {s : State} {q : Bool} {x y : Int} {i j k n : Nat}
  {P : Nat → Prop}

theorem sort (a : P i) (b : P j) (c : P k) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ i k j, i<k ∧ k<j ∧ P i ∧ P k ∧ P j := by
  by_cases l : i<j
  · by_cases u : j<k
    · exact ⟨_,_,_,l,u,a,b,c⟩
    by_cases h : i<k
    · exact ⟨_,_,_,h,by omega,a,c,b⟩
    exact ⟨_,_,_,by omega,l,c,a,b⟩
  by_cases u : i<k
  · exact ⟨_,_,_,by omega,u,b,a,c⟩
  by_cases h : j<k
  · exact ⟨_,_,_,h,by omega,b,c,a⟩
  exact ⟨_,_,_,by omega,by omega,c,b,a⟩

theorem cover (a : P i) (b : P k) (c : P j) (l : i<k) (u : k<j)
    (f : ¬Credit 4 P) (t : P n) : n=i ∨ n=k ∨ n=j := by
  apply Classical.byContradiction
  intro h
  apply f
  refine ⟨[i,k,j,n],by simp;omega,rfl,?_⟩
  intro v p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl <;> assumption

structure Stripe (s : State) (q : Bool) (x y : Int) (i k j : Nat) : Prop where
  less : i<k
  more : k<j
  first : Pier.Hit s q x y i false
  middle : Pier.Hit s q x y k true
  last : Pier.Hit s q x y j false
  only : ∀ n, Touch s q x (y+1) n → n=i ∨ n=k ∨ n=j

theorem stripe (hc : Clear s x) (p : Thrice s q x (y+1))
    (f : ¬Credit 4 (Touch s q x (y+1))) :
    ∃ i k j, Stripe s q x y i k j := by
  obtain ⟨a,b,c,l,u,v,ha,hb,hc'⟩ := p
  obtain ⟨i,k,j,h,g,e,t,w⟩ := sort ha hb hc' l u v
  have o := fun n => cover (n:=n) e t w h g f
  obtain ⟨n,hn,hf⟩ := Pier.Hit.fresh (b:=readColor s i) ⟨e,rfl⟩ hc
  have := o n hf.here
  rw [show n=i by omega] at hf
  have mid : Pier.Hit s q x y k true := by
    refine ⟨t,?_⟩
    cases he : readColor s k
    · obtain ⟨d,p₁,p₂,u⟩ := hf.between ⟨t,he⟩ h
      have := o d u.here
      omega
    rfl
  refine ⟨_,_,_,h,g,hf,mid,⟨w,?_⟩,o⟩
  cases he : readColor s j
  · rfl
  obtain ⟨d,p₁,p₂,u⟩ := mid.between ⟨w,he⟩ g
  have := o d u.here
  omega

end LangtonsAnt.Basin.Weir
