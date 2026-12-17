import SignHuntOutside

/-!
# Fixed witnesses through a block of moving observation cuts

Cut times t through t+L are included. The witnesses considered here
are black throughout that block and avoid every contemporaneous
closed radius-R square. Their first departures relative to t are
strictly after the block and strictly before t+N.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact LangtonsAnt.Onset LangtonsAnt.Onset.Cost

variable {s z : State} {p : Point} {t N m R L k i : Nat} {S : Nat → Prop}

def Refuge (s : State) (t N R L : Nat) (p : Point) :=
  ∃ i, t+L<i ∧ i<t+N ∧ (run s i).pos=p ∧ readColor s i=true ∧
    (∀ j, t≤j → j<i → (run s j).pos≠p) ∧
    (∀ j, t≤j → j≤i → (run s j).board p=true) ∧
    (∀ j, t≤j → j≤t+L → ¬Near (run s j).pos p R)

theorem refuge (hi : i<N) (hp : (run (run s t) i).pos=p)
    (hb : (run s t).board p=true) (hf : FirstVisitAt (run s t) i)
    (hr : readColor (run s t) i=true)
    (hu : ¬Near (run s t).pos p (R+(L+1)/2)) : Refuge s t N R L p := by
  have he : L<i := by
    have hx := positions (run s t) i
    rw [hp] at hx
    unfold Near at hu hx
    omega
  refine ⟨t+i,by omega,by omega,by rw [run_add,hp],?_,?_,?_,?_⟩
  · rw [readColor,run_add]
    exact hr
  · intro j hj hj'
    obtain ⟨d,rfl⟩ := Nat.le.dest hj
    rw [run_add,←hp]
    exact hf d (by omega)
  · intro j hj hj'
    obtain ⟨d,rfl⟩ := Nat.le.dest hj
    have hx : p∉Trim.visits (run s t) d := by
      intro hu'
      obtain ⟨a,ha,hh⟩ := visit_iff.mp hu'
      exact hf a (by omega) (hh.trans hp.symm)
    rw [run_add,unchanged hx,hb]
  intro j hj hj' hx
  obtain ⟨d,rfl⟩ := Nat.le.dest hj
  have hy := positions (run s t) d
  rw [run_add] at hx
  unfold Near at hu hy hx
  omega

theorem blocks (h : ∀ z, Along s S z → ¬Supply z) (k m R L : Nat) :
    ∃ N B, ∀ t, B≤t → S t → ∀ X : List Point, X.length≤m →
      ∃ xs : List Point, xs.Nodup ∧ k<xs.length ∧
        ∀ p∈xs, p∉X ∧ Refuge s t N R L p := by
  obtain ⟨N,B,hb⟩ := outside h k (m+bits (R+(L+1)/2))
  refine ⟨N,B,?_⟩
  intro t ht hs X hl
  have hh := hb t ht hs (X++Cost.square (run s t).pos (R+(L+1)/2)) (by
    rw [List.length_append,area]
    omega)
  obtain ⟨xs,hd,hx,he⟩ := hh
  refine ⟨xs,hd,hx,?_⟩
  intro p hp
  obtain ⟨hm,ha,i,hi,hp',hf,hr⟩ := he p hp
  rw [List.mem_append,square_mem] at hm
  exact ⟨fun hx => hm (Or.inl hx),refuge hi hp' ha hf hr (fun hr => hm (Or.inr hr))⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt
