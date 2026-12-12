import StripFourSmall
import StripFourWitness

/-!
# Exact four-column residence times at all heights

Each short-board certificate lists the initial and final tape.
Their deterministic replays are checked by definitional equality.
-/

namespace LangtonsAnt.StripFour
open Tape

set_option maxRecDepth 16384 in
private theorem short_tape (H : Nat) (hH : H≤12) :
    ∃ t u, height t=H ∧ play (capacity H) t=some u := by
  match H with
  | 0 => exact ⟨⟨[],[],0,.north⟩,⟨[],[],0,.north⟩,rfl,rfl⟩
  | 1 => exact ⟨⟨[],[15],2,.south⟩,⟨[3],[],3,.north⟩,rfl,rfl⟩
  | 2 => exact ⟨⟨[6],[1],0,.south⟩,⟨[7,9],[],3,.north⟩,rfl,rfl⟩
  | 3 => exact ⟨⟨[4,15],[14],3,.west⟩,⟨[13,0],[8],-1,.west⟩,rfl,rfl⟩
  | 4 => exact ⟨⟨[4,13,6],[14],3,.west⟩,⟨[],[1,11,2,9],4,.east⟩,rfl,rfl⟩
  | 5 => exact ⟨⟨[5,12,6,13],[8],3,.west⟩,⟨[5,12,9,4],[14],-1,.west⟩,rfl,rfl⟩
  | 6 => exact ⟨⟨[15,5,12,9,4],[5],0,.south⟩,⟨[5,0,5,12,6,13],[],3,.north⟩,rfl,rfl⟩
  | 7 => exact ⟨⟨[5,12,5,12,6,13],[8],3,.west⟩,⟨[5,12,5,12,9,4],[14],-1,.west⟩,rfl,rfl⟩
  | 8 => exact ⟨⟨[5,0,5,12,6,13],[14,11],3,.west⟩,⟨[4],[1,10,15,10,3,9,2],4,.east⟩,rfl,rfl⟩
  | 9 => exact ⟨⟨[5,8,8,8,15,9,12],[14,8],3,.west⟩,⟨[9],[7,10,1,1,1,15,9,2],-1,.west⟩,rfl,rfl⟩
  | 10 => exact ⟨⟨[5,0,5,12,5,12,6,13],[14,11],3,.west⟩,⟨[4],[1,10,15,10,3,10,3,9,2],4,.east⟩,rfl,rfl⟩
  | 11 => exact ⟨⟨[5,8,8,8,14,8,15,9,12],[14,8],3,.west⟩,⟨[9],[7,10,1,1,1,7,1,15,9,2],-1,.west⟩,rfl,rfl⟩
  | 12 => exact ⟨⟨[5,0,5,12,5,12,5,12,6,13],[14,11],3,.west⟩,⟨[4],[1,10,15,10,3,10,3,10,3,9,2],4,.east⟩,rfl,rfl⟩
  | _+13 => omega

theorem capacity_witness (H : Nat) :
    ∃ s : State, FiniteSupport s.board ∧
      ∀ i, i<capacity H → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3 ∧
        0≤(run s i).pos.2 ∧ (run s i).pos.2<(H:Int) := by
  by_cases hH : 13≤H
  · obtain ⟨s,hf,h,_⟩ := tall_witness H hH
    rw [capacity_tall hH]
    exact ⟨s,hf,h⟩
  obtain ⟨t,u,ht,hp⟩ := short_tape H (by omega)
  have h := (play_sound hp).1
  rw [ht] at h
  exact ⟨embed t,finite t,h⟩

/-- The maximum n for any four columns and H rows. The lower bound
requires only a finite initial coloring; the upper bound is universal. -/
theorem rectangle_exact (X B : Int) (H n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧
      ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 ∧
        B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) ↔ n≤capacity H := by
  constructor
  · rintro ⟨s,_,h⟩
    exact rectangle_max (s:=s) (X:=X) (B:=B) (n:=n)
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
  · intro hn
    obtain ⟨s,hf,h⟩ := capacity_witness H
    refine ⟨translate (X,B) s,finiteSupport_translate hf _,?_⟩
    intro i hi
    have hp := h i (by omega)
    rw [translate_run]
    simp only [translate,addPoint]
    omega

theorem escape_exact (s : State) (X B : Int) (H : Nat) :
    ∃ i, i≤capacity H ∧
      ((run s i).pos.1<X ∨ X+3<(run s i).pos.1 ∨
        (run s i).pos.2<B ∨ B+(H:Int)≤(run s i).pos.2) := by
  by_cases h : ∀ i, i<capacity H+1 →
      X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 ∧
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)
  · have he := rectangle_max (s:=s) (X:=X) (B:=B) (H:=H) (n:=capacity H+1)
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  exact ⟨i,by omega,by omega⟩

end LangtonsAnt.StripFour
