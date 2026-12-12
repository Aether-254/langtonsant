import Symmetry
import StripFourTape
import StripFourTall

/-!
# Extremal four-column boards for every height H ≥ 13

Each extra pair of rows is traversed in three passes: up in 28 moves,
down in 12, up in 28. The total is 68, gaining exactly 34 moves per
row. The literal segment checks hold with arbitrary untouched stack
tails. The full replay is obtained by induction, not by a run cutoff.
-/

namespace LangtonsAnt.StripFour
namespace Tape

def layer (a b : Nat) : Nat → List Nat → List Nat
  | 0,l => l
  | k+1,l => a::b::layer a b k l

theorem layer_end (a b k : Nat) (l : List Nat) :
    layer a b k (a::b::l) = layer a b (k+1) l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [layer,ih]; rfl

theorem layer_length (a b k : Nat) (l : List Nat) :
    (layer a b k l).length = 2*k+l.length := by
  induction k with
  | zero => simp [layer]
  | succ k ih => simp [layer,ih]; omega

def up (l u : List Nat) : Cursor := ⟨2::8::l,u,2,.north⟩
def down (l u : List Nat) : Cursor := ⟨8::14::l,2::1::u,2,.south⟩
def start (u : List Nat) : Cursor := ⟨[7],1::10::7::7::u,3,.west⟩

theorem launch (u : List Nat) : play 19 (start u) = some (up [12,9,7] u) := by rfl

theorem ascend (l u : List Nat) :
    play 28 (up l (7::1::u)) = some (up (8::14::l) u) := by rfl

theorem descend (l u : List Nat) :
    play 12 (down (8::14::l) u) = some (down l (7::1::u)) := by rfl

theorem bottom (u : List Nat) :
    play 60 (down [12,9,7] u) = some (up [0,6,13] (7::1::u)) := by rfl

def oddA : List Nat := [7,1,7,1,7,0,6,3]
def oddB : List Nat := [7,1,7,3,9,6]
def evenA : List Nat := [7,1,7,1,7,1,15,9,3]
def evenB : List Nat := [7,1,7,1,3,6,9]

def oddEnd (l : List Nat) : Cursor := ⟨[5,14,14,14,8,14,8,14]++l,[8,6],-1,.west⟩
def evenEnd (l : List Nat) : Cursor := ⟨[5,8,8,8,14,8,14,8,14]++l,[14,9],4,.east⟩

set_option maxRecDepth 8192 in
theorem turn_odd (l : List Nat) :
    play 132 (up l oddA) = some (down l oddB) := by rfl

set_option maxRecDepth 8192 in
theorem turn_even (l : List Nat) :
    play 152 (up l evenA) = some (down l evenB) := by rfl

set_option maxRecDepth 8192 in
theorem finish_odd (l : List Nat) :
    play 81 (up l (7::1::oddB)) = some (oddEnd l) := by rfl

set_option maxRecDepth 8192 in
theorem finish_even (l : List Nat) :
    play 95 (up l (7::1::evenB)) = some (evenEnd l) := by rfl

theorem up_many (l u : List Nat) (k : Nat) :
    play (28*k) (up l (layer 7 1 k u)) = some (up (layer 8 14 k l) u) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := play_join (ascend l (layer 7 1 k u)) (ih (8::14::l))
    rw [layer_end,show 28+28*k=28*(k+1) by omega] at h
    exact h

theorem down_many (l u : List Nat) (k : Nat) :
    play (12*k) (down (layer 8 14 k l) u) = some (down l (layer 7 1 k u)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have h := play_join (descend (layer 8 14 k l) u) (ih (7::1::u))
    rw [layer_end,show 12+12*k=12*(k+1) by omega] at h
    exact h

theorem three_passes {a b : List Nat} {z : List Nat → Cursor} {p q : Nat}
    (turning : ∀ l, play p (up l a) = some (down l b))
    (finish : ∀ l, play q (up l (7::1::b)) = some (z l)) (k : Nat) :
    play (79+p+q+68*k) (start (layer 7 1 k a)) =
      some (z (layer 8 14 k [0,6,13])) := by
  have h₀ := play_join (launch (layer 7 1 k a)) (up_many [12,9,7] a k)
  have h₁ := play_join h₀ (turning _)
  have h₂ := play_join h₁ (down_many _ _ k)
  have h₃ := play_join h₂ (bottom _)
  have h₄ := up_many [0,6,13] (7::1::b) k
  rw [layer_end] at h₄
  have h₅ := play_join (play_join h₃ h₄) (finish _)
  rw [show 19+28*k+p+12*k+60+28*k+q=79+p+q+68*k by omega] at h₅
  exact h₅

def boardFor (H : Nat) : Cursor :=
  if H%2=1 then start (layer 7 1 ((H-13)/2) oddA)
  else start (layer 7 1 ((H-14)/2) evenA)

theorem boardFor_height (H : Nat) (hH : 13≤H) : height (boardFor H) = H := by
  unfold boardFor
  split <;> simp [height,start,layer_length,oddA,evenA] <;> omega

theorem boardFor_play (H : Nat) (hH : 13≤H) :
    ∃ v, play (34*H-150) (boardFor H)=some v ∧ (v.x= -1 ∨ v.x=4) := by
  unfold boardFor
  split
  · have h := three_passes turn_odd finish_odd ((H-13)/2)
    rw [show 79+132+81+68*((H-13)/2)=34*H-150 by omega] at h
    exact ⟨_,h,Or.inl rfl⟩
  · have h := three_passes turn_even finish_even ((H-14)/2)
    rw [show 79+152+95+68*((H-14)/2)=34*H-150 by omega] at h
    exact ⟨_,h,Or.inr rfl⟩

end Tape

theorem tall_witness (H : Nat) (hH : 13≤H) :
    ∃ s : State, FiniteSupport s.board ∧
      (∀ i, i<34*H-150 → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3 ∧
        0≤(run s i).pos.2 ∧ (run s i).pos.2<(H:Int)) ∧
      ((run s (34*H-150)).pos.1= -1 ∨ (run s (34*H-150)).pos.1=4) := by
  obtain ⟨v,hv,hx⟩ := Tape.boardFor_play H hH
  obtain ⟨hb,he⟩ := Tape.play_sound hv
  rw [Tape.boardFor_height H hH] at hb
  refine ⟨_,Tape.finite _,hb,?_⟩
  rw [he]
  exact hx

/-- Sharp residence time in every integer translate of a 4×H box, H≥13. -/
theorem rectangle_tall_exact (X B : Int) (H n : Nat) (hH : 13≤H) :
    (∃ s : State, FiniteSupport s.board ∧
      ∀ i, i<n → X≤(run s i).pos.1 ∧ (run s i).pos.1≤X+3 ∧
        B≤(run s i).pos.2 ∧ (run s i).pos.2<B+(H:Int)) ↔ n≤34*H-150 := by
  constructor
  · rintro ⟨s,_,h⟩
    have he := rectangle_tall (s:=s) (X:=X) (B:=B) (n:=n) hH
      (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
    omega
  · intro hn
    obtain ⟨s,hf,h,_⟩ := tall_witness H hH
    refine ⟨translate (X,B) s,finiteSupport_translate hf _,?_⟩
    intro i hi
    have hp := h i (by omega)
    rw [translate_run]
    simp only [translate,addPoint]
    omega

end LangtonsAnt.StripFour
