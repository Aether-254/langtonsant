import SnowStrip

/-!
# The entire intercept diagram for initially white discoveries

The four faces of the diagram come from the empty, four-query
blank, eight-query blank and eleven-query notch examples. The
only extra combinatorial ingredient beyond the endpoint theorem
8W≤5n+17 is that all five of the first five queries cannot be
new white discoveries.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Floe

variable {s : State} {n p q C : Nat}

theorem step (s : State) (n : Nat) : tick s n≤1 := by
  unfold tick
  split <;> decide

theorem slow (s : State) (n : Nat) : white s n≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [white_step]
    have := step s n
    omega

theorem packed (h : white s (n+1)=n+1) :
    white s n=n ∧ readColor s n=false ∧ Survey.fresh s n=true := by
  rw [white_step] at h
  have := slow s n
  have := step s n
  have hx : tick s n=1 := by omega
  refine ⟨by omega,?_⟩
  unfold tick at hx
  split at hx
  next he =>
    rw [Bool.and_eq_true,Bool.not_eq_true'] at he
    exact ⟨he.2,he.1⟩
  next => contradiction

theorem first_five (s : State) : white s 5≤4 := by
  have := slow s 5
  by_cases h : white s 5=5
  · have h₄ := packed (n:=4) h
    have h₃ := packed (n:=3) h₄.1
    have h₂ := packed (n:=2) h₃.1
    have h₁ := packed (n:=1) h₂.1
    have h₀ := packed (n:=0) h₁.1
    have hr := (Tail.empty s).extend.extend.extend.extend
    rw [h₀.2.1,h₁.2.1,h₂.2.1,h₃.2.1] at hr
    have hf := (hr.forced (by decide)).1
    change Survey.fresh s 4=false at hf
    rw [h₄.2.2] at hf
    contradiction
  · omega

theorem two_thirds (s : State) (n : Nat) : 3*white s n≤2*n+5 := by
  have := slow s n
  have := bound s n
  omega

theorem three_quarters (s : State) (n : Nat) : 4*white s n≤3*n+4 := by
  have := slow s n
  have := bound s n
  by_cases h : n=5
  · subst n
    have := first_five s
    omega
  · by_cases h₆ : n=6
    · omega
    by_cases h₇ : n=7 <;> omega

private theorem mix {A B C D E F W n : Nat} (x y : Nat)
    (h : A*W≤B*n+C) (k : D*W≤E*n+F) :
    (A*x+D*y)*W≤(B*x+E*y)*n+(C*x+F*y) := by
  have h₁ := Nat.mul_le_mul_right x h
  have h₂ := Nat.mul_le_mul_right y k
  rw [Nat.add_mul,Nat.mul_right_comm A,Nat.mul_right_comm B] at h₁
  rw [Nat.add_mul,Nat.mul_right_comm D,Nat.mul_right_comm E] at h₂
  rw [Nat.add_mul (A*x),Nat.add_mul (B*x)]
  omega

def Diagram (p q C : Nat) : Prop :=
  5*q≤8*p ∧ 4*q≤4*p+C ∧ 7*q≤8*p+C ∧ 9*q≤11*p+C

theorem upper (h : Diagram p q C) (s : State) (n : Nat) :
    q*white s n≤p*n+C := by
  unfold Diagram at h
  by_cases hp : q≤p
  · have := Nat.mul_le_mul hp (slow s n)
    omega
  by_cases h₁ : 3*q≤4*p
  · have hh : 1*white s n≤1*n+0 := by simpa using slow s n
    have hx := mix (q-p) (4*p-3*q) (three_quarters s n) hh
    rw [show 4*(q-p)+1*(4*p-3*q)=q by omega,
      show 3*(q-p)+1*(4*p-3*q)=p by omega] at hx
    omega
  by_cases h₂ : 2*q≤3*p
  · have hx := mix (3*p-2*q) (3*q-4*p) (three_quarters s n) (two_thirds s n)
    rw [show 4*(3*p-2*q)+3*(3*q-4*p)=q by omega,
      show 3*(3*p-2*q)+2*(3*q-4*p)=p by omega] at hx
    omega
  · have hx := mix (8*p-5*q) (2*q-3*p) (two_thirds s n) (bound s n)
    rw [show 3*(8*p-5*q)+8*(2*q-3*p)=q by omega,
      show 2*(8*p-5*q)+5*(2*q-3*p)=p by omega] at hx
    omega

def bare : FiniteState := ⟨[],(0,0),.north⟩

theorem samples : white bare.toState 4=4 ∧ white bare.toState 8=7 := by decide +kernel

theorem finite_iff :
    (∀ f : FiniteState, ∀ n, q*white f.toState n≤p*n+C) ↔ Diagram p q C := by
  constructor
  · intro h
    have a := h bare 4
    have b := h bare 8
    have c := h notch 11
    rw [samples.1,Nat.mul_comm q,Nat.mul_comm p] at a
    rw [samples.2,Nat.mul_comm q,Nat.mul_comm p] at b
    rw [sample,Nat.mul_comm q,Nat.mul_comm p] at c
    exact ⟨white_slope q p ⟨C,h⟩,a,b,c⟩
  · intro h f n
    exact upper h f.toState n

theorem all_iff :
    (∀ s : State, ∀ n, q*white s n≤p*n+C) ↔ Diagram p q C :=
  ⟨fun h => finite_iff.mp (fun f => h f.toState),upper⟩

#print axioms slow
#print axioms first_five
#print axioms two_thirds
#print axioms three_quarters
#print axioms upper
#print axioms samples
#print axioms finite_iff
#print axioms all_iff
end LangtonsAnt.Oblique.Clock.Snow.Floe
