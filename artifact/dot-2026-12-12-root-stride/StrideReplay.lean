import StrideRoot

/-!
# Finite seed test for each stride length

The lower witnesses use one, two or three sites on the same vertical
line, separated by two rows. Only the sampled positions need lie on
this line. The intervening three queries in each block are unrestricted.
-/

namespace LangtonsAnt.RangePower.Root.Stride

def play (A : List Point) : Nat → State → Bool
  | 0,_ => true
  | k+1,s => decide (s.pos∈A) && play A k (run s 4)

def line : Nat → List Point
  | 1 => [O]
  | 2 => [O,(0,2)]
  | _ => [O,(0,2),(0,4)]

def cells : Nat → List Point
  | 1 => [(-1,-1)]
  | 2 => [(0,1),(0,2),(-1,2),(-1,-1)]
  | _ => [(0,1),(0,2),(-1,2),(-1,-1),(0,3),(0,4),(-1,4)]

def Trial := ∀ m, 0<m → m≤3 → play (line m) (5*m-1) (sample (cells m))=true

variable {s : State} {A : List Point} {m k : Nat}

theorem play_covers (h : play A k s=true) : Covers A s k := by
  induction k generalizing s with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [play,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa only [Nat.mul_zero,run_zero] using h.1
    | succ i =>
      rw [show 4*(i+1)=4+4*i by omega,run_add]
      exact ih h.2 i (by omega)

theorem line_size (hm : 0<m) (hu : m≤3) : (line m).length=m := by
  rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl <;> rfl

theorem example_of (ht : Trial) (hm : 0<m) (hu : m≤3) (hk : k<5*m) :
    Covers (line m) (sample (cells m)) k :=
  (play_covers (ht m hm hu)).crop (by omega)

theorem exact_of (hc : scan 56 [] Profile.white=true) (ht : Trial)
    (hm : 0<m) (hu : m≤3) :
    (∃ s A, Canonical s ∧ FiniteSupport s.board ∧ A.length≤m ∧ Covers A s k)
      ↔ k<5*m := by
  constructor
  · rintro ⟨s,A,_,_,hl,h⟩
    exact limit hc hm hu hl h
  · intro hk
    exact ⟨_,_,sample_canonical _,sample_finite _,Nat.le_of_eq (line_size hm hu),
      example_of ht hm hu hk⟩

end LangtonsAnt.RangePower.Root.Stride
