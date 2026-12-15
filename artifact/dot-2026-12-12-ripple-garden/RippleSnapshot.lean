import RippleCanopy

namespace LangtonsAnt.Ripple.Garden

def w := readColor stem

def novel (i : Nat) := decide (wordPos w i∉roll w i)

def arrivals : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => if novel i then i :: arrivals n (i+1) else arrivals n (i+1)

structure Snapshot where
  p : Point
  d : Direction
  sites : List Point
  hits : List Nat

def scan : Nat → Nat → Point → Direction → List Point → Snapshot
  | 0,_,p,d,L => ⟨p,d,L,[]⟩
  | n+1,i,p,d,L =>
    let e := turn (coded (8+i)) d
    if p∈L then scan n (i+1) (move p e) e L else
    let c := scan n (i+1) (move p e) e (p::L)
    {c with hits:=i::c.hits}

theorem next_pos (i : Nat) : wordPos w i=(run stem i).pos :=
  wordPos_reads stem_pos stem_dir i

theorem scan_eq (n i : Nat) :
    scan n i (run stem i).pos (run stem i).dir (roll w i) =
      ⟨(run stem (i+n)).pos,(run stem (i+n)).dir,roll w (i+n),arrivals n i⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scan,code_eq,←stem_read,arrivals,novel,next_pos]
    have he := ih (i+1)
    rw [show i+1+n=i+(n+1) by omega,roll,next_pos] at he
    by_cases h : (run stem i).pos∈roll w i
    · simp only [h,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte] at he ⊢
      exact he
    · simp only [h,not_false_eq_true,decide_true,↓reduceIte] at he ⊢
      simp only [run_succ,step,readColor] at he ⊢
      rw [he]

theorem step_length (i : Nat) :
    (roll w (i+1)).length=(roll w i).length+(if novel i then 1 else 0) := by
  rw [roll,novel]
  by_cases h : wordPos w i∈roll w i <;> simp [h]

theorem count_hits (n i : Nat) :
    (roll w (i+n)).length=(roll w i).length+(arrivals n i).length := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show i+(n+1)=i+1+n by omega,ih,step_length,arrivals]
    cases novel i <;> simp <;> omega

def initial : List Point := [(1,0),(-2,-1),(-3,-1),(-3,0),(-4,0),(-4,1),(-3,5),(-3,1),(-3,2),(-3,3),(-3,4),(-2,4),(-1,6),(-2,6),(-2,5),(0,5),(-1,5),(-1,4),(1,3),(1,4),(0,4),(-2,3),(0,2),(0,3),(-1,3),(-1,2),(-2,2),(0,1),(-2,0),(-2,1),(-1,1),(-1,0),(0,0)]
def timetable : List Nat := [86,87,88,100,101,102,105,111,118,119,120,128,129,130,133,134,135,143,144,145,148,162]

end LangtonsAnt.Ripple.Garden
