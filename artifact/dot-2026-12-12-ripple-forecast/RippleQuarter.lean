import RippleMatrix

/-!
# Quarter phases in an integer frame

Every two steps change each Cartesian coordinate by one in absolute
value. Thus every integer linear form has a fixed parity on each
phase modulo four. If its two coefficients have opposite parity then
its parity flips every two steps.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {U T P W s : Nat} {v : Point} {L : Int}

theorem double_parity (A B : Int) (p : Point) (d : Direction) (c : Bool) :
    plane A B (move (move p d) (turn c d))%2=(plane A B p+A+B)%2 := by
  cases d <;> cases c <;>
    simp [plane,move,turn,Direction.left,Direction.right,Int.mul_add,Int.mul_sub] <;> omega

theorem second_parity (A B : Int) (a : State) (n : Nat) :
    plane A B (run a (n+2)).pos%2=(plane A B (run a n).pos+A+B)%2 :=
  double_parity A B (run a n).pos (run a (n+1)).dir (readColor a (n+1))

theorem quarter_parity (A B : Int) (a : State) {i j : Nat} (h : i%4=j%4) :
    plane A B (run a i).pos%2=plane A B (run a j).pos%2 := by
  have hh (n : Nat) : plane A B (run a n).pos%2=plane A B (run a (n%4)).pos%2 := by
    obtain ⟨r,d,hr,he⟩ : ∃ r d, r=n%4 ∧ n=r+4*d := ⟨n%4,n/4,rfl,by omega⟩
    rw [←hr,he]
    clear hr he
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ := second_parity A B a (r+4*d)
      have h₂ := second_parity A B a (r+4*d+2)
      rw [show r+4*d.succ=r+4*d+2+2 by omega]
      omega
  rw [hh i,hh j,h]

theorem Profile.even (h : Profile a U) (hr : HighwayFrom a T P v) :
    v.1%2=0 ∧ v.2%2=0 := by
  have hh : (T+P)%4=T%4 := by have := h.physical hr;omega
  have h₁ := quarter_parity 1 0 a hh
  have h₂ := quarter_parity 0 1 a hh
  simp only [(hr T (Nat.le_refl T)).1,plane,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add]
    at h₁ h₂
  omega

def Inside (a : State) (T P : Nat) (F : Frame) (L : Int) (W : Nat) :=
  ∀ i, i<P → L≤F.height (run a (T+i)).pos ∧ F.height (run a (T+i)).pos≤L+W

def tint (a : State) (U : Nat) (F : Frame) (L : Int) :=
  ((F.height (run a U).pos-L)%2).toNat

theorem Profile.quota (h : Profile a U) (hr : HighwayFrom a T P v) (hp : 0<P)
    {F : Frame} (hs : 0<s) (hv : v=F.shift (2*s)) (hh : Inside a T P F L W) (b : Nat) :
    share 4 b*(P/104)≤s*rows W (tint a (U+b) F L) := by
  let r := F.lane (run a (U+b)).pos%2
  have hr₀ : r=0 ∨ r=1 := by unfold r;omega
  have align (i : Nat) (hi : (offset104 U T+i)%4=b) : (T+i)%4=(U+b)%4 := by
    unfold offset104 at hi;omega
  subst v
  refine h.tariff_sub hr hp (m:=4) (by decide) b F.height
    (fun p => Frame.compressed s r (F.lane p)) (F.lift_compressed hs hr₀) ?_ hh ?_
  · intro i _ hi
    have ht : F.lane (run a (T+i)).pos%2=r := quarter_parity F.C F.E a (align i hi)
    rw [Frame.compressed,ite_eq_left ht,Int.add_zero]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  · intro i _ hi
    have ht : F.height (run a (T+i)).pos%2=F.height (run a (U+b)).pos%2 :=
      quarter_parity F.A F.B a (align i hi)
    unfold tint
    omega

end LangtonsAnt.Ripple.Fibre
