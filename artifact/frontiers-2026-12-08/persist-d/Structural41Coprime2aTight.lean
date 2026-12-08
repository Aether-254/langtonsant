import Structural40Coprime2a

set_option linter.unusedVariables false

namespace LangtonsAnt.Structural41Coprime2aTight
open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1
open Structural40Coprime2a (bezout_positive bezout_nat)

theorem doubled_gcd {a b : Int} (hb : 2 ≤ b) (h2 : 2*b < a)
    (hg : Int.gcd a b = 1) :
    (Int.gcd (a-b) (2*b) : Int) = 1 ∨ (Int.gcd (a-b) (2*b) : Int) = 2 := by
  let g : Int := Int.gcd (a-b) (2*b)
  have hd : g ∣ a-b := Int.gcd_dvd_left _ _
  have he : g ∣ 2*b := Int.gcd_dvd_right _ _
  obtain ⟨k,j,hk⟩ := bezout_positive (by omega : 0 ≤ a) (by omega : 0 ≤ b) hg
  have hdiv : g ∣ 2 := by
    have muldiv {z : Int} (hz : g ∣ z) (c : Int) : g ∣ z*c := by
      obtain ⟨u,hu⟩ := hz
      exact ⟨u*c, by rw [hu,Int.mul_assoc]⟩
    have h := Int.dvd_add (muldiv hd (2*k)) (muldiv he (j+k))
    have eq : (a-b)*(2*k)+(2*b)*(j+k) = 2 := by
      have := congrArg (fun z : Int => 2*z) hk
      simp only [Int.mul_add, Int.sub_mul] at *
      simp only [Int.mul_left_comm, Int.mul_assoc] at *
      omega
    rwa [eq] at h
  have hp : 0 < g := by
    dsimp [g]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (2*b) (by omega : a-b ≠ 0)
  have := Int.le_of_dvd (by omega : (0:Int)<2) hdiv
  change g = 1 ∨ g = 2
  omega

theorem rank_nonzero {v m k j q : Int} (hk : v*k+m*j=1)
    (hm : 0 < m) (hq : -m < q ∧ q < 0) : 0 < (-k*q)%m := by
  have hn := Int.emod_nonneg (-k*q) (by omega : m ≠ 0)
  by_cases hz : (-k*q)%m=0
  · have hd : m ∣ -k*q := Int.dvd_of_emod_eq_zero hz
    have hd' : m ∣ v*(-k*q) := by
      obtain ⟨r,hr⟩ := hd
      exact ⟨v*r, by rw [hr]; simp only [Int.mul_left_comm]⟩
    have he : v*(-k*q)+q=m*(j*q) := by
      have hh := congrArg (fun z : Int => z*q) hk
      simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hh
      simp only [Int.neg_mul, Int.mul_neg]
      omega
    have hdq : m ∣ q := (Int.dvd_add_right hd').mp ⟨j*q,he⟩
    have := Int.le_of_dvd (by omega : 0 < -q) (Int.dvd_neg.mpr hdq)
    omega
  · omega

theorem lifted_potential_exists {a b : Int} (hb : 2 ≤ b) (h2 : 2*b < a)
    (hg : Int.gcd a b = 1) : ∃ f : Int → Int,
      (∀ r, f (r+2*b)=f r) ∧
      (∀ r, 0 ≤ r → r ≤ b-1 → f (r+a-b)=f r+1) ∧
      (∀ r, f (r+a-b) ≤ f r+1) := by
  let g : Int := Int.gcd (a-b) (2*b)
  have hcases : g=1 ∨ g=2 := doubled_gcd hb h2 hg
  have gp : 0 < g := by omega
  obtain ⟨v,hv⟩ := Int.gcd_dvd_left (a-b) (2*b)
  obtain ⟨m,hm⟩ := Int.gcd_dvd_right (a-b) (2*b)
  change a-b=g*v at hv
  change 2*b=g*m at hm
  obtain ⟨k,j,hk⟩ := bezout_nat (a-b).natAbs (2*b).natAbs
  have ha' : ((a-b).natAbs : Int)=a-b := (Int.eq_natAbs_of_nonneg (by omega)).symm
  have hb' : ((2*b).natAbs : Int)=2*b := (Int.eq_natAbs_of_nonneg (by omega)).symm
  rw [ha',hb'] at hk
  change (a-b)*k+(2*b)*j=g at hk
  have hk' : v*k+m*j=1 := by
    rw [hv,hm] at hk
    have he : g*(v*k+m*j)=g*1 := by
      simpa only [Int.mul_add, Int.mul_assoc, Int.mul_one] using hk
    exact Int.eq_of_mul_eq_mul_left (by omega : g ≠ 0) he
  have mp : 0 < m := by rcases hcases with h | h <;> rw [h] at hm <;> omega
  let f : Int → Int := fun r => -((-k*((r-b)/g))%m)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro r
    have he : (r+2*b-b)/g = (r-b)/g+m := by
      rcases hcases with h | h <;> rw [h] at hm ⊢ <;> omega
    dsimp [f]
    rw [he, Int.mul_add, Int.add_mul_emod_self_right]
  · intro r hlo hhi
    have hq : -m < (r-b)/g ∧ (r-b)/g < 0 := by
      rcases hcases with h | h <;> rw [h] at hm ⊢ <;> omega
    have he : (r+a-b-b)/g=(r-b)/g+v := by
      rcases hcases with h | h <;> rw [h] at hv ⊢ <;> omega
    have hp := rank_nonzero hk' mp hq
    have hlt := Int.emod_lt_of_pos (-k*((r-b)/g)) mp
    have alg : -k*((r-b)/g+v)=(-k*((r-b)/g)-1)+m*j := by
      simp only [Int.mul_add, Int.neg_mul]
      rw [Int.mul_comm k v]
      omega
    dsimp [f]
    rw [he,alg,Int.add_mul_emod_self_left]
    have modsub : (-k*((r-b)/g)-1)%m = ((-k*((r-b)/g))%m-1)%m := by
      simp only [Int.sub_emod,Int.emod_emod]
    rw [modsub]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · intro r
    have he : (r+a-b-b)/g=(r-b)/g+v := by
      rcases hcases with h | h <;> rw [h] at hv ⊢ <;> omega
    have alg : -k*((r-b)/g+v)=(-k*((r-b)/g)-1)+m*j := by
      simp only [Int.mul_add, Int.neg_mul]
      rw [Int.mul_comm k v]
      omega
    have modsub : (-k*((r-b)/g)-1)%m = ((-k*((r-b)/g))%m-1)%m := by
      simp only [Int.sub_emod,Int.emod_emod]
    have hn := Int.emod_nonneg (-k*((r-b)/g)) (by omega : m ≠ 0)
    have hlt := Int.emod_lt_of_pos (-k*((r-b)/g)) mp
    dsimp [f]
    rw [he,alg,Int.add_mul_emod_self_left,modsub]
    by_cases hp : 0 < (-k*((r-b)/g))%m
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have hn' := Int.emod_nonneg (((-k*((r-b)/g))%m)-1) (by omega : m ≠ 0)
      omega

def S (a b : Int) (s : Int × Direction) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ 2*a-1 ∧
  match s.2 with
  | .east => a ≤ s.1
  | .west => s.1 ≤ a-1
  | .north => s.1 ≤ a-1+b ∨ a+b ≤ s.1
  | .south => s.1 ≤ a-1-b ∨ a-b ≤ s.1

def X (a b : Int) (f : Int → Int) (L : Int) : Direction → Int
  | .east => f (L-a)
  | .west => f (L+b)-1
  | .north => if a+b ≤ L then f (L-b-a) else f L-1
  | .south => if a-b ≤ L then f (L+b-a) else f L-1

theorem closure {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (h2 : 2*b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 2*a-1) :
    S a b (succPQ a b s c) := by
  rcases s with ⟨L,d⟩
  cases d <;> cases c <;>
    simp_all [S,succPQ,lamPQ,turn,Direction.left,Direction.right] <;> omega

theorem recurrence {a b : Int} {f : Int → Int} {s : Int × Direction} {c : Bool}
    (hshort : ∀ t, f (t+2*b)=f t)
    (hlong : ∀ t, 0 ≤ t → t ≤ b-1 → f (t+a-b)=f t+1)
    (hweak : ∀ t, f (t+a-b) ≤ f t+1)
    (hb : 0 < b) (h2 : 2*b < a) (hs : S a b s)
    (hl : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 2*a-1) :
    X a b f (succPQ a b s c).1 (succPQ a b s c).2 ≥
      X a b f s.1 s.2 + (u34 (turn c s.2)).1 := by
  rcases s with ⟨L,d⟩
  cases d <;> cases c <;>
    simp_all [S,succPQ,lamPQ,turn,Direction.left,Direction.right,X,u34] <;>
    (try split) <;> (try simp_all [← Int.sub_eq_add_neg]) <;> try omega
  · have he : L-a+b=(L-b-a)+2*b := by omega
    rw [he,hshort]
    omega
  · have hh := hweak (L-a+b)
    have he : L-a+b+a-b=L := by omega
    rw [he] at hh
    omega
  · have he : L-a+b=L+b-a := by omega
    rw [he]
    omega
  · have hh := hlong (L+b-a) (by omega) (by omega)
    have he : L+b-a+a-b=L := by omega
    rw [he] at hh
    omega
  · have he : L+b=(L-b)+2*b := by omega
    rw [he,hshort]
    omega

theorem no_drift_of_depth {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} (hb : 2 ≤ b) (h2 : 2*b < a)
    (hg : Int.gcd a b = 1)
    (hper : wordTrace w (n0+P) =
      (addPoint (b,-a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a b (wordPos w n0) = M)
    (hmax : ∀ m, lvl a b (wordPos w m) ≤ M)
    (hmin : ∀ m, M-(2*a-1) ≤ lvl a b (wordPos w m)) : False := by
  obtain ⟨f,hf,hfl,hfw⟩ := lifted_potential_exists hb h2 hg
  have hleg (n : Nat) :
      0 ≤ (sigmaPQ a b (2*a-1) w M n0 n).1 ∧
      (sigmaPQ a b (2*a-1) w M n0 n).1 ≤ 2*a-1 := by
    have := hmin (n0+n)
    have := hmax (n0+n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, S a b (sigmaPQ a b (2*a-1) w M n0 n) := by
    intro n
    induction n with
    | zero =>
      simp only [sigmaPQ,Nat.add_zero,hlev0,hdir0,S]
      omega
    | succ n ih =>
      rw [sigmaPQ_succ]
      apply closure (by omega) h2 ih
      rw [← sigmaPQ_succ]
      exact hleg (n+1)
  have hstep (n : Nat) :
      X a b f (sigmaPQ a b (2*a-1) w M n0 (n+1)).1
        (sigmaPQ a b (2*a-1) w M n0 (n+1)).2 ≥
      X a b f (sigmaPQ a b (2*a-1) w M n0 n).1
        (sigmaPQ a b (2*a-1) w M n0 n).2 +
      ((wordPos w (n0+n+1)).1 - (wordPos w (n0+n)).1) := by
    have hr := recurrence (c := w (n0+n)) hf hfl hfw (by omega) h2 (hmem n)
      (by rw [← sigmaPQ_succ]; exact hleg (n+1))
    have hp : wordPos w (n0+n+1) =
        move (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2) := rfl
    have hd := congrArg Prod.fst
      (subPoint_move_u (wordPos w (n0+n)) (turn (w (n0+n)) (wordTrace w (n0+n)).2))
    simp only [subPoint] at hd
    rw [sigmaPQ_succ]
    simpa only [sigmaPQ,hp,hd] using hr
  have ht : ∀ n, X a b f (sigmaPQ a b (2*a-1) w M n0 n).1
      (sigmaPQ a b (2*a-1) w M n0 n).2 ≥
      X a b f (2*a-1) .east + (wordPos w (n0+n)).1 - (wordPos w n0).1 := by
    intro n
    induction n with
    | zero =>
      simp only [sigmaPQ,Nat.add_zero,hdir0,hlev0]
      have he : M-(M-(2*a-1))=2*a-1 := by omega
      rw [he]
      omega
    | succ n ih =>
      have := hstep n
      simp only [Nat.add_assoc] at *
      omega
  have hp := congrArg Prod.fst hper
  change wordPos w (n0+P)=addPoint (b,-a) (wordPos w n0) at hp
  have hd := congrArg Prod.snd hper
  have hl : lvl a b (wordPos w (n0+P))=M := by
    rw [hp,lvl_addPoint,hlev0]
    simp only [lvl,Int.mul_neg,Int.mul_comm b a]
    omega
  have htP := ht P
  simp only [sigmaPQ,hd,hdir0,hl] at htP
  have he : M-(M-(2*a-1))=2*a-1 := by omega
  rw [he] at htP
  have hx := congrArg Prod.fst hp
  simp only [addPoint] at hx
  omega

theorem coprime_depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 2 ≤ b) (h2 : 2*b < a) (hg : Int.gcd a b = 1)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b,-a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    2*a ≤ H := by
  by_cases hlt : H < 2*a
  · exfalso
    obtain ⟨n0,_,hlev0,hdir0,hmax⟩ :=
      top_phase_east_exists (by omega : 0 < b) (by omega) h hdrift hMex hmaxP
    have hmin : ∀ m, M-(2*a-1) ≤ lvl a b (wordPos (repeatWord P w) m) := by
      intro m
      have := hH m
      omega
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth hb h2 hg hper hdir0 hlev0 hmax hmin
  · omega

#print axioms doubled_gcd
#print axioms rank_nonzero
#print axioms lifted_potential_exists
#print axioms closure
#print axioms recurrence
#print axioms no_drift_of_depth
#print axioms coprime_depth_bound

end LangtonsAnt.Structural41Coprime2aTight
