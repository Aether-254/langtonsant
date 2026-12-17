import SnowHarborMix
import SnowEnvelope
import SnowRebateFinal

/-!
# The dense-mark envelope, with an explicit finite remainder

The lower witness has exactly B initial black sites even when
the observation is shortened. Truncation never changes that
initial board. No continuation of the walk is prescribed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
open Survey Winding

def base (B N : Nat) := min N ((2*N+2*B+2)/3)

theorem truncate (s : State) (n m : Nat) : reach s m≤reach s n+(m-n) := by
  rcases Nat.le_total n m with h|h
  · have := (Survey.gap s n (m-n)).2
    rw [Nat.add_sub_of_le h] at this
    exact this
  have := (Survey.gap s m (n-m)).1
  rw [Nat.add_sub_of_le h] at this
  omega

theorem small (B N : Nat) (h : N≤2*B+8) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      base B N≤reach f.toState N := by
  unfold base
  by_cases hn : N≤2*B+2
  · obtain ⟨f,hd,hb,_,hv⟩ := Spiral.full_prefix (B:=B) (n:=N)
      (by rw [Nat.sub_eq_zero_of_le (by omega : N≤2*B+3),Nat.zero_mul];omega)
    exact ⟨f,hd,hb,by omega⟩
  by_cases hz : B=0
  · subst B
    have hh := truncate finiteBlank.toState N 8
    rw [witnesses.1] at hh
    exact ⟨finiteBlank,by decide,rfl,by omega⟩
  by_cases ho : B=1
  · subst B
    have hh := truncate notch.toState N 11
    rw [witnesses.2] at hh
    exact ⟨notch,by decide,rfl,by omega⟩
  obtain ⟨f,hd,hb,_,hv⟩ := Spiral.full_prefix (B:=B) (n:=2*B+6)
    (by rw [show 2*B+6-(2*B+3)=3 by omega];omega)
  have hh := truncate f.toState N (2*B+6)
  exact ⟨f,hd,hb,by omega⟩

theorem lower (B N : Nat) (h : N≤8*B+8) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      base B N≤reach f.toState N := by
  by_cases hn : N≤2*B+8
  · exact small B N hn
  let k := (N-(2*B+3))/6
  let m := B-k
  have hk : 0<k ∧ k≤B ∧ 6*k+2*B+3≤N ∧ N≤6*k+2*B+8 := by unfold k;omega
  obtain ⟨f,hd,hb,hv,_⟩ := mixed k m hk.1
  have hh := truncate f.toState N (8*k+2*m+8)
  unfold m at *
  unfold base
  exact ⟨f,hd,by omega,by omega⟩

theorem upper_active (s : State) (N B : Nat) (h : reach s N≤white s N+B) :
    let V := reach s N
    let Z := 3*(V-base B N)-8
    2*(Z*Z)≤40*V+175*N+730 := by
  have hv := size s N
  have ht :
      3*(reach s N-base B N)-8 ≤
        (2*(white s N:Int)-(reach s N:Int)).natAbs-2*(N-reach s N)-8 := by
    unfold base
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht ht)) (Rebate.square s N)

theorem upper (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    let Z := 3*(V-base f.black.length N)-8
    2*(Z*Z)≤215*N+730 := by
  have hg := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have hh := upper_active f.toState N f.black.length hg
  have := size f.toState N
  dsimp only at hh ⊢
  omega

theorem envelope (B N : Nat) (h : N≤8*B+8) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      base B N≤reach f.toState N ∧
      ∀ g : FiniteState, g.black.length=B →
        let Z := 3*(reach g.toState N-reach f.toState N)-8
        2*(Z*Z)≤215*N+730 := by
  obtain ⟨f,hd,hb,hv⟩ := lower B N h
  refine ⟨f,hd,hb,hv,?_⟩
  intro g hg
  have hh := upper g N
  rw [hg] at hh
  have ht : 3*(reach g.toState N-reach f.toState N)-8 ≤
            3*(reach g.toState N-base B N)-8 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht ht)) hh

#print axioms truncate
#print axioms small
#print axioms lower
#print axioms upper_active
#print axioms upper
#print axioms envelope
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor

/-!
# The square-root order cannot be removed from this baseline

Choose the all-fresh spiral of size k=3j+1. Its difference
from the dense-mark baseline is exactly 2j+1. This is a
family of different finite boards, not a statement about the
asymptotic behavior of a fixed initial condition.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
open Survey

theorem deviation (j : Nat) :
    ∃ f : FiniteState, ∃ N, f.black.Nodup ∧ N≤8*f.black.length+8 ∧
      reach f.toState N=N ∧
      reach f.toState N=base f.black.length N+(2*j+1) ∧
      N≤5*((2*j+1)*(2*j+1)) := by
  let k := 3*j+1
  obtain ⟨f,hd,hb,_,hv,_⟩ := Spiral.family k
  rw [Nat.mul_assoc 2 k k] at hv
  have sq (a : Nat) : (a*j+1)*(a*j+1)=a*(a*(j*j))+2*(a*j)+1 := by
    rw [Nat.succ_mul (a*j) (a*j+1),Nat.mul_succ (a*j) (a*j),
      Nat.mul_assoc a j (a*j),Nat.mul_left_comm j a j]
    omega
  have hk : k*k=3*(3*(j*j))+2*(3*j)+1 := sq 3
  have hh := sq 2
  refine ⟨f,2*(k*k)+2,hd,?_,hv,?_,?_⟩
  all_goals unfold k at *
  · omega
  · unfold base;omega
  omega

theorem unbounded (C : Nat) :
    ∃ f : FiniteState, ∃ N, f.black.Nodup ∧ N≤8*f.black.length+8 ∧
      base f.black.length N+C<reach f.toState N := by
  obtain ⟨f,N,hd,hn,_,hv,_⟩ := deviation C
  exact ⟨f,N,hd,hn,by omega⟩

#print axioms deviation
#print axioms unbounded
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor

/-!
# Positive square-root excess throughout the open density interval

A k-elbow rail meets the gate with a deterministic time saving.
The count of marks assigned to that rail is rounded up so that
at most five queries are truncated. All of the remaining marks
are assigned to the staircase in the original finite seed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
open Survey Winding

theorem budget_fit (k : Nat) :
    6*budget k+3≤11*k+3*(k*k)+k+12 := by
  cases k with
  | zero => decide
  | succ k =>
    unfold budget spend
    rw [Nat.add_sub_cancel,Nat.succ_mul k (k+1),Nat.mul_succ k k]
    omega

theorem lift (k B N : Nat)
    (lo : 2*B+3*(k*k)+k+12≤N) (hi : N+11*k≤8*B+8) :
    ∃ f : FiniteState, ∃ n, f.black.Nodup ∧ f.black.length=B ∧
      N≤n ∧ n≤N+5 ∧ 3*reach f.toState n=2*n+2*B+k+5 ∧
      (∀ z∈f.black, Seen f.toState n z) ∧ 2*N+2*B+k≤3*reach f.toState N := by
  let b := (N+11*k-(2*B+3))/6
  have hc : budget k≤b ∧ b≤B ∧ 6*b+2*B+3≤N+11*k ∧ N+11*k≤6*b+2*B+8 := by
    have := budget_fit k
    unfold b
    omega
  obtain ⟨f,n,hd,hb,hn,hv,he,hu⟩ := turnmix k b (B-b) hc.1
  have hh := truncate f.toState N n
  exact ⟨f,n,hd,by omega,by omega,by omega,by omega,hu,by omega⟩

def scale (k : Nat) := 16*(k*k)

theorem interior (b t k : Nat) (lo : 2*b<t) (hi : t<8*b) (hk : 0<k) :
    let B := scale k*b
    let N := scale k*t
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      2*N+2*B+k≤3*reach f.toState N := by
  have hs : 3*(k*k)+k+12≤scale k ∧ 11*k≤scale k+8 := by
    have ht := Nat.mul_le_mul_left k (show 1≤k from hk)
    rw [Nat.mul_one] at ht
    unfold scale
    omega
  have ha := Nat.mul_le_mul_left (scale k) (show 2*b+1≤t from lo)
  have hb := Nat.mul_le_mul_left (scale k) (show t+1≤8*b from hi)
  rw [Nat.mul_succ,Nat.mul_left_comm _ 2 b] at ha
  rw [Nat.mul_succ,Nat.mul_left_comm _ 8 b] at hb
  obtain ⟨f,_,hd,he,_,_,_,_,hv⟩ := lift k (scale k*b) (scale k*t) (by omega) (by omega)
  exact ⟨f,hd,he,hv⟩

theorem edge_low (f : FiniteState) (N : Nat) (h : N=8*f.black.length) :
    3*reach f.toState N≤2*N+2*f.black.length+6 := by
  have := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  omega

theorem edge_high (f : FiniteState) (N : Nat) (h : N=2*f.black.length) :
    3*reach f.toState N≤2*N+2*f.black.length := by
  have := size f.toState N
  omega

#print axioms budget_fit
#print axioms lift
#print axioms interior
#print axioms edge_low
#print axioms edge_high
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor
