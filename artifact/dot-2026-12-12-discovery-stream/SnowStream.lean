import SnowCompassFinal

/-!
# A signed quadratic allowance for a concatenation of simple arcs

Only the number of arcs and their total length are retained.
Empty arcs are allowed. The gluing inequality is Cauchy for a
K-piece bound and one further piece, in integer arithmetic.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Stream

def Budget (K V D : Nat) := D*D≤K*(4*V+24*K)
variable {K V D X v d : Nat}

theorem Budget.single (h : D*D≤4*V+24) : Budget 1 V D := by
  simpa only [Budget,Nat.one_mul,Nat.mul_one] using h

theorem Budget.down (h : Budget K V D) (hx : X≤D) : Budget K V X :=
  Nat.le_trans (Nat.mul_le_mul hx hx) h

private theorem product (x y : Nat) : 2*(x*y)≤x*x+y*y := by
  have ge (u v : Nat) (h : u≤v) : 2*(u*v)≤u*u+v*v := by
    have ht := Nat.mul_le_mul_left (v-u) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm v u] at ht
    have := Nat.mul_le_mul_left u h
    have := Nat.mul_le_mul_right v h
    omega
  rcases Nat.le_total x y with h|h
  · exact ge x y h
  · rw [Nat.mul_comm x y,Nat.add_comm];exact ge y x h

theorem Budget.append (h : Budget K V D) (hk : 0<K) (ht : d*d≤4*v+24) :
    Budget (K+1) (V+v) (D+d) := by
  let a := 4*V+24*K
  let b := 4*v+24
  have hb : D*D≤K*a := h
  have hx : 2*(D*d)≤a+K*b := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ hk
    have hh := product D (K*d)
    have he := Nat.mul_le_mul_left (K*K) ht
    change (K*K)*(d*d)≤(K*K)*b at he
    rw [Nat.mul_left_comm D K d,←Nat.mul_left_comm K 2,
      Nat.mul_mul_mul_comm K d K d] at hh
    rw [Nat.mul_add,←Nat.mul_assoc K K b]
    omega
  have hp : (K+1)*(a+b)=K*a+a+K*b+b := by
    rw [Nat.mul_add,Nat.succ_mul,Nat.succ_mul]
    omega
  have he : 4*(V+v)+24*(K+1)=a+b := by unfold a b;omega
  change d*d≤b at ht
  unfold Budget
  rw [he,hp,Nat.add_mul,Nat.mul_add D,Nat.mul_add d,Nat.mul_comm d D]
  omega

theorem Budget.join {x y : Int} (h : Budget K V x.natAbs) (hk : 0<K)
    (ht : y.natAbs*y.natAbs≤4*v+24) :
    Budget (K+1) (V+v) (x+y).natAbs :=
  (h.append hk ht).down (Int.natAbs_add_le _ _)

#print axioms Budget.down
#print axioms Budget.append
#print axioms Budget.join
end LangtonsAnt.Oblique.Clock.Snow.Winding.Stream

/-!
# Breaking at the last repeat

A fresh run is global: its sites have never previously been queried
in the original prefix, even before the start of the run. For the
fresh-only statistic skip each repeat. For the all-read statistic
include that repeat as the first query of the next arc.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Stream
open Survey

def Virgin (s : State) (T m : Nat) := ∀ j, j<m → Survey.fresh s (T+j)=true

def count (s : State) (N : Nat) := N-reach s N+1
def gain (s : State) (N : Nat) : Int := 2*(white s N:Int)-(reach s N:Int)
def allTurns (s : State) (N : Nat) := (orbit s).turns N

variable {s : State} {T m N : Nat}

theorem Virgin.extend (h : Virgin s T m) (he : Survey.fresh s (T+m)=true) :
    Virgin s T (m+1) := by
  intro j hj
  by_cases ht : j<m
  · exact h j ht
  rwa [show j=m by omega]

theorem latest (s : State) (N : Nat) :
    Virgin s 0 N ∨ ∃ T m, N=T+1+m ∧ Survey.fresh s T=false ∧ Virgin s (T+1) m := by
  induction N with
  | zero => exact .inl (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ N ih =>
    cases he : Survey.fresh s N with
    | false => exact .inr ⟨N,0,rfl,he,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | true =>
      rcases ih with h|⟨T,m,rfl,hb,h⟩
      · exact .inl (h.extend (by rwa [Nat.zero_add]))
      · exact .inr ⟨T,m+1,by omega,hb,h.extend he⟩

theorem Virgin.local_simple (h : Virgin s T m) :
    (orbit (run s T)).Simple m := by
  intro i j hi hj he
  change (run (run s T) i).pos=(run (run s T) j).pos at he
  rw [←run_add,←run_add] at he
  exact fresh_iff.mp (h j hj) (T+i) (by omega) he

theorem Virgin.before (h : Virgin s (T+1) m) :
    (orbit (run s T)).Simple (m+1) := by
  intro i j hi hj he
  change (run (run s T) i).pos=(run (run s T) j).pos at he
  rw [←run_add,←run_add] at he
  have hh := h (j-1) (by omega)
  rw [show T+1+(j-1)=T+j by omega] at hh
  exact fresh_iff.mp hh (T+i) (by omega) he

theorem roll (s : State) (T : Nat) :
    allTurns s (T+1)=allTurns s T+weight (readColor s T) := rfl

theorem plus (s : State) (T m : Nat) :
    allTurns s (T+m)=allTurns s T+allTurns (run s T) m := by
  induction m with
  | zero => exact (Int.add_zero _).symm
  | succ m ih => rw [←Nat.add_assoc,roll,ih,roll,read_add,Int.add_assoc]

theorem paid (h : Survey.fresh s T=true) :
    reach s (T+1)=reach s T+1 ∧ gain s (T+1)=gain s T+weight (readColor s T) := by
  have hr : reach s (T+1)=reach s T+1 := by unfold reach;rw [advance,h];rfl
  refine ⟨hr,?_⟩
  unfold gain
  rw [hr,white_step,tick,h]
  cases readColor s T <;> simp [weight] <;> omega

theorem exempt (h : Survey.fresh s T=false) :
    reach s (T+1)=reach s T ∧ gain s (T+1)=gain s T := by
  have hr : reach s (T+1)=reach s T := by unfold reach;rw [advance,h];rfl
  refine ⟨hr,?_⟩
  unfold gain
  rw [hr,white_step,tick,h];rfl

theorem Virgin.clean (h : Virgin s T m) :
    reach s (T+m)=reach s T+m ∧ gain s (T+m)=gain s T+allTurns (run s T) m := by
  induction m with
  | zero => exact ⟨rfl,(Int.add_zero _).symm⟩
  | succ m ih =>
    obtain ⟨hr,hg⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨ht,hw⟩ := paid (h m (by omega))
    rw [←Nat.add_assoc,ht,hw,hr,hg,roll,read_add]
    exact ⟨Nat.add_assoc _ _ _,Int.add_assoc _ _ _⟩

theorem after_return (h : Virgin s (T+1) m) (hb : Survey.fresh s T=false) :
    reach s (T+1+m)=reach s T+m ∧ count s (T+1+m)=count s T+1 ∧
    gain s (T+1+m)=gain s T+allTurns (run s (T+1)) m ∧
    allTurns s (T+1+m)=allTurns s T+allTurns (run s T) (m+1) := by
  obtain ⟨hr,hg⟩ := h.clean
  obtain ⟨ht,hw⟩ := exempt hb
  rw [ht] at hr
  rw [hw] at hg
  refine ⟨hr,?_,hg,?_⟩
  · unfold count
    have := size s T
    omega
  · rw [show T+1+m=T+(m+1) by omega,plus]

theorem two (s : State) (N : Nat) :
    Budget (count s N) (reach s N) (gain s N).natAbs ∧
    Budget (count s N) N (allTurns s N).natAbs := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases latest s N with h|⟨T,m,he,hb,h⟩
    · have hr : reach s N=N := by
        have := h.clean.1
        simpa only [Nat.zero_add,show reach s 0=0 from rfl] using this
      have hs := Compass.absolute (orbit s) (simple hr)
      have ht : gain s N=allTurns s N := by unfold gain allTurns;rw [score hr,hr]
      unfold count
      rw [hr,ht, Nat.sub_self]
      exact ⟨Budget.single hs,Budget.single hs⟩
    · obtain ⟨h₁,h₂⟩ := ih T (by omega)
      have hk : 0<count s T := Nat.zero_lt_succ _
      obtain ⟨hr,hk',hg,ht⟩ := after_return h hb
      rw [he,hr,hk',hg,ht]
      refine ⟨h₁.join hk (Compass.absolute _ h.local_simple),?_⟩
      rw [show T+1+m=T+(m+1) by omega]
      exact h₂.join hk (Compass.absolute _ h.before)

#print axioms latest
#print axioms Virgin.before
#print axioms Virgin.clean
#print axioms after_return
#print axioms two
end LangtonsAnt.Oblique.Clock.Snow.Winding.Stream

/-!
# Interpolating any prefix between no repeats and few repeats

The two signed counts are different: first-ever read colors on
one hand and the actual read stream, with revisits, on the other.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Stream
open Survey

def reads (s : State) (N : Nat) :=
  ((List.range N).filter fun i => !readColor s i).length

theorem all_count (s : State) (N : Nat) :
    allTurns s N=2*(reads s N:Int)-(N:Int) := by
  unfold reads
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [roll,ih,List.range_succ,List.filter_append,List.length_append]
    cases he : readColor s n <;> simp [he,weight] <;> omega

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let K := N-V+1
    let D := (2*(white s N:Int)-(V:Int)).natAbs
    D*D≤K*(4*V+24*K) := (two s N).1

theorem read_colors (s : State) (N : Nat) :
    let K := N-reach s N+1
    let D := (2*(reads s N:Int)-(N:Int)).natAbs
    D*D≤K*(4*N+24*K) := by
  have hh := (two s N).2
  rw [all_count] at hh
  exact hh

theorem initial (s : State) (N B : Nat)
    (hb : reach s N≤white s N+B) :
    let V := reach s N
    let K := N-V+1
    let E := V-2*B
    E*E≤K*(8*B+4*E+24*K) := by
  have hd : reach s N-2*B≤(gain s N).natAbs := by unfold gain;omega
  have hg := (two s N).1.down hd
  let E := reach s N-2*B
  have ht : 4*reach s N+24*count s N ≤ 8*B+4*E+24*count s N := by unfold E;omega
  exact Nat.le_trans hg (Nat.mul_le_mul_left (count s N) ht)

private theorem center {E K B : Nat} (h : E*E≤K*(8*B+4*E+24*K)) :
    (E-2*K)*(E-2*K)≤8*(B*K)+28*(K*K) := by
  by_cases ht : E≤2*K
  · rw [show E-2*K=0 by omega];omega
  have hs : (E-2*K+2*K)*(E-2*K+2*K)≤K*(8*B+4*E+24*K) := by
    rwa [Nat.sub_add_cancel (by omega : 2*K≤E)]
  have he : K*E=K*(E-2*K)+2*(K*K) := by
    rw [←Nat.mul_left_comm K 2,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2*K≤E)]
  rw [Nat.add_mul,Nat.mul_add (E-2*K),Nat.mul_add (2*K),
    Nat.mul_comm (E-2*K) (2*K), Nat.mul_assoc 2 K (E-2*K),Nat.mul_assoc 2 K (2*K),
    Nat.mul_left_comm K 2 K,Nat.mul_add K,Nat.mul_add K,
    Nat.mul_left_comm K 8 B,Nat.mul_left_comm K 4 E,Nat.mul_left_comm K 24 K,
    Nat.mul_comm K B] at hs
  omega

theorem interpolation (s : State) (N : Nat) (ps : List Point)
    (hc : ∀ p, s.board p=true → p∈ps) :
    let V := reach s N
    let K := N-V+1
    let B := ps.length
    (V-2*B-2*K)*(V-2*B-2*K)≤8*(B*K)+28*(K*K) :=
  center (initial s N ps.length (charge hc N))

theorem finite (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    let K := N-V+1
    let B := f.black.length
    (V-2*B-2*K)*(V-2*B-2*K)≤8*(B*K)+28*(K*K) :=
  interpolation f.toState N f.black (fun _ h => of_decide_eq_true h)

#print axioms all_count
#print axioms first_colors
#print axioms read_colors
#print axioms initial
#print axioms interpolation
#print axioms finite
end LangtonsAnt.Oblique.Clock.Snow.Winding.Stream
