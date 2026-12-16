import SnowOne

/-!
# The opening square and a self-avoiding tariff

The four turns at indices 0 through 3 have to be right turns
for any prefix whose score exceeds 7n+20. The next observation,
at time 4, is therefore already a revisit. No new table is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Square
open Survey

variable {n i : Nat} {s : State} {x : Row}

private theorem size (s : State) (n : Nat) : reach s n≤n := by
  have h := (gap s 0 n).2
  simpa only [Nat.zero_add,show reach s 0=0 from rfl] using h

private theorem reset (hx : x∈Glaze.table) (ht : Tail s (i+1) x.past)
    (hl : readColor s i=true) (hi : i<n) (hc : x.credit+4*i≤26) :
    10*white s n+reach s n≤7*n+20 := by
  have hr := Glaze.One.remaining hx ht (n-(i+1))
  rw [Nat.add_sub_of_le hi] at hr
  have hw := white_step s i
  rw [tick,hl] at hw
  simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero] at hw
  have hw₀ := early s i
  have hs := size s i
  have hs' := size s (i+1)
  unfold Glaze.One.score at hr
  omega

private theorem three (h : 7*n+20<10*white s n+reach s n)
    (hn : 5<n) (hi : i<3) : readColor s i=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have ht : Tail s (i+1) [true] := by
    refine ⟨i,rfl,?_⟩
    intro j hj
    change j<1 at hj
    rw [show j=0 by omega,read_add,Nat.add_zero,he]
    rfl
  have hx : (⟨[true],16,6,4,[]⟩ : Row)∈Glaze.table :=
    List.mem_of_getElem? (i:=4) rfl
  exact Nat.not_le_of_lt h (reset hx ht he (by omega) (by change 16+4*i≤26;omega))

theorem forced (h : 7*n+20<10*white s n+reach s n) :
    5<n ∧ (∀ i, i<4 → readColor s i=false) ∧
      Survey.fresh s 4=false ∧ readColor s 4=true ∧ reach s n+1≤n := by
  have hn : 5<n := by
    have := early s n
    have := size s n
    omega
  have ht : Tail s 4 [false,false,false,readColor s 3] := by
    have hr := (Tail.empty s).extend.extend.extend.extend
    change Tail s 4 [readColor s 0,readColor s 1,readColor s 2,readColor s 3] at hr
    rw [three h hn (by decide : 0<3),three h hn (by decide : 1<3),
      three h hn (by decide : 2<3)] at hr
    exact hr
  have he : readColor s 3=false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    rw [hc] at ht
    have hx : (⟨[false,false,false,true],14,9,4,[]⟩ : Row)∈Glaze.table :=
      List.mem_of_getElem? (i:=7) rfl
    exact Nat.not_le_of_lt h (reset hx ht hc (by omega) (by decide))
  rw [he] at ht
  obtain ⟨hf,hc⟩ := ht.forced (by decide)
  have hv : reach s 5=reach s 4 := by
    unfold reach
    rw [advance s _ 4,hf]
    rfl
  have hg := (gap s 5 (n-5)).2
  rw [Nat.add_sub_of_le (by omega : 5≤n)] at hg
  have := size s 4
  refine ⟨hn,?_,hf,hc,by omega⟩
  intro i hi
  by_cases ha : i<3
  · exact three h hn ha
  rw [show i=3 by omega,he]

theorem simple (hv : reach s n=n) : 5*white s n≤3*n+10 := by
  by_cases h : 7*n+20<10*white s n+reach s n
  · have := (forced h).2.2.2.2
    omega
  omega

theorem marks (f : FiniteState) (hv : reach f.toState n=n) :
    2*n≤5*f.black.length+10 := by
  have := simple hv
  have := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  omega

def hook : FiniteState := ⟨[(0,-1),(-1,-1)],(0,0),.north⟩

set_option maxHeartbeats 1800000 in
theorem ten : hook.black.Nodup ∧ hook.black.length=2 ∧
    reach hook.toState 10=10 ∧ white hook.toState 10=8 := by
  decide +kernel

theorem exact_constant (c : Nat) :
    (∀ s : State, ∀ n, reach s n=n → 5*white s n≤3*n+c) ↔ 10≤c := by
  constructor
  · intro h
    have := h hook.toState 10 ten.2.2.1
    rw [ten.2.2.2] at this
    omega
  · intro h a j hv
    have := simple hv
    omega

#print axioms forced
#print axioms simple
#print axioms marks
#print axioms ten
#print axioms exact_constant
end LangtonsAnt.Oblique.Clock.Snow.Square
