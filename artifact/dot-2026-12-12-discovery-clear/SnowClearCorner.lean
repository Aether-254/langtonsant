import SnowClearTight

/-!
# The single opening and a fixed conditional cutoff

Every all-fresh equality prefix of length ≥5 starts RRRL. At
t=4 the next query is at (0,−2) in canonical coordinates. The
four earlier queries form the initial, strict history.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
open Survey Glaze.One

def corner : Row := ⟨[false,false,false,true],14,9,4,[]⟩
def past : List Point := [(0,-1),(1,-1),(1,0),(0,0)]
def start : Pose := ((0,-2),.south)
def Closed (m : Nat) := reject m corner 0 start past=true

variable {s : State} {N i m : Nat}

private theorem early_right (he : 7*N+20≤score s N) (hn : 5≤N) (hi : i<3) :
    readColor s i=false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  have ht : Tail s (i+1) [true] := by
    refine ⟨i,rfl,?_⟩
    intro j hj
    change j<1 at hj
    rw [show j=0 by omega,read_add,Nat.add_zero,ha]
    rfl
  have hx : (⟨[true],16,6,4,[]⟩ : Row)∈table :=
    List.mem_of_getElem? (i:=4) rfl
  have hr := remaining hx ht (N-(i+1))
  change score s (i+1+(N-(i+1)))≤score s (i+1)+16+7*(N-(i+1)) at hr
  rw [Nat.add_sub_of_le (by omega : i+1≤N)] at hr
  have hw := white_step s i
  rw [tick,ha] at hw
  simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero] at hw
  have hw₀ := early s i
  have hs := size s i
  have hs' := size s (i+1)
  unfold score at hr he
  omega

theorem opening (hv : reach s N=N) (he : 7*N+20≤score s N) (hn : 5≤N) :
    Tail s 4 corner.past ∧ score s 4+corner.credit≤7*4+20 ∧
    wordTrace (readColor s) 4=start ∧ History s 4 past := by
  have h0 := early_right he hn (by decide : 0<3)
  have h1 := early_right he hn (by decide : 1<3)
  have h2 := early_right he hn (by decide : 2<3)
  have ht : Tail s 4 [false,false,false,readColor s 3] := by
    have hr := (Tail.empty s).extend.extend.extend.extend
    change Tail s 4 [readColor s 0,readColor s 1,readColor s 2,readColor s 3] at hr
    rwa [h0,h1,h2] at hr
  have h3 : readColor s 3=true := by
    cases hc : readColor s 3 with
    | true => rfl
    | false =>
      rw [hc] at ht
      have hf := (ht.forced (by decide)).1
      rw [fresh_at hv (by omega : 4<N)] at hf
      contradiction
  rw [h3] at ht
  refine ⟨ht,?_,?_,?_⟩
  · have hw := white_step s 3
    rw [tick,h3] at hw
    simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero] at hw
    change white s 4=white s 3 at hw
    have := early s 3
    have := size s 3
    have := size s 4
    change 10*white s 4+reach s 4+14≤7*4+20
    omega
  · simp only [wordTrace,h0,h1,h2,h3]
    rfl
  · intro p hp
    simp only [past,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · refine ⟨3,by decide,?_⟩
      simp only [wordPos,wordTrace,h0,h1,h2]
      rfl
    · refine ⟨2,by decide,?_⟩
      simp only [wordPos,wordTrace,h0,h1]
      rfl
    · refine ⟨1,by decide,?_⟩
      simp only [wordPos,wordTrace,h0]
      rfl
    · exact ⟨0,by decide,rfl⟩

theorem cutoff (hc : Closed m) (hv : reach s N=N) (he : 7*N+20≤score s N)
    (hn : 5≤N) : N<4+m := by
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨hw,hs,hp,hg⟩ := opening hv he hn
  have hx : corner∈table := List.mem_of_getElem? (i:=7) rfl
  have hu := tight hv he hx hw hs hg hh
  unfold Closed at hc
  rw [hp,hc] at hu
  contradiction

theorem marks (hc : Closed 35) (f : FiniteState) (hv : reach f.toState N=N)
    (hn : 39≤N) : 2*N<5*f.black.length+10 := by
  apply Nat.lt_of_not_ge
  intro hh
  have := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have he : 7*N+20≤score f.toState N := by unfold score;omega
  have := cutoff hc hv he (by omega)
  omega

#print axioms opening
#print axioms cutoff
#print axioms marks
end LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
