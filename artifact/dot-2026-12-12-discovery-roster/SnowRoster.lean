import SnowThree
import SnowFourteen

/-!
# Complete score-equality roster with at most three revisits

Here V counts distinct queries, W the distinct initially white
queries, and n−V counts all revisit times, with multiplicities.
The query interval is [0,n). There is no finite support hypothesis
in the upper bound or in its exact unrestricted characterization.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Crest
open Survey

variable {n V W k B : Nat} {s : State}

def Matches (s : State) (n V W : Nat) : Prop :=
  reach s n=V ∧ white s n=W ∧ 10*W+V=7*n+23 ∧ n≤V+3

def Roster (n V W : Nat) : Prop :=
  (∃ k, k≤5 ∧ n=11+5*k ∧ V=10+5*k ∧ W=9+3*k) ∨
  (∃ k, k≤6 ∧ n=19+5*k ∧ V=16+5*k ∧ W=14+3*k)

theorem necessary (h : Matches s n V W) : Roster n V W := by
  obtain ⟨rfl,rfl,he,hr⟩ := h
  have hs : 7*n+23≤Glaze.One.score s n := Nat.le_of_eq he.symm
  have ht := Glaze.One.cutoff50 hs hr
  have hb := Snow.bound s n
  have hm := (gap s 0 n).2
  rw [Nat.zero_add,show reach s 0=0 from rfl] at hm
  let j := 5*n+17-8*white s n
  by_cases hu : n≤reach s n+1
  · have := Glaze.One.cutoff hs hu
    left
    refine ⟨j,?_,?_,?_,?_⟩ <;> unfold j <;> omega
  · right
    refine ⟨j,?_,?_,?_,?_⟩ <;> unfold j <;> omega

private theorem build (h : Offsets.Hit B k)
    (hn : n+11*k=8*B+3) (hv : V+7*k=6*B+4)
    (hw : W+B=V) (hr : n≤V+3) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length+W=V ∧ Matches f.toState n V W := by
  obtain ⟨f,hd,hb,m,ht,he⟩ := h
  rw [show m=n by omega] at he
  have hh := Glaze.bound f.toState n
  have hc := Snow.charge (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) n
  exact ⟨f,hd,by omega,by omega,by omega,by omega,hr⟩

theorem construct (h : Roster n V W) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length+W=V ∧ Matches f.toState n V W := by
  rcases h with ⟨k,hk,rfl,rfl,rfl⟩|⟨k,hk,rfl,rfl,rfl⟩
  · apply build (k:=k) (B:=2*k+1)
    · exact (Offsets.first_six hk).mpr (by omega)
    all_goals omega
  · apply build (k:=k) (B:=2*k+2)
    · exact (Offsets.first_seven hk).mpr ⟨by omega,fun _ => by omega⟩
    all_goals omega

theorem finite_iff :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length+W=V ∧ Matches f.toState n V W) ↔
      Roster n V W := by
  exact ⟨fun ⟨_,_,_,h⟩ => necessary h,construct⟩

theorem all_iff : (∃ s, Matches s n V W) ↔ Roster n V W := by
  refine ⟨fun ⟨_,h⟩ => necessary h,?_⟩
  intro h
  obtain ⟨f,_,_,ht⟩ := construct h
  exact ⟨f.toState,ht⟩

theorem one (h : Matches s n V W) (hr : n≤V+1) : n≤36 := by
  rcases necessary h with ⟨k,hk,ht,hv,_⟩|⟨k,hk,ht,hv,_⟩ <;> omega

theorem three (h : Matches s n V W) : n≤49 := by
  rcases necessary h with ⟨k,hk,ht,_,_⟩|⟨k,hk,ht,_,_⟩ <;> omega

theorem sharp :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=11 ∧ Matches f.toState 36 35 24) ∧
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=14 ∧ Matches f.toState 49 46 32) := by
  obtain ⟨f,hf,hb,h₁⟩ := construct (n:=36) (V:=35) (W:=24)
    (.inl ⟨5,by decide,rfl,rfl,rfl⟩)
  obtain ⟨g,hg,hc,h₂⟩ := construct (n:=49) (V:=46) (W:=32)
    (.inr ⟨6,by decide,rfl,rfl,rfl⟩)
  exact ⟨⟨f,hf,by omega,h₁⟩,⟨g,hg,by omega,h₂⟩⟩

#print axioms necessary
#print axioms construct
#print axioms finite_iff
#print axioms all_iff
#print axioms one
#print axioms three
#print axioms sharp
end LangtonsAnt.Oblique.Clock.Snow.Crest

/-!
# New missing offsets
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Offsets
open Survey

variable {k n V B : Nat}

theorem third_gap (h : Hit B k) (hk : 7≤k) : 2*k+3≤B := by
  have hi := (possible h).2 (by omega)
  obtain ⟨f,_,hb,n,ht,hv⟩ := h
  have hd := Snow.charge (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) n
  have hs : 7*n+23≤Glaze.One.score f.toState n := by unfold Glaze.One.score;omega
  by_cases hl : n≤reach f.toState n+3
  · have := Glaze.One.cutoff50 hs hl
    omega
  omega

theorem sixteen (hb : 0<B) (ht : B≤16) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ 11*reach f.toState n=7*n+10*B+23) ↔
    ∃ k, k≤6 ∧ AllowedOffset B k ∧ n+11*k=8*B+3 ∧ V+7*k=6*B+4 := by
  constructor
  · rintro ⟨f,hd,rfl,rfl,he⟩
    obtain ⟨k,ho,hn,hv⟩ := (measured f hb hd n).mp he
    have h : Hit f.black.length k := ⟨f,hd,rfl,n,hn,hv⟩
    have hu : k≤6 := by
      by_cases hk : 7≤k
      · have := third_gap h hk
        omega
      omega
    exact ⟨k,hu,ho,hn,hv⟩
  · rintro ⟨k,hu,hk,hn,hv⟩
    obtain ⟨f,hd,hb',m,hm,hw⟩ := (first_seven hu).mpr hk
    rw [show m=n by omega] at hw
    exact ⟨f,hd,hb',by omega,by omega⟩

#print axioms third_gap
#print axioms sixteen
end LangtonsAnt.Oblique.Clock.Snow.Offsets
