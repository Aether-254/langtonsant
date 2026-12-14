import RampTen
import MeridianRounding

/-!
# The compulsory record sequence

An eastern orbit hits every sufficiently far compatible upper
vertex as the first visit to that column, along with a specified
earlier lower partner. A half turn gives the western statement.
For three arithmetic classes, the peaks occur in every sufficiently
far block of respectively 16, 17 or 31 consecutive columns.
-/
namespace LangtonsAnt.Oblique
open DiagonalStrip Meridian

namespace Ramp
variable {s : State} {a b T W : Nat} {B X m : Int}

def Record (s : State) (T : Nat) (p : Point) : Prop :=
  ∃ j i, T≤j ∧ j<i ∧ (run s j).pos=partner p ∧ (run s i).pos=p ∧
    Choice s j .west ∧ Ten s i ∧ (∀ t, T≤t → t<i → (run s t).pos.1<p.1) ∧
    ∀ t, T≤t → (run s t).pos=p → t=i

def Candidate (s : State) (a b W : Nat) (B : Int) (p : Point) : Prop :=
  (weight p+1)%2=axisParity s ∧ ∃ k, Edge a b W k ∧ linear a b p+k=B+W

def Eastern (s : State) (T a b : Nat) (B : Int) (W : Nat) : Prop :=
  ∃ A : Int, ∀ p : Point, A≤p.1 → Candidate s a b W B p → Record s T p

def Pulse (s : State) (T : Nat) (m : Int) : Prop :=
  ∃ A : Int, ∀ X, A≤X → ∃ p : Point, X≤p.1 ∧ p.1<X+m ∧ Record s T p

theorem Eastern.pulse (he : Eastern s T a b B W)
    (hd : ∀ X : Int, ∃ p : Point, X≤p.1 ∧ p.1<X+m ∧ Candidate s a b W B p) :
    Pulse s T m := by
  obtain ⟨A,hA⟩ := he
  refine ⟨A,fun X hX => ?_⟩
  obtain ⟨p,hx,hy,hc⟩ := hd X
  exact ⟨p,hx,hy,hA p (by omega) hc⟩

private theorem select (W : Nat) (s : State) (B X m : Int) (hab : a<b)
    (hm : 2*(b:Int)≤m*((b-a:Nat):Int)) :
    ∃ p : Point, X≤p.1 ∧ p.1<X+m ∧ (weight p+1)%2=axisParity s ∧
      ∃ k : Nat, k<b-a ∧ linear a b p+k=B+W := by
  obtain ⟨q,hx,hy,hz,hk,hk'⟩ := boundary s (B+W) (-X-m+1) b (b-a:Nat) m
    (by omega) (by omega) hm
  let p : Point := (-q.1,2*q.1+q.2)
  have hx' : p.1= -q.1 := rfl
  have hw : weight p=weight q := by simp only [weight,p];omega
  have he : linear a b p=(b:Int)*weight q+((b-a:Nat):Int)*q.1 := by
    rw [reframe hab,hw,hx',Int.mul_neg]
    omega
  exact ⟨p,by omega,by omega,by omega,(B+W-linear a b p).toNat,by omega,by omega⟩

theorem Eastern.frequent (he : Eastern s T a b B W) (hab : a<b)
    (ht : 3*(b-a)≤b) (hw : W+23*(b-a)<16*b)
    (hm : 2*(b:Int)≤m*((b-a:Nat):Int)) : Pulse s T m := by
  apply he.pulse
  intro X
  obtain ⟨p,hx,hy,hz,k,hk,hl⟩ := select W s B X m hab hm
  exact ⟨p,hx,hy,hz,k,⟨hk,ht,by omega⟩,hl⟩

/-- When zero deficit is inadmissible, subtracting (15,-13)
supplies a positive admissible deficit and loses at most fifteen
columns of range. -/
theorem Eastern.offset (he : Eastern s T a b B W) (hab : a<b)
    (hc : 4≤b-a) (hw : W+23*(b-a)=16*b) (hm : 2*b+2=16*(b-a)) :
    Pulse s T 31 := by
  apply he.pulse
  intro X
  obtain ⟨p,hx,hy,hz,k,hk,hl⟩ := select W s B (X+15) 16 hab (by omega)
  by_cases h₀ : k=0
  · let q : Point := (p.1-15,p.2+13)
    have hq : q.1=p.1-15 := rfl
    have hv : weight q=weight p-2 := by simp only [q,weight];omega
    refine ⟨q,by omega,by omega,by omega,b-a-2,⟨by omega,by omega,by omega⟩,?_⟩
    rw [reframe hab] at hl ⊢
    rw [hv,hq,Int.mul_sub,Int.mul_sub _ p.1,Int.mul_comm _ 2,Int.mul_comm _ 15]
    omega
  · exact ⟨p,by omega,by omega,hz,k,⟨hk,by omega,by omega⟩,hl⟩

theorem center (he : Eastern s T 7 8 B 104) : Pulse s T 16 :=
  he.frequent (by decide) (by decide) (by decide) (by decide)

theorem upper (j : Nat) (he : Eastern s T (15+14*j) (17+16*j) B (224+210*j)) :
    Pulse s T 17 :=
  he.frequent (by omega) (by omega) (by omega) (by omega)

theorem lower (j : Nat) (hj : 0<j)
    (he : Eastern s T (13+14*j) (15+16*j) B (194+210*j)) :
    Pulse s T 31 :=
  he.offset (by omega) (by omega) (by omega) (by omega)

end Ramp

open Ramp
variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.ramp_east (h : Tube s T a b B W)
    (hf : FiniteSupport s.board) (he : EscapesEast (run s T)) :
    Eastern s T a b B W := by
  have ht : Tube (run s T) 0 a b B W := by
    intro n _
    rw [←run_add]
    exact h _ (by omega)
  obtain ⟨X,hx,hw⟩ := fresh_east_cut (finiteSupport_run _ hf T)
  refine ⟨X+26,fun p hp hc => ?_⟩
  obtain ⟨ha,k,hk,hl⟩ := hc
  rw [←axisParity_run s T] at ha
  obtain ⟨N,hN⟩ := he p.1
  obtain ⟨j,i,hj,_,hq,hp',hlo,hhi,hmin,honly⟩ :=
    hk.ten ht hl ha (by omega) (fun q hq => hw q (by omega))
      (Int.le_of_lt (hN N (Nat.le_refl _)))
  refine ⟨T+j,T+i,by omega,by omega,by rw [run_add,hq],by rw [run_add,hp'],
    hlo.shift,hhi.shift,?_,?_⟩
  · intro t h₀ ht
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h₀
    rw [run_add]
    exact hmin u (by omega)
  · intro t h₀ ht
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h₀
    rw [run_add] at ht
    rw [honly u ht]

/-- The second disjunct turns the entire configuration by 180°;
in particular it concerns the lower side of the original tube. -/
theorem Tube.ramp_pairs (h : Tube s T a b B W) (ha : 0<a) (hb : 0<b)
    (hf : FiniteSupport s.board) :
    (EscapesEast (run s T) ∧ Eastern s T a b B W) ∨
    (EscapesWest (run s T) ∧ Eastern (rotateState .south s) T a b (-B-W) W) := by
  rcases (h.normalized ha hb).escapes with he | he
  · exact .inl ⟨he,h.ramp_east hf he⟩
  have ht : Tube (rotateState .south s) T a b (-B-W) W := by
    intro i hi
    have := h i hi
    rw [rotate_run]
    simp only [linear,rotateState,rotatePoint,Int.mul_neg] at this ⊢
    omega
  refine .inr ⟨he,ht.ramp_east (finiteSupport_rotate hf .south) ?_⟩
  intro x
  obtain ⟨N,hN⟩ := he (-x)
  refine ⟨N,fun i hi => ?_⟩
  rw [rotate_run,rotate_run]
  change x < -(run (run s T) i).pos.1
  have := hN i hi
  omega

#print axioms Tube.ramp_pairs
#print axioms Ramp.center
#print axioms Ramp.upper
#print axioms Ramp.lower
end LangtonsAnt.Oblique
