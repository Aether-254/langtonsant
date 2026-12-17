import SnowWeave
import SnowFareHorizon

/-!
# Uniform, finite violation horizons above the rail endpoint

Apply the interpolated rate to four times the proposed law,
subtracting one unit each from the repeat and ink prices. Even
the two strict slacks of size one cover this change. This
simultaneously bounds R+B at any violation, hence N as well.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
open Survey Weave
variable {p q a B C N : Nat} {s : State}

def limit (p q : Nat) : Nat := Weave.cost (4*p-1) (4*(q-p))

def cut (p q C : Nat) :=
  let k := limit p q
  if k<4*(C+1) then 0 else (8*(k-4*(C+1))+17)/3

theorem shorter (p q C : Nat) : cut p q C≤cut p q 0 := by
  unfold cut
  dsimp only
  split <;> split <;> omega

theorem over (hp : 7*q<11*p) (hq : p<q) (ht : 6*q<8*p+a) (hs : 2*(q-p)<a)
    (hb : reach s N≤white s N+B)
    (h : p*N+a*B+C<q*reach s N) :
    let R := N-reach s N
    R+B+4*(C+1)≤limit p q ∧ 3*N≤8*(R+B)+17 ∧ N≤cut p q C := by
  let V := reach s N
  let R := N-V
  let u := q-p
  have hh := Weave.rate (u:=4*u) (p:=4*p-1) (a:=4*a-1)
    (by unfold u;omega) (by unfold u;omega) (by unfold u;omega) s N B hb
  change 4*u*V≤(4*p-1)*R+(4*a-1)*B+limit p q at hh
  have hm (x k : Nat) (hx : 0<x) : (4*x-1)*k+k=4*(x*k) := by
    rw [←Nat.succ_mul (4*x-1) k,show (4*x-1).succ=4*x by omega,Nat.mul_assoc]
  have hr := hm p R (by omega)
  have hi := hm a B (by omega)
  have hv : V+R=N := by unfold R V;have := size s N;omega
  have he : p*N=p*V+p*R := by rw [←Nat.mul_add,hv]
  have hf : q*V=p*V+u*V := by rw [←Nat.add_mul,show p+u=q by unfold u;omega]
  rw [Nat.mul_assoc 4 u V] at hh
  change p*N+a*B+C<q*V at h
  have hw : R+B+4*(C+1)≤limit p q := by omega
  have hn : 3*N≤8*(R+B)+17 := by
    have := ceiling checked s N
    change V≤white s N+B at hb
    omega
  refine ⟨hw,hn,?_⟩
  unfold cut
  dsimp only
  split <;> omega

theorem capped (hp : 7*q<11*p) (hq : p<q) (ht : 6*q<8*p+a) (hs : 2*(q-p)<a)
    (hn : cut p q C≤N) :
    Fare.Word.maximum p q a N≤C ↔ Spiral.Price p q a C := by
  refine ⟨?_,fun h => Fare.Word.restrict h N⟩
  intro h f hd n
  apply Nat.le_of_not_lt
  intro hv
  have hg := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  have hl := (over hp hq ht hs hg hv).2.2
  exact Nat.not_lt_of_ge (Fare.Word.finite_controls.mp h f hd n (by omega)) hv

#print axioms shorter
#print axioms over
#print axioms capped
end LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline

/-!
# Concrete horizons for the obstructions

The wide train family, the blank and the one-mark notch suffice
on the low branch. Above 7/11 the direct all-fresh obstruction
has an earlier existing bound. If only the strict train condition
fails, use an explicit member of the bending rail family.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
open Survey Fare.Word
variable {p q a C : Nat}

def lowCut (C : Nat) := max 11 (8*(C+1))

def bendCut (p C : Nat) := 8*Ratchet.budget (3*p+C+1)+3

theorem low_iff (hp : 3*q≤5*p) (hl : 11*p≤7*q) :
    maximum p q a (lowCut C)≤C ↔ Spiral.Price p q a C := by
  refine ⟨?_,fun h => restrict h _⟩
  intro h
  have hh := finite_controls.mp h
  have h₀ := hh finiteBlank (by decide) 8 (by unfold lowCut;omega)
  have h₁ := hh notch (by decide) 11 (by unfold lowCut;omega)
  have h₂ := hh (train (C+1)) (train_unique _) (8*(C+1)) (by unfold lowCut;omega)
  rw [witnesses.1,show finiteBlank.black.length=0 from rfl,Nat.mul_zero,Nat.mul_comm q 7,
    Nat.mul_comm p 8] at h₀
  rw [witnesses.2,show notch.black.length=1 from rfl,Nat.mul_one,Nat.mul_comm q 10,
    Nat.mul_comm p 11] at h₁
  rw [(train_counts _).1,train_size,←Nat.mul_assoc q 6,←Nat.mul_assoc p 8,
    Nat.mul_comm q 6,Nat.mul_comm p 8] at h₂
  apply (Glaze.affine hp hl a C).mpr
  refine ⟨?_,by omega,h₁⟩
  apply Nat.le_of_not_lt
  intro hn
  have hk := Nat.mul_le_mul_right (C+1) (show 8*p+a+1≤6*q from hn)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hk
  omega

theorem underbend (hp : 7*q<11*p) (ht : 8*p+a≤6*q) (C : Nat) :
    C<maximum p q a (bendCut p C) := by
  let k := 3*p+C+1
  let B := Ratchet.budget k
  obtain ⟨f,hd,hb,n,hn,hv⟩ := Ratchet.family (k:=k) (Nat.le_refl B)
  apply Nat.lt_of_not_ge
  intro he
  have hh := finite_controls.mp he f hd n (by change n≤8*B+3;omega)
  rw [hb] at hh
  have h₁ := congrArg (fun y => p*y) hn
  have h₂ := congrArg (fun y => q*y) hv
  change p*(n+11*k)=p*(8*B+3) at h₁
  change q*(reach f.toState n+7*k)=q*(6*B+4) at h₂
  rw [Nat.mul_add p n (11*k),Nat.mul_add p (8*B) 3,Nat.mul_left_comm p 11,Nat.mul_left_comm p 8] at h₁
  rw [Nat.mul_add q _ (7*k),Nat.mul_add q (6*B) 4,Nat.mul_left_comm q 7,Nat.mul_left_comm q 6] at h₂
  have ha := Nat.mul_le_mul_right B ht
  have hd' := Nat.mul_le_mul_right k (show 7*q+1≤11*p by omega)
  rw [Nat.add_mul,Nat.mul_assoc 8 p B,Nat.mul_assoc 6 q B] at ha
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 7 q k,Nat.mul_assoc 11 p k] at hd'
  have : 3*p+C<k := by unfold k;omega
  omega

def horizon (p q a C : Nat) :=
  if q≤p then 0 else if 11*p≤7*q then lowCut C else
    if a≤2*(q-p) then Fare.coilCut C else
      if 8*p+a≤6*q then bendCut p C else cut p q C

theorem horizon_iff (hp : 3*q≤5*p) :
    maximum p q a (horizon p q a C)≤C ↔ Spiral.Price p q a C := by
  unfold horizon
  split
  next hq =>
    have hh : Spiral.Price p q a C := by
      intro f hf n
      have := (Fare.free (a:=a) hq).finite f hf n
      omega
    exact ⟨fun _ => hh,fun h => restrict h 0⟩
  next hq =>
    have hh : p<q := by omega
    split
    next hl => exact low_iff hp hl
    next hl =>
      have hu : 7*q<11*p := by omega
      split
      next hs =>
        exact ⟨fun h => (Nat.not_lt_of_ge h (Fare.underpaid hh hs C)).elim,fun h => restrict h _⟩
      next hs =>
        split
        next ht =>
          exact ⟨fun h => (Nat.not_lt_of_ge h (underbend hu ht C)).elim,fun h => restrict h _⟩
        next ht => exact capped hu hh (by omega) (by omega) (Nat.le_refl _)

#print axioms low_iff
#print axioms underbend
#print axioms horizon_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline
