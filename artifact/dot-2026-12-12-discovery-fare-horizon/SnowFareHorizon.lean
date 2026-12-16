import SnowFareSearch
import SnowThirteen

/-!
# Every finite-horizon maximum is attained by a covering seed

The same search covers arbitrary starting poses. Neither a
board-size enumeration nor a bound on unqueried ink is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word
open Survey
variable {p q a C N : Nat}

theorem attained (p q a N : Nat) :
    let xs := champion p q a N
    let f := seed xs
    xs.length≤N ∧ f.black.Nodup ∧ Local f.toState (xs.length/2) ∧
    Review.Shows f.toState xs ∧ (∀ z, z∈f.black → Seen f.toState xs.length z) ∧
    q*reach f.toState xs.length-(p*xs.length+a*f.black.length)=maximum p q a N := by
  obtain ⟨hs,hl⟩ := champion_safe p q a N
  refine ⟨hl,nodup _,local_seed hs,build hs,covered hs,?_⟩
  rw [←(counts (build hs)).1] <;> rfl

theorem finite_controls :
    maximum p q a N≤C ↔ ∀ f : FiniteState, f.black.Nodup → ∀ n, n≤N →
      q*reach f.toState n≤p*n+a*f.black.length+C := by
  constructor
  · intro hc f _ n hn
    have hh := controls.mp hc f.toState n hn
    have h₀ := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
    have := Nat.mul_le_mul_left a
      (show reach f.toState n-white f.toState n≤f.black.length by omega)
    omega
  · intro h
    let xs := champion p q a N
    obtain ⟨hn,hd,_,_,_,he⟩ := attained p q a N
    have := h (seed xs) hd xs.length hn
    change q*reach (seed xs).toState xs.length-(p*xs.length+a*(seed xs).black.length)
      =maximum p q a N at he
    omega

theorem restrict (h : Spiral.Price p q a C) (N : Nat) : maximum p q a N≤C :=
  finite_controls.mpr (fun f hd n _ => h f hd n)

theorem witness (h : C<maximum p q a N) :
    let xs := champion p q a N
    let f := seed xs
    xs.length≤N ∧ f.black.Nodup ∧ Local f.toState (xs.length/2) ∧
    Review.Shows f.toState xs ∧ (∀ z, z∈f.black → Seen f.toState xs.length z) ∧
    p*xs.length+a*f.black.length+C<q*reach f.toState xs.length := by
  obtain ⟨hl,hd,hr,hx,hc,he⟩ := attained p q a N
  refine ⟨hl,hd,hr,hx,hc,?_⟩
  let xs := champion p q a N
  change p*xs.length+a*(seed xs).black.length+C<q*reach (seed xs).toState xs.length
  change q*reach (seed xs).toState xs.length-(p*xs.length+a*(seed xs).black.length)=maximum p q a N at he
  omega

#print axioms attained
#print axioms finite_controls
#print axioms witness
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word

/-!
# Bounding every counterexample at and above the 13/16 slope

If q>p and a≥2(q−p)+1, double the price law but use only
4(q−p)+1 as its ink coefficient. This leaves a whole unit of
ink slack even when the original law has no slack in time.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey
variable {p q a B C N : Nat} {s : State}

def cut (u C : Nat) :=
  let d := Thirteen.offset (2*u)
  if d<2*(C+1) then 0 else (16*(d-2*(C+1))+33)/3

theorem shorter (u C : Nat) : cut u C≤cut u 0 := by
  unfold cut
  dsimp only
  split <;> split <;> omega

theorem over (hp : 13*q≤16*p) (hq : p<q) (ha : 2*(q-p)<a)
    (hb : reach s N≤white s N+B)
    (h : p*N+a*B+C<q*reach s N) :
    B+2*(C+1)≤Thirteen.offset (2*(q-p)) ∧ N-reach s N≤B+2 ∧
    3*N≤16*B+33 ∧ N≤cut (q-p) C := by
  let V := reach s N
  let R := N-V
  let u := q-p
  have hv : V≤N := size s N
  change p*N+a*B+C<q*V at h
  change V≤white s N+B at hb
  have hc : 3*V≤5*R+8*B+17 := by
    have hh := ceiling checked s N
    change 8*white s N≤5*N+17 at hh
    unfold R
    omega
  have hy := Thirteen.upper (q:=2*q) (p:=2*p) (a:=4*u+1)
    (by omega) (by unfold u;omega) s N B hb
  change 2*q*V≤2*p*N+(4*u+1)*B+Thirteen.offset (2*q-2*p) at hy
  rw [show 2*q-2*p=2*u by unfold u;omega,Nat.mul_assoc 2 q V,Nat.mul_assoc 2 p N] at hy
  have hi := Nat.mul_le_mul_right B (show 4*u+1+1≤2*a by unfold u;omega)
  rw [Nat.add_mul (4*u+1) 1 B,Nat.one_mul,Nat.mul_assoc 2 a B] at hi
  have hx : B+2*(C+1)≤Thirteen.offset (2*u) := by omega
  have hr := Nat.mul_le_mul_right R (show 13*u≤3*p by unfold u;omega)
  rw [Nat.mul_assoc 13 u R,Nat.mul_assoc 3 p R] at hr
  have he : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R;omega]
  have he' : q*V=p*V+u*V := by
    rw [←Nat.add_mul,show p+u=q by unfold u;omega]
  have ht : 13*R<3*V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    rw [Nat.mul_left_comm u 13 R,Nat.mul_left_comm u 3 V]
    omega
  have hg : R≤B+2 := by omega
  have hn : 3*N≤16*B+33 := by unfold R at hg;omega
  refine ⟨hx,hg,hn,?_⟩
  change N≤cut u C
  unfold cut
  dsimp only
  split <;> omega

theorem capped (hp : 13*q≤16*p) (hq : p<q) (ha : 2*(q-p)<a)
    (hn : cut (q-p) C≤N) :
    Word.maximum p q a N≤C ↔ Spiral.Price p q a C := by
  refine ⟨?_,fun h => Word.restrict h N⟩
  intro h f hd n
  apply Nat.le_of_not_lt
  intro ht
  have hg := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  have hl := (over hp hq ha hg ht).2.2.2
  exact Nat.not_lt_of_ge (Word.finite_controls.mp h f hd n (by omega)) ht

#print axioms shorter
#print axioms over
#print axioms capped
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare

/-!
# A finite decision rule, a counterexample extractor and the least intercept

If the ink coefficient is too small, a single all-fresh spiral
at k=floor(C/2) witnesses failure by time 2k²+2. The yes/no test
can simply reject that region without executing a search.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey
variable {p q a C D : Nat}

def coilCut (C : Nat) := 2*(C/2)*(C/2)+2

theorem underpaid (hq : p<q) (ha : a≤2*(q-p)) (C : Nat) :
    C<Word.maximum p q a (coilCut C) := by
  let b := 2*q-2*p
  let k := C/2
  have hb : a≤b := by unfold b;omega
  obtain ⟨f,hf,hk,_,hv,_⟩ := Spiral.family k
  apply Nat.lt_of_not_ge
  intro hn
  have hu := Word.finite_controls.mp hn f hf (2*k*k+2) (Nat.le_refl _)
  rw [hv] at hu
  have hh := Nat.mul_le_mul_right f.black.length hb
  have hs : q*(2*k*k+2)+b*k≤p*(2*k*k+2)+b*(k*k)+C := by
    rw [←hk,Nat.mul_add b]
    omega
  rw [Nat.mul_add q,Nat.mul_add p,Nat.mul_assoc 2 k k,←Nat.mul_assoc q 2,
    ←Nat.mul_assoc p 2,Nat.mul_comm q 2,Nat.mul_comm p 2] at hs
  have hm := Nat.mul_le_mul_right (k*k) (show 2*p+b≤2*q by unfold b;omega)
  rw [Nat.add_mul] at hm
  have ht := Nat.mul_le_mul_right k (show 2≤b by unfold b;omega)
  have : C≤2*k+1 := by unfold k;omega
  omega

def horizon (p q a C : Nat) :=
  if q≤p then 0 else if 2*(q-p)<a then cut (q-p) C else coilCut C

theorem horizon_iff (hp : 13*q≤16*p) :
    Word.maximum p q a (horizon p q a C)≤C ↔ Spiral.Price p q a C := by
  unfold horizon
  split
  next h =>
    have hh : Spiral.Price p q a C := by
      intro f hf n
      have := (free (a:=a) h).finite f hf n
      omega
    exact ⟨fun _ => hh,fun ha => Word.restrict ha 0⟩
  next h =>
    have hq : p<q := by omega
    split
    next hi => exact capped hp hq hi (Nat.le_refl _)
    next hi =>
      exact ⟨fun he => (Nat.not_lt_of_ge he (underpaid hq (by omega) C)).elim,
        fun g => Word.restrict g _⟩

def accept (p q a C : Nat) :=
  if q≤p then true else
    if 2*(q-p)<a then decide (Word.maximum p q a (cut (q-p) C)≤C) else false

theorem accept_iff (hp : 13*q≤16*p) :
    accept p q a C=true ↔ Spiral.Price p q a C := by
  unfold accept
  split
  next h =>
    refine ⟨?_,fun _ => rfl⟩
    intro _ f hf n
    have := (free (a:=a) h).finite f hf n
    omega
  next h =>
    split
    next hi =>
      rw [decide_eq_true_eq]
      exact capped hp (by omega) hi (Nat.le_refl _)
    next hi =>
      refine ⟨fun he => (Bool.false_ne_true he).elim,?_⟩
      intro he
      exact (hi ((necessary he).resolve_left h)).elim

def challenge (p q a C : Nat) := Word.champion p q a (horizon p q a C)

theorem counterexample (hp : 13*q≤16*p) (h : accept p q a C=false) :
    let xs := challenge p q a C
    let f := Word.seed xs
    xs.length≤horizon p q a C ∧ f.black.Nodup ∧ Local f.toState (xs.length/2) ∧
    Review.Shows f.toState xs ∧ (∀ z, z∈f.black → Seen f.toState xs.length z) ∧
    p*xs.length+a*f.black.length+C<q*reach f.toState xs.length := by
  apply Word.witness (p:=p) (q:=q) (a:=a) (N:=horizon p q a C)
  apply Nat.lt_of_not_ge
  intro he
  have hh := (accept_iff hp).mpr ((horizon_iff hp).mp he)
  rw [h] at hh
  contradiction

def least (p q a : Nat) : Option Nat :=
  if q≤p then some 0 else if 2*(q-p)<a then
    some (Word.maximum p q a (cut (q-p) 0)) else none

theorem threshold (hp : 13*q≤16*p) (h : least p q a=some D) :
    Spiral.Price p q a C ↔ D≤C := by
  unfold least at h
  split at h
  next he =>
    injection h with h₀
    refine ⟨fun _ => by omega,?_⟩
    intro _ f hf n
    have := (free (a:=a) he).finite f hf n
    omega
  next he =>
    split at h
    next hi =>
      injection h with hd
      rw [←hd]
      exact (capped hp (by omega) hi (shorter (q-p) C)).symm
    next => contradiction

theorem absent (hp : 13*q≤16*p) :
    least p q a=none ↔ ¬∃ C, Spiral.Price p q a C := by
  rw [Thirteen.exists_iff hp]
  by_cases he : q≤p
  · simp [least,he]
  by_cases hi : 2*(q-p)<a <;> simp [least,he,hi]

theorem optimal (hp : 13*q≤16*p) :
    least p q a=some C ↔ Spiral.Price p q a C ∧ ∀ D, Spiral.Price p q a D → C≤D := by
  refine ⟨fun h => ⟨(threshold hp h).mpr (Nat.le_refl _),fun _ => (threshold hp h).mp⟩,?_⟩
  rintro ⟨hc,hm⟩
  cases h : least p q a with
  | none => exact ((absent hp).mp h ⟨C,hc⟩).elim
  | some d =>
    have hd := (threshold hp h).mp hc
    have hh := hm d ((threshold hp h).mpr (Nat.le_refl _))
    rw [show d=C by omega]

#print axioms underpaid
#print axioms horizon_iff
#print axioms accept_iff
#print axioms counterexample
#print axioms threshold
#print axioms absent
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
