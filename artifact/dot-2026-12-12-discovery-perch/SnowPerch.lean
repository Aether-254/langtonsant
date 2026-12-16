import SnowPinnedCount
import SnowPlume
import SnowFareActive

/-!
# Endpoint cost no greater than the ink price

The pinned 7/9 bound controls three or more repeats. The case
of exactly two uses the first physical pair directly. Trimming
endpoints at one mark per lost repeat restores the general law.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
open Survey
variable {s : State} {N B : Nat}

theorem crowded (hb : reach s N≤white s N+B) (hr : reach s N+3≤N) :
    11*reach s N≤27*(B+(N-reach s N))+61 := by
  obtain ⟨c,m,hs,hm,hg⟩ := retained s N
  unfold Stream.gain at hg
  have ht := Compass.unsigned c hs 2
  rw [Compass.rate] at ht
  have h := Glaze.bound s N
  by_cases hh : reach s N+3=N
  · have hc : 8*reach s N≤18*B+173 := by omega
    have : 44*reach s N≤108*B+569 := by omega
    omega
  have hc : 16*reach s N≤36*B+63*(N-reach s N)+166 := by omega
  have : 88*reach s N≤216*B+189*(N-reach s N)+580 := by omega
  omega

theorem pinned (hp : (orbit s).Pinned N) (hb : reach s N≤white s N+B) :
    11*reach s N≤27*(B+(N-reach s N))+61 := by
  have hv := size s N
  by_cases he : reach s N=N
  · have hu := Fare.trim_volume s N
    have hd := Fare.trim_length s N
    have := Plume.fresh (Fare.trim s N) (hu.trans he)
    omega
  by_cases hr : reach s N+3≤N
  · exact crowded hb hr
  obtain ⟨hm,ht⟩ := pair hp (by omega) (by omega) hb
  have h := Glaze.bound s N
  have hh : 4*reach s N≤10*B+36 := by omega
  omega

theorem active (hb : reach s N≤white s N+B) :
    11*reach s N≤27*(B+(N-reach s N))+61 := by
  obtain ⟨k,m,hk,hp,he,ha,hb'⟩ := core s N
  have hs := size (run s k) m
  have ht := pinned (B:=B+k) hp (by omega)
  omega

theorem ends (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    let D := f.black.length+(N-V)
    11*V≤27*D+61 ∧ 2*V≤5*D+10 := by
  have hb := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  have ht := (Plume.ends f N).2
  dsimp only
  exact ⟨active hb,by omega⟩

#print axioms crowded
#print axioms pinned
#print axioms active
#print axioms ends
end LangtonsAnt.Oblique.Clock.Snow.Winding.Perch

/-!
# A second witness, one query before Palm

Its first white query restores a mark that Palm subsequently
queries. Consequently the set of queried sites is exactly
unchanged, while one mark has been traded for one query.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
open Survey
variable {p q a C : Nat}

def before : FiniteState := ⟨Helix.palm.black.tail,(0,-1),.west⟩

theorem marks : before.black.Nodup ∧ before.black.length=11 := by
  have hh : ((0,-1)::before.black).Nodup := Helix.palm_checked.1
  exact ⟨(List.nodup_cons.mp hh).2,rfl⟩

theorem restores : run before.toState 1=Helix.palm.toState := by
  have hh : flip before.toState.board before.toState.pos=Helix.palm.toState.board := by
    funext z
    by_cases hz : z=(0,-1)
    · subst z;rfl
    rw [flip_other _ (show z≠before.toState.pos from hz)]
    change decide (z∈before.black)=decide (z∈(0,-1)::before.black)
    simp only [List.mem_cons,hz,false_or]
  change State.mk (flip before.toState.board before.toState.pos) (0,0) .north=_
  rw [hh] <;> rfl

theorem encounter : (run Helix.palm.toState 3).pos=before.toState.pos := rfl

theorem duplicated : ∃ k, 0<k ∧ k<35+1 ∧ (run before.toState k).pos=before.toState.pos :=
  ⟨1+3,by decide,by decide,by rw [run_add,restores,encounter]⟩

theorem seen (z : Point) : Seen before.toState 36 z ↔ Seen Helix.palm.toState 35 z := by
  have h := left_seen duplicated z
  rwa [restores] at h

theorem volume : reach before.toState 36=35 := by
  have h := (left_counts duplicated).1
  rw [restores,Helix.palm_checked.2.2] at h
  exact h.symm

theorem obstruction (h : Spiral.Price p q a C) : 35*q≤36*p+11*a+C := by
  have hh := h before marks.1 36
  rwa [volume,marks.2,Nat.mul_comm q 35,Nat.mul_comm p 36,Nat.mul_comm a 11] at hh

theorem aligned (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (f : FiniteState) (N : Nat) :
    let V := reach f.toState N
    (q-p)*V≤a*(f.black.length+(N-V))+Plume.best (q-p) a := by
  have h := Plume.price (p:=65*(q-p)) (R:=0) (V:=reach f.toState N)
    (B:=f.black.length+(N-reach f.toState N)) hl hh (by omega)
    (by simpa using (ends f N).1) (by simpa using (ends f N).2)
  simpa using h

theorem upper (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (hp : a≤p) :
    Spiral.Price p q a (Plume.best (q-p) a) := by
  intro f _ N
  have hs := size f.toState N
  have he := aligned hl hh f N
  dsimp only at he
  rw [Nat.mul_add] at he
  have hq := Nat.mul_le_mul_right (reach f.toState N) (show q≤p+(q-p) by omega)
  rw [Nat.add_mul] at hq
  have hn : p*N=p*reach f.toState N+p*(N-reach f.toState N) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le hs]
  have := Nat.mul_le_mul_right (N-reach f.toState N) hp
  omega

theorem time_iff (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) :
    Spiral.Price p q a (Plume.best (q-p) a) ↔ a≤p := by
  refine ⟨fun h => ?_,upper hl hh⟩
  have := obstruction h
  unfold Plume.best at *
  omega

theorem optimal (hl : 27*(q-p)≤11*a) (hh : 2*a≤5*(q-p)) (hp : a≤p) :
    Spiral.Price p q a C ↔ Plume.best (q-p) a≤C := by
  refine ⟨Plume.palm,?_⟩
  intro hc f hn N
  have := upper hl hh hp f hn N
  omega

#print axioms marks
#print axioms restores
#print axioms encounter
#print axioms duplicated
#print axioms seen
#print axioms volume
#print axioms obstruction
#print axioms aligned
#print axioms upper
#print axioms time_iff
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow.Winding.Perch

/-!
# Exact scope of the twelve-mark formula, and ties

Assuming the lower ink cutoff, both remaining restrictions are
necessary when q>p. For interior ink prices, the equality cases
include both the twelve- and eleven-mark counts at p=a.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
open Survey
variable {p q a : Nat}

theorem scope (hq : p<q) (hl : 27*(q-p)≤11*a) :
    Spiral.Price p q a (Plume.best (q-p) a) ↔ 2*a≤5*(q-p) ∧ a≤p := by
  refine ⟨?_,fun h => upper hl h.1 h.2⟩
  intro h
  have ht := h Square.hook Square.ten.1 10
  have hb := h finiteBlank (by decide) 1
  rw [Square.ten.2.2.1,Square.ten.2.1,Nat.mul_comm q 10,
    Nat.mul_comm p 10,Nat.mul_comm a 2] at ht
  rw [show reach finiteBlank.toState 1=1 from rfl,show finiteBlank.black.length=0 from rfl,
    Nat.mul_one,Nat.mul_one,Nat.mul_zero] at hb
  have hh : 2*a≤5*(q-p) := by unfold Plume.best at ht hb;omega
  exact ⟨hh,(time_iff hl hh).mp h⟩

theorem rigid (hl : 27*(q-p)<11*a) (hh : 2*a<5*(q-p))
    (f : FiniteState) (N : Nat)
    (he : (q-p)*reach f.toState N=
      a*(f.black.length+(N-reach f.toState N))+Plume.best (q-p) a) :
    f.black.length+(N-reach f.toState N)=12 ∧ reach f.toState N=35 := by
  have hx := Plume.exposed (p:=65*(q-p)+1) (R:=0) (V:=reach f.toState N)
    (B:=f.black.length+(N-reach f.toState N)) hl hh (by omega)
    (by simpa using (ends f N).1) (by simpa using (ends f N).2) (by simpa using he)
  exact hx.2

theorem tight_iff (hl : 27*(q-p)<11*a) (hh : 2*a<5*(q-p)) (hp : a≤p)
    (f : FiniteState) (N : Nat) :
    q*reach f.toState N=p*N+a*f.black.length+Plume.best (q-p) a ↔
    (f.black.length=12 ∧ N=35 ∧ reach f.toState N=35) ∨
    (a=p ∧ f.black.length=11 ∧ N=36 ∧ reach f.toState N=35) := by
  constructor
  · intro he
    have ht := size f.toState N
    have ha := aligned (Nat.le_of_lt hl) (Nat.le_of_lt hh) f N
    dsimp only at ha
    rw [Nat.mul_add] at ha
    have hn : p*N=p*reach f.toState N+p*(N-reach f.toState N) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le ht]
    have hq : q*reach f.toState N=p*reach f.toState N+(q-p)*reach f.toState N := by
      rw [←Nat.add_mul,show p+(q-p)=q by omega]
    have := Nat.mul_le_mul_right (N-reach f.toState N) hp
    obtain ⟨hd,hv⟩ := rigid hl hh f N (by rw [Nat.mul_add];omega)
    have hg := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
    by_cases hs : N=35
    · exact .inl ⟨by omega,hs,hv⟩
    have hr : N-reach f.toState N=1 := by omega
    rw [hr,Nat.mul_one] at hn ha
    exact .inr ⟨by omega,by omega,by omega,hv⟩
  · rintro (⟨hb,rfl,hv⟩|⟨hp',hb,rfl,hv⟩)
    · rw [hb,hv,Nat.mul_comm q 35,Nat.mul_comm p 35,Nat.mul_comm a 12]
      unfold Plume.best;omega
    · rw [hb,hv,Nat.mul_comm q 35,Nat.mul_comm p 36,Nat.mul_comm a 11]
      unfold Plume.best;omega

#print axioms scope
#print axioms rigid
#print axioms tight_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
