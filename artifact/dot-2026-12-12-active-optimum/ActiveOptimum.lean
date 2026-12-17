import ActiveAverage

/-!
# Candidate rational values and their exact witnesses

The pair (z,P) records a cap-k sample of size z from one whole
period of a normalized, finite, initially all-used example.
Zero samples are allowed here but not in the positive conclusion.
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

def Pair (k z P : Nat) :=
  ∃ s, Model s k ∧ 0<P ∧ ∃ v, HighwayFrom s 0 P v ∧
    ∃ es, Sampled (low s k) 0 P es ∧ es.length=z

theorem Pair.positive (h : Pair k z P) : 0<P := h.choose_spec.2.1

theorem Pair.fits (h : Pair k z P) : z≤P := by
  obtain ⟨_,_,_,_,_,es,he,rfl⟩ := h
  exact he.size

theorem Pair.next (h : Pair k z P) : Pair (k+1) z P := by
  obtain ⟨s,⟨xs,ha,hb,hc,hd,hx,hl⟩,hp,v,hg,es,he,hz⟩ := h
  refine ⟨s,⟨xs,ha,hb,hc,hd,hx,by omega⟩,hp,v,hg,es,⟨he.1,?_⟩,hz⟩
  intro i hi
  obtain ⟨hi₀,hi₁,ys,hm,hy⟩ := he.2 i hi
  exact ⟨hi₀,hi₁,ys,by omega,hy⟩

theorem Pair.price (h : Pair k z P) (hr : Rate (All k) B D) :
    z*D≤B*P := by
  obtain ⟨s,hs,hp,v,hg,es,he,rfl⟩ := h
  rw [Nat.mul_comm es.length D]
  exact Average.necessary hr s hs P v hp hg es he

theorem chain (hP : 0<P) (a : u*P≤z*U) (b : z*Q≤q*P) :
    u*Q≤q*U := by
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    P*(u*Q) = (u*P)*Q := by ac_rfl
    _ ≤ (z*U)*Q := Nat.mul_le_mul_right Q a
    _ = (z*Q)*U := by ac_rfl
    _ ≤ (q*P)*U := Nat.mul_le_mul_right U b
    _ = P*(q*U) := by ac_rfl

end LangtonsAnt.Bilateral.Active.Optimum

/-!
# Finite pairs dominate the bounded-period test

Coordinate rosters are not needed here. Among period lengths
1 through N at most P+1 hit counts matter for length P, whether
or not deciding the realizable pairs is effective.
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

def menu (N : Nat) : List (Nat × Nat) :=
  (List.range (N+1)).flatMap (fun p => (List.range (p+1)).map (fun i => (i,p)))

theorem allowed (h : Pair k z P) (hn : P≤N) : (z,P) ∈ menu N := by
  exact List.mem_flatMap.mpr ⟨P,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨z,List.mem_range.mpr (Nat.lt_succ_of_le h.fits),rfl⟩⟩

theorem select (h : Pair k z P) (xs : List (Nat × Nat)) :
    ∃ q Q, Pair k q Q ∧ z*Q≤q*P ∧
      ∀ u U, (u,U) ∈ xs → Pair k u U → u*Q≤q*U := by
  induction xs with
  | nil => exact ⟨z,P,h,Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,U⟩ := x
    obtain ⟨q,Q,hq,ha,hb⟩ := ih
    by_cases hh : Pair k u U ∧ q*U<u*Q
    · have hu := Nat.le_of_lt hh.2
      refine ⟨u,U,hh.1,chain hq.positive ha hu,?_⟩
      intro v V hm hv
      rcases List.mem_cons.mp hm with he|he
      · cases he
        exact Nat.le_refl _
      · exact chain hq.positive (hb v V he hv) hu
    · refine ⟨q,Q,hq,ha,?_⟩
      intro v V hm hv
      rcases List.mem_cons.mp hm with he|he
      · cases he
        exact Nat.le_of_not_gt (fun hl => hh ⟨hv,hl⟩)
      · exact hb v V he hv

theorem finite (h : Pair k z P) (N : Nat) :
    ∃ q Q, Pair k q Q ∧ z*Q≤q*P ∧ Limited k q Q N := by
  obtain ⟨q,Q,hq,hh,hg⟩ := select h (menu N)
  refine ⟨q,Q,hq,hh,?_⟩
  intro s hs U v hu hn hv es he
  have hx : Pair k es.length U := ⟨s,hs,hu,v,hv,es,he,rfl⟩
  rw [Nat.mul_comm Q es.length]
  exact hg _ _ (allowed hx hn) hx

end LangtonsAnt.Bilateral.Active.Optimum

/-!
# Tilting an additive upper bound

The source-independent constant may increase. The denominator
on the input bound is kept strictly positive.
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

theorem tilt (h : Affine E z P) (hp : 0<P) (hb : z*Q≤q*P) :
    Affine E q Q := by
  obtain ⟨C,hC⟩ := h
  refine ⟨Q*C,?_⟩
  intro s b n es he
  have hc : Q*C≤P*(Q*C) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Q*C) hp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    P*(Q*es.length) = Q*(P*es.length) := by ac_rfl
    _ ≤ Q*(z*n+C) := Nat.mul_le_mul_left Q (hC s b n es he)
    _ = (z*Q)*n+Q*C := by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm Q z]
    _ ≤ (q*P)*n+P*(Q*C) := Nat.add_le_add (Nat.mul_le_mul_right n hb) hc
    _ = P*(q*n+Q*C) := by rw [Nat.mul_add P (q*n)];ac_rfl

theorem margin (h : B*P<D*z) :
    ((P+1)*B+1)*P≤z*((P+1)*D) := by
  have hh := Nat.mul_le_mul_left (P+1) h
  rw [Nat.mul_succ (P+1)] at hh
  rw [Nat.succ_mul ((P+1)*B) P,Nat.mul_assoc (P+1) B P,
    Nat.mul_comm z,Nat.mul_assoc (P+1) D z]
  omega

theorem discounted (h : Rate (All k) B D) (hd : 0<D) (H : Nat) (hh : 0<H) :
    ∃ N, Affine (fun s => BeforeSmall s (k+1) N) (H*B+1) (H*D) := by
  obtain ⟨L,hL⟩ := h H
  let W := ((H*B+1)*(L+1))/(H*D)
  have hw : Price k (L+1) W := by
    intro r es hs
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hh hd)).mpr
    rw [Nat.mul_comm es.length]
    exact hL r 0 (L+1) es (Nat.le_succ _) hs
  exact Average.outside (Nat.succ_pos L) hw (Nat.mul_div_le _ _)

end LangtonsAnt.Bilateral.Active.Optimum

/-!
# A strict rate increase has an additive endpoint

A violating period sample fixes the slack before taking the
finite-label cutoff. The endpoint is selected only afterward.
The finite-pair comparison allows that provisional sample itself
to remain the winner, even if its period exceeds the cutoff.
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

theorem improve (h : Rate (All k) B D) (hd : 0<D)
    (hz : Pair (k+1) z P) (hl : B*P<D*z) :
    ∃ q Q, Pair (k+1) q Q ∧ z*Q≤q*P ∧ Affine (All (k+1)) q Q := by
  obtain ⟨N,hN⟩ := discounted h hd (P+1) (Nat.succ_pos _)
  obtain ⟨q,Q,hq,hb,hu⟩ := finite hz N
  have he := chain hz.positive (margin hl) hb
  have hx := tilt hN (Nat.mul_pos (Nat.succ_pos _) hd) he
  exact ⟨q,Q,hq,hb,Average.merge hu hx⟩

theorem jump (h : Rate (All k) B D) (hd : 0<D)
    (hn : ¬Rate (All (k+1)) B D) :
    ∃ q Q, 0<q ∧ Pair (k+1) q Q ∧ B*Q<q*D ∧ Affine (All (k+1)) q Q := by
  obtain ⟨s,hs,P,v,hp,_,hg,es,he,hl⟩ := Average.witness hn
  have hz : Pair (k+1) es.length P := ⟨s,hs,hp,v,hg,es,he,rfl⟩
  obtain ⟨q,Q,hq,hb,ha⟩ := improve h hd hz hl
  have hh : B*Q<q*D := by
    apply Nat.lt_of_not_ge
    intro hu
    have hx := chain hq.positive hb hu
    rw [Nat.mul_comm D es.length] at hl
    omega
  have hu : 0<q := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.zero_mul] at hh
    omega
  exact ⟨q,Q,hu,hq,hh,ha⟩

end LangtonsAnt.Bilateral.Active.Optimum

/-!
# Rational attainment or a vanishing rate

A tied optimum uses only the inherited witness and the newly
verified uniform rate. It makes no additive assertion. The zero
case uses denominator one even when no test model exists.
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

def Best (k z P : Nat) :=
  Rate (All k) z P ∧
    ((z=0 ∧ P=1 ∧ ¬Density.Example k) ∨ (0<z ∧ Pair k z P))

theorem Best.denominator (h : Best k z P) : 0<P := by
  rcases h.2 with ⟨_,he,_⟩|⟨_,hh⟩
  · omega
  · exact hh.positive

theorem Best.tie (h : Best k z P) (hr : Rate (All (k+1)) z P) :
    Best (k+1) z P := by
  refine ⟨hr,?_⟩
  rcases h.2 with ⟨rfl,rfl,_⟩|⟨hz,hh⟩
  · exact Or.inl ⟨rfl,rfl,(Uniform.exact_criterion _).mp (Uniform.scarce.mp hr)⟩
  · exact Or.inr ⟨hz,hh.next⟩

theorem Best.next (h : Best k z P) :
    Best (k+1) z P ∨
      ∃ q Q, Best (k+1) q Q ∧ z*Q<q*P ∧ Affine (All (k+1)) q Q := by
  by_cases he : Rate (All (k+1)) z P
  · exact Or.inl (h.tie he)
  · obtain ⟨q,Q,hq,hh,hg,ha⟩ := jump h.1 h.denominator he
    exact Or.inr ⟨q,Q,⟨ha.rate,Or.inr ⟨hq,hh⟩⟩,hg,ha⟩

theorem initial : Best 0 0 1 := by
  have hr := Average.zero 0 1
  exact ⟨hr,Or.inl ⟨rfl,rfl,(Uniform.exact_criterion _).mp (Uniform.scarce.mp hr)⟩⟩

theorem exists_best (k : Nat) : ∃ z P, Best k z P := by
  induction k with
  | zero => exact ⟨0,1,initial⟩
  | succ k ih =>
    obtain ⟨z,P,h⟩ := ih
    rcases h.next with ht|⟨q,Q,hq,_,_⟩
    · exact ⟨z,P,ht⟩
    · exact ⟨q,Q,hq⟩

end LangtonsAnt.Bilateral.Active.Optimum

/-!
# Exact comparison with every proposed rational upper rate
-/
namespace LangtonsAnt.Bilateral.Active.Optimum
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Uniform Average

variable {s : State} {k b n H N B D z P u U q Q W : Nat}
  {es : List Nat} {E : State → Nat → Prop}

theorem Best.iff_rate (h : Best k z P) (B D : Nat) :
    Rate (All k) B D ↔ z*D≤B*P := by
  constructor
  · intro hr
    rcases h.2 with ⟨hz,_,_⟩|⟨_,hh⟩
    · rw [hz,Nat.zero_mul]
      exact Nat.zero_le _
    · exact hh.price hr
  · intro hx
    apply Average.sufficient
    intro s hs U v hu hg es he
    have hm : Pair k es.length U := ⟨s,hs,hu,v,hg,es,he,rfl⟩
    rw [Nat.mul_comm D es.length]
    exact chain h.denominator (hm.price h.1) hx

theorem Best.equal (h : Best k z P) (g : Best k q Q) : z*Q=q*P := by
  apply Nat.le_antisymm
  · exact (h.iff_rate q Q).mp g.1
  · exact (g.iff_rate z P).mp h.1

theorem attained (k : Nat) (he : Density.Example k) :
    ∃ z P, 0<z ∧ Pair k z P ∧ ∀ B D, Rate (All k) B D ↔ z*D≤B*P := by
  obtain ⟨z,P,h⟩ := exists_best k
  rcases h.2 with ⟨_,_,hn⟩|⟨hz,hp⟩
  · exact False.elim (hn he)
  · exact ⟨z,P,hz,hp,h.iff_rate⟩

theorem increased (h : Best k z P) (g : Best (k+1) q Q) (hl : z*Q<q*P) :
    Affine (All (k+1)) q Q := by
  rcases h.next with ht|⟨u,U,hu,_,ha⟩
  · exact False.elim (Nat.ne_of_lt hl (ht.equal g))
  · exact tilt ha hu.denominator (Nat.le_of_eq (hu.equal g))

end LangtonsAnt.Bilateral.Active.Optimum
