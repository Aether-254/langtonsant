import SnowHarbor

/-!
# Universal prices along a ray of exact initial mark counts

For every k we quantify all finite starts with exactly k*b
distinct initial marks, observing their first k*t queries. The
additive law and an eventual law without an intercept need not
coincide at the low-density boundary t=8b.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide
open Survey Winding

def Fits (t b a d k C : Nat) : Prop :=
  ∀ f : FiniteState, f.black.Nodup → f.black.length=k*b →
    a*reach f.toState (k*t)≤k*d+C

def Law (t b a d C : Nat) : Prop := ∀ k, Fits t b a d k C

def Late (t b a d : Nat) : Prop := ∃ K, ∀ k, K≤k → Fits t b a d k 0

variable {t b a d k C : Nat}

theorem additive (h : Late t b a d) : ∃ C, Law t b a d C := by
  obtain ⟨K,hK⟩ := h
  refine ⟨a*(K*t),?_⟩
  intro k f hd hb
  rcases Nat.le_total K k with hk|hk
  · have := hK k hk f hd hb
    omega
  have := Nat.mul_le_mul_left a (Nat.le_trans (size f.toState (k*t))
    (Nat.mul_le_mul_right t hk))
  omega

theorem free (h : a*t≤d) : Law t b a d 0 := by
  intro k f _ _
  have hv := Nat.mul_le_mul_left a (size f.toState (k*t))
  rw [Nat.mul_left_comm a k t] at hv
  exact Nat.le_trans hv (Nat.mul_le_mul_left k h)

theorem full (ht : t≤2*b) (h : Law t b a d C) : a*t≤d := by
  let k := C+1
  have hm := Nat.mul_le_mul_left k ht
  rw [Nat.mul_left_comm k 2 b] at hm
  obtain ⟨f,hd,hb,hv⟩ := Harbor.lower (k*b) (k*t) (by omega)
  have hh := h k f hd hb
  have hu : k*t≤reach f.toState (k*t) := by unfold Harbor.base at hv;omega
  have hl := Nat.mul_le_mul_left a hu
  rw [Nat.mul_left_comm a k t] at hl
  apply Nat.le_of_not_gt
  intro he
  have hx := Nat.mul_le_mul_left k (show d+1≤a*t from he)
  rw [Nat.mul_succ] at hx
  have : C<k := by unfold k;omega
  omega

theorem strict (hs : 2*a*(t+b)<3*d) (hk : Rebate.offset ((b+1)*a)≤k) :
    Fits t b a d k 0 := by
  intro f hf hb
  let u := (b+1)*a
  have hp := Rebate.active (p:=2*u) (q:=3*u) (a:=2*u+1) (by omega) (by omega)
  have hh := hp.finite f hf (k*t)
  rw [hb,show 3*u-2*u=u by omega,Nat.add_mul (2*u),Nat.one_mul,
    Nat.mul_assoc 3 u,Nat.mul_assoc 2 u (k*t),Nat.mul_assoc 2 u (k*b)] at hh
  have h₁ := Nat.mul_le_mul_left k (show 2*a*(t+b)+1≤3*d from hs)
  rw [Nat.mul_succ,Nat.mul_assoc 2 a,Nat.mul_left_comm k 2,
    Nat.mul_left_comm k a,Nat.mul_add k t b,Nat.mul_left_comm k 3] at h₁
  have h₂ := Nat.mul_le_mul_left (b+1) h₁
  rw [Nat.mul_add (b+1),Nat.mul_left_comm (b+1) 2,←Nat.mul_assoc (b+1) a,
    Nat.mul_add ((b+1)*a),Nat.succ_mul b k,Nat.mul_comm b k,
    Nat.mul_left_comm (b+1) 3] at h₂
  change 2*(u*(k*t)+u*(k*b))+(k*b+k)≤3*((b+1)*(k*d)) at h₂
  change Rebate.offset u≤k at hk
  rw [Nat.add_zero]
  apply Nat.le_of_mul_le_mul_left _ (show 0<b+1 by omega)
  rw [←Nat.mul_assoc (b+1) a]
  change u*reach f.toState (k*t)≤(b+1)*(k*d)
  omega

theorem interior (lo : 2*b<t) (hi : t<8*b) (ha : 0<a)
    (h : Law t b a d C) : 2*a*(t+b)<3*d := by
  let k := Harbor.scale (3*C+1)
  obtain ⟨f,hf,hb,hv⟩ := Harbor.interior b t (3*C+1) lo hi (by omega)
  have hh := h k f hf hb
  change 2*(k*t)+2*(k*b)+(3*C+1)≤3*reach f.toState (k*t) at hv
  have hu := Nat.mul_le_mul_left a hv
  rw [Nat.mul_add,Nat.mul_add a (2*(k*t)),Nat.mul_left_comm a 2 (k*t),
    Nat.mul_left_comm a 2 (k*b),Nat.mul_left_comm a 3] at hu
  have hw := Nat.mul_le_mul_right (3*C+1) (show 1≤a from ha)
  rw [Nat.one_mul] at hw
  apply Nat.lt_of_not_ge
  intro hs
  have hx := Nat.mul_le_mul_left k hs
  rw [Nat.mul_left_comm k 3,Nat.mul_assoc 2 a,Nat.mul_left_comm k 2,
    Nat.mul_left_comm k a,Nat.mul_add k t b,Nat.mul_add a] at hx
  omega

#print axioms additive
#print axioms full
#print axioms strict
#print axioms interior
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide

/-!
# Low-density boundary

Truncate the k=0 ratcheted rail (with B positive marks) at
time 8B, three queries before its documented endpoint. A
surplus of at least one site survives for every positive B.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide
open Survey
variable {b a d k C : Nat}

theorem edge_witness (B : Nat) (h : 0<B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      6*B+1≤reach f.toState (8*B) := by
  obtain ⟨f,hf,hb,n,hn,hv⟩ := family (k:=0) (B:=B) h
  have := Harbor.truncate f.toState (8*B) n
  exact ⟨f,hf,hb,by omega⟩

theorem edge_scale (a k b : Nat) : a*(6*(k*b))=k*(6*a*b) := by
  rw [Nat.mul_left_comm a 6,Nat.mul_left_comm a k b,Nat.mul_left_comm 6 k,
    Nat.mul_assoc 6 a b]

theorem edge_floor (hb : 0<b) (hk : 0<k) (h : Fits (8*b) b a d k C) :
    k*(6*a*b)+a≤k*d+C := by
  obtain ⟨f,hf,he,hv⟩ := edge_witness (k*b) (Nat.mul_pos hk hb)
  have hh := h f hf he
  rw [Nat.mul_left_comm k 8 b] at hh
  have hl := Nat.mul_le_mul_left a hv
  rw [Nat.mul_succ,edge_scale] at hl
  omega

theorem edge_ceiling (hd : 6*a*b≤d) : Law (8*b) b a d (2*a) := by
  intro k f _ hb
  have hv := Harbor.edge_low f (k*(8*b)) (by rw [hb,Nat.mul_left_comm k 8 b])
  rw [hb,Nat.mul_left_comm k 8 b] at hv
  have hm := Nat.mul_le_mul_left a (show reach f.toState (8*(k*b))≤6*(k*b)+2 by omega)
  rw [Nat.mul_add,edge_scale,Nat.mul_comm a 2] at hm
  rw [Nat.mul_left_comm k 8 b]
  have hh := Nat.mul_le_mul_left k hd
  omega

theorem edge_need (hb : 0<b) (h : Law (8*b) b a d C) : 6*a*b≤d := by
  have hh := edge_floor hb (by omega : 0<C+1) (h (C+1))
  apply Nat.le_of_not_gt
  intro hn
  have hm := Nat.mul_le_mul_left (C+1) (show d+1≤6*a*b from hn)
  rw [Nat.mul_succ] at hm
  omega

theorem edge_strict (hb : 0<b) (ha : 0<a) (h : Late (8*b) b a d) : 6*a*b<d := by
  obtain ⟨K,hK⟩ := h
  have hh := edge_floor hb (by omega : 0<K+1) (hK (K+1) (by omega))
  apply Nat.lt_of_not_ge
  intro hn
  have hm := Nat.mul_le_mul_left (K+1) hn
  omega

theorem edge_tie (hb : 0<b) (ha : 0<a) :
    Law (8*b) b a (6*a*b) (2*a) ∧
    (∀ C, Law (8*b) b a (6*a*b) C → a≤C) ∧
    ¬Late (8*b) b a (6*a*b) := by
  refine ⟨edge_ceiling (Nat.le_refl _),?_,fun h => Nat.lt_irrefl _ (edge_strict hb ha h)⟩
  intro C h
  have := edge_floor hb (show 0<1 by decide) (h 1)
  omega

#print axioms edge_witness
#print axioms edge_floor
#print axioms edge_ceiling
#print axioms edge_need
#print axioms edge_strict
#print axioms edge_tie
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide

/-!
# Exact ray criteria, including all zero parameters

At high density even zero intercept from the start is possible
at the critical coefficient. In the interior not even bounded
additive error works there. On the remaining boundary there is
a bounded additive law, but the intercept cannot be dropped
eventually.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide
variable {t b a d : Nat}

def Steady (t b a d : Nat) : Prop :=
  a=0 ∨ (t≤2*b ∧ a*t≤d) ∨ (2*b<t ∧ 2*a*(t+b)<3*d)

def Bounded (t b a d : Nat) : Prop :=
  Steady t b a d ∨ (t=8*b ∧ 6*a*b≤d)

instance (t b a d : Nat) : Decidable (Steady t b a d) := by
  unfold Steady;infer_instance
instance (t b a d : Nat) : Decidable (Bounded t b a d) := by
  unfold Bounded;infer_instance

theorem above (h : Steady t b a d) : Late t b a d := by
  rcases h with ha|⟨_,hd⟩|⟨_,hs⟩
  · subst a
    exact ⟨0,fun k _ => free (by simp) k⟩
  · exact ⟨0,fun k _ => free hd k⟩
  exact ⟨_,fun _ hk => strict hs hk⟩

theorem low_rewrite (a b : Nat) : 2*a*(8*b+b)=3*(6*a*b) := by
  rw [Nat.mul_assoc 2 a,Nat.mul_add a,Nat.mul_left_comm a 8,
    Nat.mul_assoc 6 a b]
  omega

theorem bounded_of_law (hi : t≤8*b) (h : ∃ C, Law t b a d C) :
    Bounded t b a d := by
  obtain ⟨C,hc⟩ := h
  by_cases ha : a=0
  · exact .inl (.inl ha)
  rcases (show t≤2*b ∨ 2*b<t by omega) with ht|ht
  · exact .inl (.inr (.inl ⟨ht,full ht hc⟩))
  rcases (show t<8*b ∨ t=8*b by omega) with hh|hh
  · exact .inl (.inr (.inr ⟨ht,interior ht hh (by omega) hc⟩))
  subst t
  exact .inr ⟨rfl,edge_need (by omega) hc⟩

theorem late_iff (hi : t≤8*b) : Late t b a d ↔ Steady t b a d := by
  refine ⟨?_,above⟩
  intro h
  rcases bounded_of_law hi (additive h) with hs|⟨ht,_⟩
  · exact hs
  subst t
  by_cases ha : a=0
  · exact .inl ha
  by_cases hb : b=0
  · subst b
    exact .inr (.inl (by simp))
  have hh := edge_strict (by omega) (by omega) h
  exact .inr (.inr ⟨by omega,by rw [low_rewrite];omega⟩)

theorem exists_iff (hi : t≤8*b) :
    (∃ C, Law t b a d C) ↔ Bounded t b a d := by
  refine ⟨bounded_of_law hi,?_⟩
  rintro (hs|⟨ht,hd⟩)
  · exact additive (above hs)
  subst t
  exact ⟨_,edge_ceiling hd⟩

theorem decisions (hi : t≤8*b) :
    (decide (Steady t b a d)=true ↔ Late t b a d) ∧
    (decide (Bounded t b a d)=true ↔ ∃ C, Law t b a d C) := by
  rw [decide_eq_true_eq,decide_eq_true_eq,late_iff hi,exists_iff hi]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms above
#print axioms bounded_of_law
#print axioms late_iff
#print axioms exists_iff
#print axioms decisions
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide
