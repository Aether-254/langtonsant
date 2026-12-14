import DuetCodes

/-!
# A physical two-column cap for exposed diagonal span fourteen

The single-column language admits 21 returns. Tracking the penultimate
column and the preceding west exit reduces this to at most 17. Exactly
one remaining mask can attain 17 in the verified overapproximation.
This is a necessary condition; no realizability claim is made.
-/
namespace LangtonsAnt.ExposedColumn.Duet.Certified
open Lift

variable {X B : Int} {s : State} {N : Nat}

def seen (X B : Int) (q : Board) : Nat := pack (column X B 7 q)

private theorem raw_eq {b : Nat} {q : Board} (hm : Tape X B q b)
    (f : Nat → Int) (n : Nat) (hn : n ≤ 15) :
    sum (entry X B q f) n = raw b f n := by
  unfold raw
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : weight (site X B n) = B+n := by simp [site,weight];omega
    have hs : q (site X B n) = b.testBit n := by
      rw [hm _ (by simp [site]) (by omega) (by omega),hw]
      simp [site,show (B+(n:Int)-B).toNat=n by omega]
    rw [sum,sum,ih (by omega),entry,hs]

private theorem initial_zero (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p=false)
    (f : Nat → Int) (n : Nat) : sum (entry X B s.board f) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,ih,entry,hw _ (by simp [site];omega)]
    simp

/-- The exact count vector is read from the physical endpoint. The
weaker five-column white margin suffices for all the numeric bounds. -/
theorem endpoint (hx : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X)
    (hend : (run s N).pos.1 < X) :
    let b := seen X B (run s N).board
    b ∈ group1 ∧ returns X s N ≤ 17 ∧
    (returns X s N = 17 → b=0x5688) ∧
    (∀ h : Nat, h≤14 → h%2=0 →
      arrivals X (B+h) s N ≤ quota h ∧ usage b h = arrivals X (B+h) s N) := by
  have ctx : Context s (X-1) B N :=
    ⟨by omega,fun p hp => hw p (by omega),ha,hs,
      fun i hi => by have := hedge i hi;omega,by omega⟩
  obtain ⟨b,hb,hl,hm⟩ := sound closed ctx
  rw [show X-1+1=X by omega] at hm
  have key : seen X B (run s N).board=b := by
    rw [seen,pack_mask (m:=7) hm,Nat.mod_eq_of_lt hb]
  have hex : Exposed s X B 7 N :=
    fun i hi => ⟨hedge i hi,fun _ => hs i hi⟩
  have cost_eq : cost b = returns X s N := by
    have h := moment_exact ha (by omega) hex hend
    unfold moment value at h
    rw [raw_eq hm _ _ (by decide),initial_zero hw,Int.sub_zero] at h
    exact h
  obtain ⟨hmx,heq,hport⟩ := stats_of_live hl
  dsimp only
  rw [key]
  refine ⟨(live_iff b).mp hl,by omega,fun h => heq (by omega),?_⟩
  intro h hh hp
  have huse : usage b h = arrivals X (B+h) s N := by
    have t := arrivals_exact (h:=h) ha (by omega) hex hend hh hp
    unfold score prefixMass at t
    rw [raw_eq hm _ _ (by omega),raw_eq hm _ _ (by omega),initial_zero hw,initial_zero hw,
      Int.neg_zero,Int.sub_zero,Int.sub_zero] at t
    exact t
  exact ⟨by have := hport h hh hp;omega,huse⟩

/-- A longer fresh margin additionally rules out the isolated E4 return. -/
theorem endpoint353 (hx : s.pos.1 < X-10)
    (hw : ∀ p : Point, X-10 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X)
    (hend : (run s N).pos.1 < X) :
    seen X B (run s N).board ∈ codes := by
  have hg : Guard s X B N :=
    ⟨ha,by omega,fun p hp => hw p (by unfold Oblique.Gap.Corner.focus at hp;omega),
      hedge,fun i hi _ => (hs i hi).1⟩
  have hne : seen X B (run s N).board ≠ 0x18 := by
    intro he
    have bit (j : Nat) (hj : j≤14) :
        (0x18:Nat).testBit j = (run s N).board (site X B j) := by
      rw [←he,seen,column,pack_segment,Nat.zero_add,decide_eq_true (by omega : j<2*7+1),
        Bool.true_and]
    have h3 : (run s N).board (site X B 3) = true := (bit 3 (by decide)).symm
    obtain ⟨j,hj,hj',hbit⟩ := high_ink (m:=7) hg hx
      (fun p hp => hw p (by unfold WhiteBarrier.RecordCorner.Nested.zone at hp;omega))
      (fun i hi _ => (hs i hi).1) (fun i hi _ => (hs i hi).2)
      (fun i _ => hw _ (by simp [site];omega)) hend ⟨3,by decide,h3⟩
    rw [←bit j hj',Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 24 < 2^6)
      (Nat.pow_le_pow_right (by decide) hj))] at hbit
    contradiction
  exact (List.mem_erase_of_ne hne).mpr
    (endpoint (by omega) (fun p hp => hw p (by omega)) ha hs hedge hend).1

/-- No endpoint restriction is needed to count completed returns. -/
theorem capacity17 (hx : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X) :
    returns X s N ≤ 17 := by
  obtain ⟨k,hk,hxk,he⟩ := completed_prefix (show s.pos.1<X by omega) N
  rw [he]
  exact (endpoint hx hw ha (fun i hi => hs i (by omega))
    (fun i hi => hedge i (by omega)) hxk).2.1

/-- At the first crossing of the next column there were at most 18
entries into X, including the final transfer. -/
theorem record18 (hx : s.pos.1 < X-5)
    (hw : ∀ p : Point, X-5 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i<N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hr : (run s N).pos.1=X+1)
    (hfirst : ∀ i, i<N → (run s i).pos.1<X+1) :
    (entries X s N).length ≤ 18 := by
  have hf : Fresh X B 7 s.board := fun i _ => hw _ (by simp [site];omega)
  have h := (first_record_capacity ha (by omega) hf hr hfirst
    (fun i hi _ => hs i hi)).1
  cases N with
  | zero => rw [run_zero] at hr;omega
  | succ n =>
    have bound := capacity17 (N:=n) hx hw ha (fun i hi => hs i (by omega))
      (fun i hi => by have := hfirst i (by omega);omega)
    rw [h,returns_succ,ite_eq_right (by omega)]
    omega

#print axioms endpoint
#print axioms endpoint353
#print axioms capacity17
#print axioms record18
end LangtonsAnt.ExposedColumn.Duet.Certified

