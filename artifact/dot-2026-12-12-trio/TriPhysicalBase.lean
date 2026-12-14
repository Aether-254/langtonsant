import TriSound
import TriMetrics

/-!
# Physical consequences of the closed width-fourteen three-column table

The endpoint set is an overapproximation, not a list of realized words.
The first launch at X−2 uses the independently proved height-six bound.
-/
namespace LangtonsAnt.ExposedColumn.Trio.Certified
open Duet.Certified (cost usage seen raw)
open Lift

variable {X B : Int} {s : State} {N : Nat}

private theorem raw_endpoint (X B : Int) (q : Board) (f : Nat → Int)
    (n : Nat) (hn : n≤15) :
    raw (seen X B q) f n = sum (entry X B q f) n := by
  unfold raw
  induction n with
  | zero => rfl
  | succ n ih =>
    have hbit : (seen X B q).testBit n = q (site X B n) := by
      rw [seen,column,pack_segment,Nat.zero_add,decide_eq_true (by omega : n<2*7+1),
        Bool.true_and]
    rw [sum,sum,ih (by omega),entry,hbit]

private theorem initial_zero (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false)
    (f : Nat → Int) (n : Nat) : sum (entry X B s.board f) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,ih,entry,hw _ (by simp [site];omega)]
    simp

/-- The two cumulative port inequalities exclude simultaneous saturation
of E4 and E6, and of E8 and E10. The two equality patterns are necessary,
not claimed to occur on a physical path. -/
theorem endpoint_of_closed (htab : Closed table) (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X)
    (hend : (run s N).pos.1 < X) :
    let b := seen X B (run s N).board
    b ∈ trimmed ∧ returns X s N ≤ 12 ∧
    (returns X s N = 12 ↔ b=0x5220 ∨ b=0x5fa0) ∧
    arrivals X (B+4) s N + arrivals X (B+6) s N ≤ 2 ∧
    arrivals X (B+8) s N + arrivals X (B+10) s N ≤ 6 ∧
    (∀ h : Nat, h≤14 → h%2=0 →
      arrivals X (B+h) s N ≤ quota h ∧ usage b h = arrivals X (B+h) s N) := by
  have ctx : Context s X B N := ⟨hx,hw,ha,hs,hedge,hend⟩
  obtain ⟨b,hb,hl,hm⟩ := sound htab ctx
  have key : seen X B (run s N).board=b := by
    rw [seen,pack_mask (m:=7) hm,Nat.mod_eq_of_lt hb]
  have hex : Exposed s X B 7 N := fun i hi => ⟨hedge i hi,fun _ => hs i hi⟩
  have cost_eq : cost b = returns X s N := by
    have h := moment_exact ha (by omega) hex hend
    unfold moment value at h
    rw [initial_zero hw,Int.sub_zero] at h
    rw [←key,cost,raw_endpoint _ _ _ _ _ (by decide)]
    exact h
  have hne : b ≠ 0x18 := by
    have h := Duet.Certified.endpoint353 (by omega : s.pos.1<X-10)
      (fun p hp => hw p (by omega)) ha hs hedge hend
    rw [key] at h
    intro he
    rw [he] at h
    exact Duet.Certified.nodup.not_mem_erase h
  have huse (h : Nat) (hh : h≤14) (hp : h%2=0) :
      usage b h = arrivals X (B+h) s N := by
    have t := arrivals_exact (h:=h) ha (by omega) hex hend hh hp
    unfold score prefixMass at t
    rw [initial_zero hw,initial_zero hw,Int.neg_zero,Int.sub_zero,Int.sub_zero] at t
    rw [←key,usage,raw_endpoint _ _ _ _ _ (by omega),raw_endpoint _ _ _ _ _ (by omega)]
    exact t
  obtain ⟨hmx,heq,h46,h810,hport⟩ := stats_of_live hl
  dsimp only
  rw [key]
  refine ⟨(List.mem_erase_of_ne hne).mpr ((live_iff b).mp hl),by omega,⟨fun h => heq (by omega),?_⟩,
    ?_,?_,?_⟩
  · intro h
    have hv : cost b=12 := by
      rcases h with rfl|rfl <;> decide +kernel
    omega
  · rw [huse 4 (by decide) (by decide),huse 6 (by decide) (by decide)] at h46
    change (arrivals X (B+4) s N:Int) + arrivals X (B+6) s N ≤ 2 at h46
    omega
  · rw [huse 8 (by decide) (by decide),huse 10 (by decide) (by decide)] at h810
    change (arrivals X (B+8) s N:Int) + arrivals X (B+10) s N ≤ 6 at h810
    omega
  intro h hh hp
  exact ⟨by have := huse h hh hp;have := hport h hh hp;omega,huse h hh hp⟩

theorem capacity_of_closed (htab : Closed table) (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X) :
    returns X s N ≤ 12 := by
  obtain ⟨k,hk,hxk,he⟩ := completed_prefix (show s.pos.1<X by omega) N
  rw [he]
  exact (endpoint_of_closed htab hx hw ha (fun i hi => hs i (by omega))
    (fun i hi => hedge i (by omega)) hxk).2.1

theorem record_of_closed (htab : Closed table) (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i<N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hr : (run s N).pos.1=X+1)
    (hfirst : ∀ i, i<N → (run s i).pos.1<X+1) :
    (entries X s N).length ≤ 13 := by
  have hf : Fresh X B 7 s.board := fun i _ => hw _ (by simp [site];omega)
  have h := (first_record_capacity ha (by omega) hf hr hfirst
    (fun i hi _ => hs i hi)).1
  cases N with
  | zero => rw [run_zero] at hr;omega
  | succ n =>
    have bound := capacity_of_closed (N:=n) htab hx hw ha (fun i hi => hs i (by omega))
      (fun i hi => by have := hfirst i (by omega);omega)
    rw [h,returns_succ,ite_eq_right (by omega)]
    omega

#print axioms endpoint_of_closed
#print axioms capacity_of_closed
#print axioms record_of_closed
end LangtonsAnt.ExposedColumn.Trio.Certified
