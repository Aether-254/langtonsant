import SevenPeriod
import DiagonalColumnPeriodBound

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

/-- Hypothesis furnished by a fresh-cut transfer paying every launch
with nine entries, directly or on the cut nine columns ahead. -/
def NinthTransfer : Prop :=
  ∀ {s : State} {X : Int} {N : Nat}, s.pos.1<X →
    (∀ p : Point, X≤p.1 → s.board p=false) → X+13≤(run s N).pos.1 →
    9≤(eastEntries X s N).length ∨ 9≤(eastEntries (X+9) s N).length

private theorem entries_mono (s : State) (X : Int) {N M : Nat} (h : N≤M) :
    (eastEntries X s N).length≤(eastEntries X s M).length := by
  apply (List.filter_sublist.nodup List.nodup_range).length_le_of_subset
  intro i hi
  obtain ⟨hN,hc⟩ := mem_eastEntries.mp hi
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

private theorem crossing_shift {s : State} {P : Nat} {y X : Int}
    (h : HighwayFrom s 0 P (3,y)) (j i : Nat) :
    Crossing (X+3*(j:Int)) s (P*j+i) ↔ Crossing X s i := by
  have hp (t : Nat) (_ : 0≤t) :
      (run s (t+P)).pos.1=(run s t).pos.1+3 :=
    congrArg Prod.fst (h t (Nat.zero_le _)).1
  have hx (i : Nat) : (run s (P*j+i)).pos.1=(run s i).pos.1+3*(j:Int) := by
    simpa only [Nat.zero_add,Int.mul_comm] using x_period_blocks hp j i
  unfold Crossing East
  rw [hx,show P*j+i+1=P*j+(i+1) by omega,hx]
  omega

private theorem entries_shift_forward {s : State} {P N : Nat} {y X : Int}
    (h : HighwayFrom s 0 P (3,y)) (j : Nat) :
    (eastEntries X s N).length≤(eastEntries (X+3*(j:Int)) s (P*j+N)).length := by
  let l := (eastEntries X s N).map (fun i => P*j+i)
  have hnd : l.Nodup := by
    unfold l List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hij he => hij (by omega)) (List.filter_sublist.nodup List.nodup_range)
  simpa only [l,List.length_map] using hnd.length_le_of_subset (show l⊆eastEntries (X+3*(j:Int)) s (P*j+N) by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hm,hc⟩ := mem_eastEntries.mp he
    exact mem_eastEntries.mpr ⟨Nat.add_lt_add_left hm _,(crossing_shift h j e).mpr hc⟩)

private theorem entries_shift_back_three {s : State} {P N : Nat} {y X : Int}
    (h : HighwayFrom s 0 P (3,y)) (hx : s.pos.1+3*(P:Int)< X+9) :
    (eastEntries (X+9) s (P*3+N)).length≤(eastEntries X s N).length := by
  let l := (eastEntries (X+9) s (P*3+N)).map (fun i => i-P*3)
  have hk {i : Nat} (hi : i∈eastEntries (X+9) s (P*3+N)) : P*3≤i := by
    obtain ⟨_,hc⟩ := mem_eastEntries.mp hi
    have hcross := congrArg Prod.fst (crossing_pose hc).1
    have he := x_le_xstart_add_time s (i+1)
    omega
  have hnd : l.Nodup := by
    unfold l List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem (l:=eastEntries (X+9) s (P*3+N)) ?_
      (List.filter_sublist.nodup List.nodup_range)
    intro i j hi hj hne he
    have := hk hi
    have := hk hj
    exact hne (by omega)
  simpa only [l,List.length_map] using hnd.length_le_of_subset (show l⊆eastEntries X s N by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hn,hc⟩ := mem_eastEntries.mp he
    have hk' := hk he
    apply mem_eastEntries.mpr
    refine ⟨by omega,?_⟩
    apply (crossing_shift (X:=X) h 3 (e-P*3)).mp
    simpa only [show 3*((3:Nat):Int)=9 by decide,show P*3+(e-P*3)=e by omega] using hc)

private theorem add_cut_right (s : State) (N : Nat) (Y : Int) (n : Nat) :
    total s N (Y+1) (n+1) = total s N Y n + (eastEntries (Y+1) s N).length := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change (total s N (Y+1) (n+1) + (eastEntries (Y+1-((n+1:Nat):Int)) s N).length) =
      (total s N Y n + (eastEntries (Y-n) s N).length) + (eastEntries (Y+1) s N).length
    rw [ih,show Y+1-((n+1:Nat):Int)=Y-n by omega]
    omega

theorem far_nine_crossings {s : State} {P : Nat} {y : Int}
    (transfer : NinthTransfer) (h : HighwayFrom s 0 P (3,y))
    (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X≥A, ∀ N, X+13≤(run s N).pos.1→9≤(eastEntries X s N).length := by
  obtain ⟨C,hC,hwhite⟩ := fresh_east_cut hf
  refine ⟨max C (s.pos.1+3*(P:Int)+1),fun X hX N he => ?_⟩
  rcases transfer (s:=s) (X:=X) (N:=N) (by omega) (fun p hp => hwhite p (by omega)) he with h9 | h9
  · exact h9
  · have hmono := entries_mono s (X+9) (N:=N) (M:=P*3+N) (by omega)
    have hback := entries_shift_back_three (X:=X) (N:=N) h (by omega)
    omega


private theorem three_cut_budget (s : State) (N : Nat) (X : Int) (k : Nat)
    (base : ∀ z : Int, X≤z → z<X+3*(k:Int) → 9≤(eastEntries z s N).length)
    (extra : ∀ j<k, 10≤(eastEntries (X+3*(j:Int)) s N).length) :
    28*k ≤ total s N (X+3*(k:Int)-1) (3*k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have h := ih
      (fun z hz ht => base z hz (by omega))
      (fun j hj => extra j (by omega))
    have h0 := extra k (by omega)
    have h1 := base (X+3*(k:Int)+1) (by omega) (by omega)
    have h2 := base (X+3*(k:Int)+2) (by omega) (by omega)
    let Y := X+3*(k:Int)-1
    change 28*k ≤ total s N Y (3*k) at h
    have he : X+3*((k+1:Nat):Int)-1=Y+1+1+1 := by dsimp [Y]; omega
    rw [he,show 3*(k+1)=3*k+1+1+1 by omega,add_cut_right,add_cut_right,add_cut_right]
    have e0 : Y+1=X+3*(k:Int) := by dsimp [Y]; omega
    have e1 : Y+1+1=X+3*(k:Int)+1 := by dsimp [Y]; omega
    have e2 : Y+1+1+1=X+3*(k:Int)+2 := by dsimp [Y]; omega
    rw [←e0] at h0
    rw [←e1] at h1
    rw [←e2] at h2
    omega

/-- Equality case for a 102-period translating tail with east shift three:
every sufficiently far cut admits exactly nine east entries, and at no
finite time can any of these cuts already have ten. This is conditional
only on the local ninth-entry transfer. -/
theorem three_columns_exact_nine {s : State} {y : Int} (transfer : NinthTransfer)
    (h : HighwayFrom s 0 102 (3,y)) (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X≥A,
      (∀ N, (eastEntries X s N).length≤9) ∧
      (∀ N, X+13≤(run s N).pos.1 → (eastEntries X s N).length=9) := by
  obtain ⟨A,hA⟩ := far_nine_crossings transfer h hf
  refine ⟨A,fun X hX => ?_⟩
  have hcap (N₀ : Nat) : (eastEntries X s N₀).length≤9 := by
    apply Nat.le_of_not_gt
    intro h10
    let a : Nat := N₀ + (X+13-s.pos.1).toNat+1
    let k : Nat := 28*a+1
    let N : Nat := 102*(a+k)
    have ha : X+13 ≤ s.pos.1+3*(a:Int) := by dsimp [a]; omega
    have ha₀ : N₀≤102*a := by dsimp [a]; omega
    have hxp (t : Nat) (_ : 0≤t) :
        (run s (t+102)).pos.1=(run s t).pos.1+3 :=
      congrArg Prod.fst (h t (Nat.zero_le _)).1
    have hxN : (run s N).pos.1=s.pos.1+3*((a+k:Nat):Int) := by
      simpa only [N,Nat.zero_add,Nat.add_zero,run_zero,Int.mul_comm] using x_period_blocks hxp (a+k) 0
    have hdir (j : Nat) : (run s (102*j)).dir=s.dir := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ,(h (102*j) (Nat.zero_le _)).2,ih]
    have hpN : phase (run s N)=phase s := by unfold phase N; rw [hdir]
    have hbase (z : Int) (hz : X≤z) (hhi : z<X+3*(k:Int)) :
        9≤(eastEntries z s N).length := by
      apply hA z (by omega) N
      omega
    have hextra (j : Nat) (hj : j<k) :
        10≤(eastEntries (X+3*(j:Int)) s N).length := by
      have hlo := entries_shift_forward (X:=X) (N:=N₀) h j
      have hjN : 102*j+N₀≤N := by dsimp [N]; omega
      have hmono := entries_mono s (X+3*(j:Int)) hjN
      omega
    have hbudget := three_cut_budget s N X k hbase hextra
    have hclock := clock s N (X+3*(k:Int)-1) (3*k)
    rw [hxN,hpN] at hclock
    have hbudget' : 28*(k:Int)≤(total s N (X+3*(k:Int)-1) (3*k):Int) := by exact_mod_cast hbudget
    dsimp [N,k] at *
    omega
  exact ⟨hcap,fun N hN => by have := hA X hX N hN; exact Nat.le_antisymm (hcap N) this⟩

#print axioms three_columns_exact_nine
#print axioms far_nine_crossings

end LangtonsAnt.FreshPieces
