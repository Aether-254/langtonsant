import BasinSprayTokens
import BasinReach

/-!
# Black first visits on unrestricted translating backgrounds

Only full-drift rank-zero classes with a black first read can spoil
a late column. The filtering below retains their actual normalized
period phases; black reads at higher stable rank are not charged.
-/
namespace LangtonsAnt.Basin.Spray
open Ripple.Fibre

def dark (P : Nat) (w : Nat → Bool) :=
  (rankZeroReps P w).filter w

def stains (s : State) (P : Nat) (v : Point) :=
  (dark P (readColor s)).map fun i => phaseLabel v (run s i).pos

variable {s : State} {N P T t i : Nat} {X Y : Int} {v : Point}

theorem rank_color (h : HighwayFrom s 0 P v) (k i : Nat) :
    readColor s (P*k+i)=readColor s i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show P*k+P+i=P*k+i+P by omega,
      h.reads_periodic (n:=P*k+i) (Nat.zero_le _),ih]

theorem pigment (h : HighwayFrom s 0 P v) (hp : 0<P) (ht : 2*P*P≤t)
    (hf : Fresh s t) (hb : s.board (run s t).pos=true) :
    phaseLabel v (run s t).pos∈stains s P v := by
  have hk := (Nat.le_div_iff_mul_le hp).mpr ht
  have hj := Nat.mod_lt t hp
  have ht' := Nat.div_add_mod t P
  have hr := (block_fresh h hp hk hj).mp (by rwa [ht'])
  have hw : readColor s (t%P)=true := by
    rw [←rank_color h (t/P),ht',readColor,Ripple.untouched _ _ hf,hb]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem_rankZeroReps.mpr ⟨hj,hr⟩,hw⟩,
    by simpa only [ht'] using (shift_label h (t/P) (t%P)).symm⟩

theorem late_stain (h : HighwayFrom s 0 P v) (hp : 0<P)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X)
    (hx : X≤(run s t).pos.1) (hb : s.board (run s t).pos=true) :
    phaseLabel v (run s t).pos∈stains s P v := by
  obtain ⟨j,hj,hf⟩ := exists_first_nat (fun n => (run s n).pos=(run s t).pos) ⟨t,rfl⟩
  have ht : 2*P*P≤j := by
    apply Nat.le_of_not_lt; intro hk
    have hh := hg j hk
    rw [hj] at hh; omega
  have hw : Fresh s j := fun i hi he => hf i hi (he.trans hj)
  rw [←hj]
  exact pigment h hp ht hw (by rwa [hj])

end LangtonsAnt.Basin.Spray
