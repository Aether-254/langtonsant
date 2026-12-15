import BasinFordLedger

/-!
# Separate horizontal and vertical labels at the discovery threshold

The entrance axis is a function of the queried site, by the
conserved parity. It therefore agrees with the first visit and is
unchanged on passing to a stable representative.
-/
namespace LangtonsAnt.Basin.Gap
open Tier Spray Ford Ripple.Fibre

def axis (s : State) (t : Nat) := (run s t).dir.horizontal

def events (s : State) (P : Nat) (b : Bool) :=
  (rankZeroReps P (readColor s)).filter fun t => decide (axis s t=b)

def bucket (s : State) (P : Nat) (v : Point) (b : Bool) :=
  (events s P b).map fun i => phaseLabel v (run s i).pos

def Single (s : State) (X : Int) (b : Bool) :=
  ∀ ⦃i j : Nat⦄, (run s i).pos.1=X → (run s j).pos.1=X →
    axis s i=b → axis s j=b → (run s i).pos=(run s j).pos

def Thin (s : State) (A : Int) (b : Bool) :=
  ∀ X, A≤X → Single s X b

variable {s : State} {i j P t : Nat} {X : Int} {v : Point} {b : Bool}

theorem axes (h : (run s i).pos=(run s j).pos) : axis s i=axis s j := by
  have he := (axisParity_run s i).trans (axisParity_run s j).symm
  unfold axisParity at he
  rw [h] at he
  unfold axis
  cases ha : (run s i).dir.horizontal <;> cases hb : (run s j).dir.horizontal <;>
    simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;> first | rfl | omega

theorem shift_axis (h : HighwayFrom s 0 P v) (k i : Nat) :
    axis s (P*k+i)=axis s i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show P*k+P+i=P*k+i+P by omega]
    unfold axis at ih ⊢
    rw [(h _ (Nat.zero_le _)).2,ih]

theorem occupied_site (h : HighwayFrom s 0 P v) (hp : 0<P)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<(run s t).pos.1)
    (hb : axis s t=b) :
    phaseLabel v (run s t).pos∈bucket s P v b := by
  obtain ⟨j,hj,hf⟩ := exists_first_nat (fun r => (run s r).pos=(run s t).pos) ⟨t,rfl⟩
  have ht : 2*P*P≤j := by
    apply Nat.le_of_not_lt
    intro hk
    have hh := hg j hk
    rw [hj] at hh
    omega
  have hw : Fresh s j := fun i hi he => hf i hi (he.trans hj)
  have hk := (Nat.le_div_iff_mul_le hp).mpr ht
  have ha := Nat.mod_lt j hp
  have he := Nat.div_add_mod j P
  have hr := (block_fresh h hp hk ha).mp (by rwa [he])
  have hd : axis s (j%P)=b := by
    rw [←shift_axis h (j/P) (j%P),he,axes hj,hb]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨mem_rankZeroReps.mpr ⟨ha,hr⟩,decide_eq_true hd⟩,
    by simpa only [he,hj] using (shift_label h (j/P) (j%P)).symm⟩

theorem partition (s : State) (P : Nat) (v : Point) :
    (bucket s P v true).length+(bucket s P v false).length=
      (rankZeroReps P (readColor s)).length := by
  rw [bucket,bucket,List.length_map,List.length_map,events,events]
  induction rankZeroReps P (readColor s) with
  | nil => rfl
  | cons i xs ih => simp at ih; cases h : axis s i <;> simp [h] <;> omega

end LangtonsAnt.Basin.Gap
