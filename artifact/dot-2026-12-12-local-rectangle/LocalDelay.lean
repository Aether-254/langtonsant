import LocalFront
import WindowSpeed
import TenRectangle

/-!
# Crossing delays with unrestricted motion west of a fresh corridor

The replay of a launch is local: it begins in column X and stops on its
first visit west of X (hence in column X−1). Only the auxiliary record
test reaches over the ten preceding columns. None of the long gaps needs
a strip bound in columns strictly to the west of X−11.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Local
open RecordCorner EastExcursionReplay
open WidthTen (AtSeed CellMask Corridor)

variable {s : State} {X Y B : Int} {N : Nat}

structure Window (s : State) (X B : Int) (N : Nat) : Prop where
  start : s.pos.1 < X-10
  clean : CellMask (X-10) B s.board 0
  axis : (B+1)%2 = axisParity s
  strip : Corridor s (X-10) B N

theorem Window.shift (a : Window s X B N) (hy : X ≤ Y) : Window s Y B N := by
  refine ⟨by have := a.start; omega,?_,a.axis,fun i hi hx => a.strip i hi (by omega)⟩
  intro p hx hl hu
  simpa using a.clean p (by omega) hl hu

theorem Window.record (a : Window s X B N)
    {Y : Int} (hY : X ≤ Y) {t : Nat} (ht : t ≤ N)
    (hf : First s false Y t) : 6 ≤ weight (run s t).pos-B := by
  refine LocalFront.first_east_six s Y B a.axis (by have := a.start; omega) ?_ t hf
    (fun j hj hx => (a.strip j (by omega) (by omega)).1)
  intro p hp
  obtain ⟨h1,h2,h3⟩ := hp
  simpa using a.clean p (by omega) h2 (by omega)

def noSeed (X : Int) (early : Bool) (B : Int) (s : State) (N : Nat) : Prop :=
  early = true → ∀ j, j ≤ N → X ≤ (run s j).pos.1 → ¬ AtSeed B (run s j)

theorem verify_sound {early : Bool} {limit : Int} {accept : Nat → Bool} {f t b : Nat} {m : Int}
    (a : Window s X B N) (hg : noSeed X early B s N) (hend : X+limit ≤ (run s N).pos.1)
    (ht : t ≤ N) (hnear : X-1 ≤ (run s t).pos.1)
    (ha : CellMask X B (run s t).board b) (hv : seen s X m t)
    (hok : verify early limit accept f b m ((run s t).pos.1-X)
      (weight (run s t).pos-B) (run s t).dir = true) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧ ∃ c k,
      CellMask X B (run s u).board c ∧ seen s X k u ∧
      (-1 ≤ k ∧ k < 31) ∧ accept (encode c k) = true := by
  induction f generalizing t b m with
  | zero => contradiction
  | succ f ih =>
    have hy := a.strip t ht (by omega)
    rw [verify,ite_eq_right (by omega)] at hok
    by_cases hx : (run s t).pos.1-X < 0
    · rw [ite_eq_left hx,Bool.and_eq_true,decide_eq_true_eq] at hok
      exact ⟨t,Nat.le_refl _,ht,by omega,b,m,ha,hv,hok⟩
    have hx' : X ≤ (run s t).pos.1 := by omega
    have hvalid : ¬(m < (run s t).pos.1-X ∧ weight (run s t).pos-B < 6) := by
      intro hbad
      have hfirst : First s false (run s t).pos.1 t := by
        refine ⟨rfl,?_⟩
        intro j hj
        change (run s j).pos.1 < (run s t).pos.1
        have := hv j hj
        omega
      have := a.record hx' ht hfirst
      omega
    rw [ite_eq_right hx,ite_eq_right hvalid] at hok
    split at hok
    · rename_i hseed
      obtain ⟨he,hh,hd,hb⟩ := hseed
      have hmask := ha.shift hx'
      rw [hb] at hmask
      exact (hg he t ht hx' ⟨by omega,hd,hmask⟩).elim
    split at hok
    · contradiction
    rename_i hlt
    have htn : t+1 ≤ N := by
      by_cases h0 : t=N
      · rw [h0] at hlt; omega
      · omega
    have hv' : seen s X (max m ((run s t).pos.1-X)) (t+1) := by
      intro j hj
      by_cases he : j=t
      · subst j; exact Int.le_max_right _ _
      · exact Int.le_trans (hv j (by omega)) (Int.le_max_left _ _)
    have hs' := ha.flip_at hx' hy.1 hy.2
    have hbit := ha _ hx' hy.1 hy.2
    have hnext : X-1 ≤ (run s (t+1)).pos.1 := by
      rw [run_add]
      have := WidthTen.crossing_displacement (run s t) 1
      omega
    obtain ⟨u,hu,hu'⟩ := ih htn hnext hs' hv' (by
      simp only [run_succ,step,move_x,move_y,hbit]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      exact hok)
    exact ⟨u,by omega,hu'⟩

theorem start (a : Window s X B N) {T : MaskTree} (h : T.has 0 = true) :
    Waiting s X B N 0 (holds T) := by
  refine ⟨0,by omega,?_,[],rfl,by simp,by simp,0,-1,?_,?_,by decide,?_⟩
  · rw [run_zero]; have := a.start; omega
  · intro p hp hl hu
    rw [run_zero]
    simpa using a.clean p (by omega) hl hu
  · intro j hj; omega
  · rw [holds,show encode 0 (-1) = 0 by decide]; exact h

private theorem entry {t b : Nat} {m : Int}
    (hend : X ≤ (run s N).pos.1)
    (ht : t ≤ N) (hw : (run s t).pos.1 < X)
    (hm : CellMask X B (run s t).board b) (hseen : seen s X m t) (hl : -1 ≤ m) :
    ∃ e, t ≤ e ∧ e+1 ≤ N ∧ Crossing X s e ∧
      CellMask X B (run s (e+1)).board b ∧ seen s X m (e+1) := by
  let u := run s t
  have he : East X (run u (N-t)) := by
    dsimp only [u]
    rw [←run_add,Nat.add_sub_of_le ht]
    exact hend
  obtain ⟨k,hk,hkin,hmin⟩ := least_witness (fun k => East X (run u k)) (N-t) he
  have hkp : k ≠ 0 := by
    intro h0
    rw [h0,run_zero] at hkin
    change X ≤ (run s t).pos.1 at hkin
    omega
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have hgap := west_gap_preserves u (i+1) hmin
  have hre (j : Nat) : run u j = run s (t+j) := (run_add s t j).symm
  rw [hre,←Nat.add_assoc] at hkin hgap
  refine ⟨t+i,by omega,by omega,⟨?_,hkin⟩,?_,?_⟩
  · rw [←hre i]
    exact hmin _ (by omega)
  · intro p hp hlo hhi
    rw [←hgap p hp]
    exact hm _ hp hlo hhi
  · intro j hj
    by_cases h0 : j<t
    · exact hseen j h0
    · have h := hmin (j-t) (by omega)
      rw [hre,show t+(j-t)=j by omega] at h
      unfold East at h
      omega

theorem next {n f : Nat} {early : Bool} {limit : Int} {accept : Nat → Bool} {T : MaskTree}
    (a : Window s X B N) (hg : noSeed X early B s N)
    (hp : 0 ≤ limit) (hend : X+limit ≤ (run s N).pos.1)
    (hprev : Waiting s X B N n (holds T))
    (hok : T.all (guard early limit f accept) = true) : Waiting s X B N (n+1) accept := by
  obtain ⟨t,ht,hw,es,heq,hn,hes,b,m,hm,hseen,hlim,hin⟩ := hprev
  obtain ⟨e,he,heN,hc,hb,hv⟩ := entry (N:=N) (by omega) ht hw hm hseen hlim.1
  have hwest : (run s e).pos.1 < X := Int.lt_of_not_ge hc.1
  have hnxt : X ≤ (step (run s e)).pos.1 := hc.2
  have hx' : (run s (e+1)).pos.1 = X := congrArg Prod.fst (crossing_pose hc).1
  have he' : X-1 ≤ (run s e).pos.1 := by
    rw [run_add] at hx'
    have := WidthTen.crossing_displacement (run s e) 1
    omega
  obtain ⟨hx,hd,hy⟩ := WidthTen.launch_mem hwest hnxt
    (a.strip e (by omega) (by omega)).1 (a.strip (e+1) heN (by omega)).2 (a.axis.trans (axisParity_run s e).symm)
  have hg' := MaskTree.of_all hok hin
  have hs := List.all_eq_true.mp hg' _ hy
  have ha : encode b m / 32 = b := by unfold encode; omega
  have ha' : ((encode b m : Int)%32)-1 = m := by unfold encode; omega
  rw [ha,ha'] at hs
  have hcheck : verify early limit accept f b m ((run s (e+1)).pos.1-X)
        (weight (run s (e+1)).pos-B) (run s (e+1)).dir = true := by
    rw [run_succ,hx,Int.sub_self,hd]
    exact hs
  obtain ⟨u,hu,hu',hxu,hpost⟩ := verify_sound a hg hend heN (by omega) hb hv hcheck
  refine ⟨u,hu',hxu,e::es,by simp [heq],?_,?_,hpost⟩
  · exact List.nodup_cons.mpr ⟨fun he' => by have := (hes e he').1; omega,hn⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨by omega,hc⟩
    · have := hes _ hi
      exact ⟨by omega,this.2⟩

theorem wait8 {s : State} {X B : Int} {N : Nat}
    (a : Window s X B N) (hend : X+7 ≤ (run s N).pos.1)
    : Waiting s X B N 8 (holds d8) := by
  have h0 := start (T:=d0) a (by decide +kernel)
  have hg : noSeed X false B s N := by intro he; contradiction
  have h1 := next a hg (by decide : (0:Int) ≤ 7) hend h0 ok_d0
  have h2 := next a hg (by decide : (0:Int) ≤ 7) hend h1 ok_d1
  have h3 := next a hg (by decide : (0:Int) ≤ 7) hend h2 ok_d2
  have h4 := next a hg (by decide : (0:Int) ≤ 7) hend h3 ok_d3
  have h5 := next a hg (by decide : (0:Int) ≤ 7) hend h4 ok_d4
  have h6 := next a hg (by decide : (0:Int) ≤ 7) hend h5 ok_d5
  have h7 := next a hg (by decide : (0:Int) ≤ 7) hend h6 ok_d6
  have h8 := next a hg (by decide : (0:Int) ≤ 7) hend h7 ok_d7
  exact h8

theorem wait9 {s : State} {X B : Int} {N : Nat}
    (a : Window s X B N) (hend : X+13 ≤ (run s N).pos.1)
    (hg : noSeed X true B s N)
    : Waiting s X B N 9 (holds d9) := by
  have h8 := wait8 a (by omega)
  have h9 := next a hg (by decide : (0:Int) ≤ 13) hend h8 ok_d8
  exact h9

theorem wait10 {s : State} {X B : Int} {N : Nat}
    (a : Window s X B N) (hend : X+13 ≤ (run s N).pos.1)
    (hg : noSeed X true B s N)
    : Waiting s X B N 10 (fun _ => true) := by
  have h9 := wait9 a (by omega) hg
  have h10 := next a hg (by decide : (0:Int) ≤ 13) hend h9 ok_d9
  exact h10

theorem nine_entries (a : Window s X B N) (hend : X+7 ≤ (run s N).pos.1) :
    9 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait8 a hend)

theorem eleven_entries (a : Window s X B N) (hend : X+13 ≤ (run s N).pos.1)
    (hn : ∀ j, j ≤ N → X ≤ (run s j).pos.1 → ¬ WidthTen.AtSeed B (run s j)) :
    11 ≤ (eastEntries X s N).length :=
  arrivals (by omega) (wait10 a hend (fun _ => hn))

theorem nonseed_delay (a : Window s X B N) (hx : X ≤ (run s N).pos.1)
    (hn : ∀ j, j ≤ N → X ≤ (run s j).pos.1 → ¬ WidthTen.AtSeed B (run s j)) :
    2*((run s N).pos.1-s.pos.1) + 32*((((run s N).pos.1-X-6).toNat):Int) +
      8*((((run s N).pos.1-X-12).toNat):Int) ≤ (N:Int)+1 :=
  charge_cuts (s:=s) (X:=X) (N:=N) (A:=((run s N).pos.1-X-6).toNat)
    (C:=((run s N).pos.1-X-12).toNat)
    (by have := a.start; omega) hx (by omega) (by omega)
    (fun j hj => nine_entries (a.shift (Y:=X+j) (by omega)) (by omega))
    (fun j hj => eleven_entries (a.shift (Y:=X+j) (by omega)) (by omega)
      (fun i hi hx => hn i hi (by omega)))

theorem delay (a : Window s X B N) (hx : X ≤ (run s N).pos.1) :
    2*((run s N).pos.1-s.pos.1) + 32*((((run s N).pos.1-X-6).toNat):Int) ≤ (N:Int)+1 := by
  have h := charge_cuts (s:=s) (X:=X) (N:=N) (A:=((run s N).pos.1-X-6).toNat) (C:=0)
    (by have := a.start; omega) hx (by omega) (Nat.zero_le _)
    (fun j hj => nine_entries (a.shift (Y:=X+j) (by omega)) (by omega)) (by intro j hj; omega)
  omega

/-- Localized version of the seed witness; in fact the nonseed estimate
records the sharper actual starting column. -/
theorem fast_seed (a : Window s X B N)
    (hfast : (N:Int)+267 < 42*((run s N).pos.1-X)) :
    ∃ j, j ≤ N ∧ X ≤ (run s j).pos.1 ∧ WidthTen.AtSeed B (run s j) := by
  apply Classical.byContradiction
  intro hnone
  have hn : ∀ j, j ≤ N → X ≤ (run s j).pos.1 → ¬ WidthTen.AtSeed B (run s j) :=
    fun j hj hx hs => hnone ⟨j,hj,hx,hs⟩
  have hstart := a.start
  have := nonseed_delay a (by omega) hn
  omega

#print axioms nine_entries
#print axioms eleven_entries
#print axioms nonseed_delay
#print axioms delay
#print axioms fast_seed

end LangtonsAnt.WhiteBarrier.RecordDelay.Local
