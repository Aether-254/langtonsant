import SubbandMask
import LocalFront
import WindowDelay
import TenCrossing

/-!
# Fresh-corridor launch replay at arbitrary stride

This verifier records a running east frontier and invokes an exact
eleven-level projection to test embedded seeds. It proves a lower bound
on the number of *actual* east entries before a specified endpoint.
No estimate on the time or the path of a west gap is used.
-/

namespace LangtonsAnt.WhiteBarrier.SubDelay
open RecordCorner EastExcursionReplay
open Subband (Mask Embedded gate)
open RecordDelay (seen encode holds)

variable {s : State} {X Y B : Int} {N w : Nat}

structure Window (w : Nat) (s : State) (X B : Int) (N : Nat) : Prop where
  width : 10 ≤ w
  start : s.pos.1 < X-10
  clean : Mask w (X-10) B s.board 0
  axis : (B+1)%2 = axisParity s
  strip : ∀ j, j ≤ N → X-11 ≤ (run s j).pos.1 →
    B ≤ weight (run s j).pos ∧ weight (run s j).pos < B+w

theorem Window.shift (a : Window w s X B N) (hy : X ≤ Y) : Window w s Y B N := by
  refine ⟨a.width,by have := a.start; omega,?_,a.axis,fun i hi hx => a.strip i hi (by omega)⟩
  intro p hx hl hu
  simpa using a.clean p (by omega) hl hu

theorem Window.record (a : Window w s X B N)
    {Y : Int} (hY : X ≤ Y) {t : Nat} (ht : t ≤ N)
    (hf : First s false Y t) : 6 ≤ weight (run s t).pos-B := by
  refine LocalFront.first_east_six s Y B a.axis (by have := a.start; omega) ?_ t hf
    (fun j hj hx => (a.strip j (by omega) (by omega)).1)
  intro p hp
  obtain ⟨h1,h2,h3⟩ := hp
  have := a.width
  simpa using a.clean p (by omega) h2 (by omega)

def noSeed (w : Nat) (X : Int) (early : Bool) (B : Int) (s : State) (N : Nat) : Prop :=
  early = true → ∀ j, j ≤ N → X ≤ (run s j).pos.1 → ¬ Embedded w B (run s j)

def verify (w : Nat) (early : Bool) (limit : Int) (accept : Nat → Bool) :
    Nat → Nat → Int → Int → Int → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1,b,m,x,h,d =>
    if h < 0 ∨ (w:Int) ≤ h then true
    else if x < 0 then decide (-1 ≤ m ∧ m < 31) && accept (encode b m)
    else if m < x ∧ h < 6 then true
    else if early = true ∧ gate w b x.toNat h d = true then true
    else if limit ≤ x then false
    else
      let i := w*x.toNat + h.toNat
      let d' := turn (b.testBit i) d
      verify w early limit accept f (b ^^^ 2^i) (max m x) (x+dx d') (h+dy d') d'

theorem verify_sound {early : Bool} {limit : Int} {accept : Nat → Bool} {f t b : Nat} {m : Int}
    (a : Window w s X B N) (hg : noSeed w X early B s N) (hend : X+limit ≤ (run s N).pos.1)
    (ht : t ≤ N) (hnear : X-1 ≤ (run s t).pos.1)
    (ha : Mask w X B (run s t).board b) (hv : seen s X m t)
    (hok : verify w early limit accept f b m ((run s t).pos.1-X)
      (weight (run s t).pos-B) (run s t).dir = true) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧ ∃ c k,
      Mask w X B (run s u).board c ∧ seen s X k u ∧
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
      exact (hg hseed.1 t ht hx' ((Subband.gate_iff ha hx').mp hseed.2)).elim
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

def Waiting (w : Nat) (s : State) (X B : Int) (N n : Nat) (p : Nat → Bool) : Prop :=
  ∃ t, t ≤ N ∧ (run s t).pos.1 < X ∧
    ∃ es : List Nat, es.length = n ∧ es.Nodup ∧
      (∀ e ∈ es, e < t ∧ Crossing X s e) ∧ ∃ b m,
        Mask w X B (run s t).board b ∧ seen s X m t ∧
        (-1 ≤ m ∧ m < 31) ∧ p (encode b m) = true

theorem start (a : Window w s X B N) {T : MaskTree} (h : T.has 0 = true) :
    Waiting w s X B N 0 (holds T) := by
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
    (hm : Mask w X B (run s t).board b) (hseen : seen s X m t) (hl : -1 ≤ m) :
    ∃ e, t ≤ e ∧ e+1 ≤ N ∧ Crossing X s e ∧
      Mask w X B (run s (e+1)).board b ∧ seen s X m (e+1) := by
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

def launches (w : Nat) : List Nat :=
  (List.range ((w-1)/2)).map (fun j => 2*(j+1))

theorem launch_mem {e : Nat} (hc : Crossing X s e)
    (hl : B ≤ weight (run s e).pos) (hu : weight (run s (e+1)).pos < B+w)
    (ha : (B+1)%2 = axisParity s) :
    0 ≤ weight (run s (e+1)).pos-B ∧ (weight (run s (e+1)).pos-B).toNat ∈ launches w := by
  have hd := (crossing_pose hc).2
  have he : weight (run s (e+1)).pos =
      weight (run s e).pos + dy (run s (e+1)).dir := move_y _ _
  have hp := ha.trans (axisParity_run s (e+1)).symm
  unfold axisParity at hp
  rw [hd] at hp he
  change (B+1)%2 = (weight (run s (e+1)).pos + 1)%2 at hp
  change weight (run s (e+1)).pos = weight (run s e).pos + 1 at he
  refine ⟨by omega,List.mem_map.mpr ⟨(weight (run s (e+1)).pos-B).toNat/2-1,
    List.mem_range.mpr (by omega),by omega⟩⟩

def guard (w : Nat) (early : Bool) (limit : Int) (f : Nat)
    (accept : Nat → Bool) (v : Nat) : Bool :=
  (launches w).all fun h =>
    verify w early limit accept f (v/32) ((v%32:Int)-1) 0 h .east

theorem next {n f : Nat} {early : Bool} {limit : Int} {accept : Nat → Bool} {T : MaskTree}
    (a : Window w s X B N) (hg : noSeed w X early B s N)
    (hp : 0 ≤ limit) (hend : X+limit ≤ (run s N).pos.1)
    (hprev : Waiting w s X B N n (holds T))
    (hok : T.all (guard w early limit f accept) = true) : Waiting w s X B N (n+1) accept := by
  obtain ⟨t,ht,hw,es,heq,hn,hes,b,m,hm,hseen,hlim,hin⟩ := hprev
  obtain ⟨e,he,heN,hc,hb,hv⟩ := entry (N:=N) (by omega) ht hw hm hseen hlim.1
  have hx' : (run s (e+1)).pos.1 = X := congrArg Prod.fst (crossing_pose hc).1
  have he' : X-1 ≤ (run s e).pos.1 := by
    rw [run_add] at hx'
    have := WidthTen.crossing_displacement (run s e) 1
    omega
  obtain ⟨hpos,hy⟩ := launch_mem hc (a.strip e (by omega) (by omega)).1
    (a.strip (e+1) heN (by omega)).2 a.axis
  have hg' := MaskTree.of_all hok hin
  have hs := List.all_eq_true.mp hg' _ hy
  have ha : encode b m / 32 = b := by unfold encode; omega
  have ha' : ((encode b m : Int)%32)-1 = m := by unfold encode; omega
  rw [ha,ha',Int.toNat_of_nonneg hpos] at hs
  have hcheck : verify w early limit accept f b m ((run s (e+1)).pos.1-X)
        (weight (run s (e+1)).pos-B) (run s (e+1)).dir = true := by
    rw [hx',Int.sub_self,(crossing_pose hc).2]
    exact hs
  obtain ⟨u,hu,hu',hxu,hpost⟩ := verify_sound a hg hend heN (by omega) hb hv hcheck
  refine ⟨u,hu',hxu,e::es,by simp [heq],?_,?_,hpost⟩
  · exact List.nodup_cons.mpr ⟨fun he' => by have := (hes e he').1; omega,hn⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨by omega,hc⟩
    · have := hes _ hi
      exact ⟨by omega,this.2⟩

theorem arrivals {n : Nat} {p : Nat → Bool} (hend : X ≤ (run s N).pos.1)
    (h : Waiting w s X B N n p) : n+1 ≤ (eastEntries X s N).length := by
  obtain ⟨t,ht,hw,es,heq,hn,hes,b,m,hm,hseen,hlim,_⟩ := h
  obtain ⟨e,he,heN,hc,_⟩ := entry hend ht hw hm hseen hlim.1
  have hd : (e::es).Nodup := List.nodup_cons.mpr
    ⟨fun he' => by have := (hes e he').1; omega,hn⟩
  have hsub : e::es ⊆ eastEntries X s N := by
    intro j hj
    apply mem_eastEntries.mpr
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨by omega,hc⟩
    · have := hes _ hj
      exact ⟨by omega,this.2⟩
  simpa only [List.length_cons,heq] using hd.length_le_of_subset hsub

#print axioms verify_sound
#print axioms next
#print axioms arrivals

end LangtonsAnt.WhiteBarrier.SubDelay
