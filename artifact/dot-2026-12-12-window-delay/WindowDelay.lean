import TightFreshFront
import TenClassification

/-!
# Local cost of crossing a fresh width-ten window

Only the specified finite prefix is constrained. The west gaps need not
terminate in general; the endpoint supplies the next entrance each time
it is needed. No assumption about later confinement, finite support,
periodicity, or the large roster closure is used.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay
open RecordCorner EastExcursionReplay
open WidthTen (AtSeed CellMask launches)

variable {s : State} {X B : Int} {N : Nat}

structure Window (s : State) (X B : Int) (N : Nat) : Prop where
  start : s.pos.1 < X-10
  clean : ∀ p, X-10 ≤ p.1 → B ≤ weight p → weight p ≤ B+10 → s.board p = false
  axis : (B+1)%2 = axisParity s
  strip : ∀ j, j ≤ N → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10

theorem Window.record (a : Window s X B N)
    {Y : Int} (hY : X ≤ Y) {t : Nat} (ht : t ≤ N)
    (hf : First s false Y t) : 6 ≤ weight (run s t).pos-B := by
  refine first_east_six s Y B a.axis (by have := a.start; omega) ?_ t hf
    (fun j hj => (a.strip j (by omega)).1)
  intro p hp
  obtain ⟨h1,h2,h3⟩ := hp
  exact a.clean _ (by omega) h2 (by omega)

def seen (s : State) (X high : Int) (t : Nat) : Prop :=
  ∀ j, j<t → (run s j).pos.1-X ≤ high

def encode (b : Nat) (high : Int) := 32*b+(high+1).toNat

def goal (early : Bool) (B : Int) (s : State) (N : Nat) : Prop :=
  early = true → ∀ j, j ≤ N → ¬ AtSeed B (run s j)

/-- At a new record, crossing below height six is already impossible.
The progress cutoff is a *failure* outcome, as is a timeout. Only the
explicit seed branch can short-circuit a long legal excursion. -/
def verify (early : Bool) (limit : Int) (accept : Nat → Bool) :
    Nat → Nat → Int → Int → Int → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1,b,m,x,h,d =>
    if h < 0 ∨ 10 < h then true
    else if x < 0 then decide (-1 ≤ m ∧ m < 31) && accept (encode b m)
    else if m < x ∧ h < 6 then true
    else if early = true ∧ h = 2 ∧ d = .east ∧ b >>> (11*x.toNat) = WidthTen.seedBits then true
    else if limit ≤ x then false
    else
      let i := 11*x.toNat + h.toNat
      let d' := turn (b.testBit i) d
      verify early limit accept f (b ^^^ 2^i) (max m x) (x+dx d') (h+dy d') d'

theorem verify_sound {early : Bool} {limit : Int} {accept : Nat → Bool} {f t b : Nat} {m : Int}
    (a : Window s X B N) (hg : goal early B s N) (hend : X+limit ≤ (run s N).pos.1)
    (ht : t ≤ N) (ha : CellMask X B (run s t).board b) (hv : seen s X m t)
    (hok : verify early limit accept f b m ((run s t).pos.1-X)
      (weight (run s t).pos-B) (run s t).dir = true) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧ ∃ c k,
      CellMask X B (run s u).board c ∧ seen s X k u ∧
      (-1 ≤ k ∧ k < 31) ∧ accept (encode c k) = true := by
  induction f generalizing t b m with
  | zero => contradiction
  | succ f ih =>
    have hy := a.strip t ht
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
      exact (hg he t ht ⟨by omega,hd,hmask⟩).elim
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
    obtain ⟨u,hu,hu'⟩ := ih htn hs' hv' (by
      simp only [run_succ,step,move_x,move_y,hbit]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      exact hok)
    exact ⟨u,by omega,hu'⟩

#print axioms verify_sound

/-- A backward interval is never replayed: only its right endpoint changes.
The leftward trajectory may do anything consistent with the finite prefix. -/
def Waiting (s : State) (X B : Int) (N n : Nat) (p : Nat → Bool) : Prop :=
  ∃ t, t ≤ N ∧ (run s t).pos.1 < X ∧
    ∃ es : List Nat, es.length = n ∧ es.Nodup ∧
      (∀ e ∈ es, e < t ∧ Crossing X s e) ∧ ∃ b m,
        CellMask X B (run s t).board b ∧ seen s X m t ∧
        (-1 ≤ m ∧ m < 31) ∧ p (encode b m) = true

def holds (T : MaskTree) (i : Nat) := T.has i

theorem start (a : Window s X B N) {T : MaskTree} (h : T.has 0 = true) :
    Waiting s X B N 0 (holds T) := by
  refine ⟨0,by omega,?_,[],rfl,by simp,by simp,0,-1,?_,?_,by decide,?_⟩
  · rw [run_zero]; have := a.start; omega
  · intro p hp hl hu
    rw [run_zero,a.clean _ (by omega) hl hu]
    simp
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

def guard (early : Bool) (limit : Int) (f : Nat) (accept : Nat → Bool) (v : Nat) : Bool :=
  launches.all fun h => verify early limit accept f (v/32) ((v%32:Int)-1) 0 h .east

theorem next {n f : Nat} {early : Bool} {limit : Int} {accept : Nat → Bool} {T : MaskTree}
    (a : Window s X B N) (hg : goal early B s N)
    (hp : 0 ≤ limit) (hend : X+limit ≤ (run s N).pos.1)
    (hprev : Waiting s X B N n (holds T))
    (hok : T.all (guard early limit f accept) = true) : Waiting s X B N (n+1) accept := by
  obtain ⟨t,ht,hw,es,heq,hn,hes,b,m,hm,hseen,hlim,hin⟩ := hprev
  obtain ⟨e,he,heN,hc,hb,hv⟩ := entry (N:=N) (by omega) ht hw hm hseen hlim.1
  have hwest : (run s e).pos.1 < X := Int.lt_of_not_ge hc.1
  have hnxt : X ≤ (step (run s e)).pos.1 := hc.2
  obtain ⟨hx,hd,hy⟩ := WidthTen.launch_mem hwest hnxt
    (a.strip e (by omega)).1 (a.strip (e+1) heN).2 (a.axis.trans (axisParity_run s e).symm)
  have hg' := MaskTree.of_all hok hin
  have hs := List.all_eq_true.mp hg' _ hy
  have ha : encode b m / 32 = b := by unfold encode; omega
  have ha' : ((encode b m : Int)%32)-1 = m := by unfold encode; omega
  rw [ha,ha'] at hs
  have hcheck : verify early limit accept f b m ((run s (e+1)).pos.1-X)
        (weight (run s (e+1)).pos-B) (run s (e+1)).dir = true := by
    rw [run_succ,hx,Int.sub_self,hd]
    exact hs
  obtain ⟨u,hu,hu',hxu,hpost⟩ := verify_sound a hg hend heN hb hv hcheck
  refine ⟨u,hu',hxu,e::es,by simp [heq],?_,?_,hpost⟩
  · exact List.nodup_cons.mpr ⟨fun he' => by have := (hes e he').1; omega,hn⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨by omega,hc⟩
    · have := hes _ hi
      exact ⟨by omega,this.2⟩

theorem arrivals {n : Nat} {p : Nat → Bool} (hend : X ≤ (run s N).pos.1)
    (h : Waiting s X B N n p) : n+1 ≤ (eastEntries X s N).length := by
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

#print axioms next
#print axioms arrivals

end LangtonsAnt.WhiteBarrier.RecordDelay
