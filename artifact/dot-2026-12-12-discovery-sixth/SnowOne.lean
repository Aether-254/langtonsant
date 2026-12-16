import SnowOffsets

/-!
# When the discovery table is tight

The last displayed query is at N−1. At each t<N, exact equality
at N forces equality on the edge from t to t+1. In particular
a no-cue row, which normally only permits discovery, must be
a genuine first visit. A return-cue row is always a revisit.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.One
open Survey

def score (s : State) (t : Nat) := 10*white s t+reach s t

def toll (x : Row) (b : Bool) : Nat :=
  if x.cue=[] then (if b then 1 else 11) else 0

def exitRow (x : Row) (b : Bool) := table[if b then x.left else x.right]?

structure Exact (s : State) (t : Nat) (x : Row) : Prop where
  mem : x∈table
  word : Tail s t x.past
  credit : score s t+x.credit=7*t+23

variable {s : State} {t N : Nat} {x : Row}

private theorem every {tab : List Row} (hc : check rate tab=true) (hx : x∈tab) :
    legal rate tab x=true := by
  cases tab with
  | nil => contradiction
  | cons y ys =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
    exact hc.2 x hx

private theorem next_score (s : State) (t : Nat) :
    score s (t+1)=score s t+fee rate s t := by
  simpa [score,rate] using earn rate s t

theorem remaining (hx : x∈table) (ht : Tail s t x.past) (m : Nat) :
    score s (t+m)≤score s t+x.credit+7*m := by
  induction m generalizing x t with
  | zero => rw [Nat.add_zero];omega
  | succ m ih =>
    obtain ⟨y,hy,hh,he⟩ := transition ht (every checked hx)
    change fee rate s t+y.credit≤7+x.credit at he
    have := ih hy hh
    rw [show t+(m+1)=t+1+m by omega]
    rw [next_score] at this
    omega

private theorem Exact.charge (h : Exact s t x) :
    edge rate table x (readColor s t) (toll x (readColor s t))=true ∧
    fee rate s t≤toll x (readColor s t) ∧
    (x.cue≠[] → Survey.fresh s t=false ∧ readColor s t=(!bits x.cue 0)) := by
  have hl := every checked h.mem
  unfold legal at hl
  split at hl
  next he =>
    rw [Bool.and_eq_true] at hl
    refine ⟨?_,?_,fun hn => (hn he).elim⟩
    · unfold toll
      rw [ite_eq_left he]
      cases readColor s t
      · exact hl.1
      · exact hl.2
    · simp only [toll,ite_eq_left he,fee,rate]
      cases Survey.fresh s t <;> cases readColor s t <;> decide
  next he =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at hl
    have hm := (h.word.keep hl.1.1).forced hl.1.2
    refine ⟨?_,?_,fun _ => hm⟩
    · rw [toll,ite_eq_right he,hm.2]
      exact hl.2
    · simp [fee,hm.1]

theorem Exact.next (h : Exact s t x) (ht : t<N) (he : 7*N+23≤score s N) :
    ∃ y, exitRow x (readColor s t)=some y ∧
      toll x (readColor s t)+y.credit=7+x.credit ∧ Exact s (t+1) y ∧
      (if x.cue=[] then Survey.fresh s t=true
       else Survey.fresh s t=false ∧ readColor s t=(!bits x.cue 0)) := by
  obtain ⟨hb,hf,hr⟩ := h.charge
  unfold edge at hb
  split at hb
  · contradiction
  next y hy =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hb
    have hm : y∈table := List.mem_of_getElem? hy
    have hw : Tail s (t+1) y.past := h.word.extend.keep hb.1
    have hp := remaining hm hw (N-(t+1))
    rw [show t+1+(N-(t+1))=N by omega] at hp
    have hc : toll x (readColor s t)+y.credit≤7+x.credit := hb.2
    have := next_score s t
    have := h.credit
    refine ⟨y,hy,by omega,⟨hm,hw,by omega⟩,?_⟩
    split
    next hz =>
      have ha : fee rate s t=toll x (readColor s t) := by omega
      rw [toll,ite_eq_left hz] at ha
      cases hi : Survey.fresh s t with
      | false =>
        rw [fee,hi] at ha
        cases hc' : readColor s t <;> rw [hc'] at ha <;> contradiction
      | true => rfl
    next hz => exact hr hz

#print axioms remaining
#print axioms Exact.next
end LangtonsAnt.Oblique.Clock.Snow.Glaze.One

/-!
# A finite scan

The integer u pays for revisits, not for black readings. For a
positive fuel the scan returns true if it can reject *every*
tight branch. A no-cue branch is rejected on encountering a
previously queried position; no current point is inserted into
the list until the outgoing edge is taken.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.One
open Survey

abbrev Pose := Point × Direction
abbrev Search := Row → Nat → Pose → List Point → Bool

def travel (p : Pose) (b : Bool) : Pose :=
  (move p.1 (turn b p.2),turn b p.2)

def link (go : Search) (x : Row) (u : Nat) (p : Pose) (vs : List Point) (b : Bool) :=
  match exitRow x b with
  | none => true
  | some y => if toll x b+y.credit=7+x.credit then go y u (travel p b) (p.1::vs)
              else true

def reject : Nat → Search
  | 0 => fun _ _ _ _ => false
  | m+1 => fun x u p vs =>
    if x.cue=[] then
      decide (p.1∈vs) || (link (reject m) x u p vs false && link (reject m) x u p vs true)
    else
      decide (u=0) || link (reject m) x (u-1) p vs (!bits x.cue 0)

def History (s : State) (t : Nat) (vs : List Point) :=
  ∀ z∈vs, ∃ i, i<t ∧ wordPos (readColor s) i=z

variable {s : State} {t N u m B k : Nat} {x : Row} {vs : List Point}

private theorem History.grow (h : History s t vs) :
    History s (t+1) (wordPos (readColor s) t::vs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨t,by omega,rfl⟩
  obtain ⟨i,hi,he⟩ := h z hz
  exact ⟨i,by omega,he⟩

private theorem History.new (h : History s t vs) (hf : Survey.fresh s t=true) :
    wordPos (readColor s) t∉vs := by
  intro he
  obtain ⟨i,hi,hh⟩ := h _ he
  exact fresh_iff.mp hf i hi ((frame_eq s i t).mp hh)

theorem tight (he : 7*N+23≤score s N) (hx : Exact s t x)
    (hh : History s t vs) (ht : t+m≤N) (hu : N+reach s t≤t+reach s N+u) :
    reject m x u (wordTrace (readColor s) t) vs=false := by
  induction m generalizing t u x vs with
  | zero => rfl
  | succ m ih =>
    obtain ⟨y,hy,hy',hm,hf⟩ := hx.next (by omega : t<N) he
    have child (v : Nat) (hv : N+reach s (t+1)≤t+1+reach s N+v) :
        link (reject m) x v (wordTrace (readColor s) t) vs (readColor s t)=false := by
      unfold link
      rw [hy]
      simp only [ite_eq_left hy']
      exact ih hm hh.grow (by omega) hv
    have delta : reach s (t+1)=reach s t+(if Survey.fresh s t then 1 else 0) := by
      unfold reach
      rw [advance,Bool.and_true]
    simp only [reject]
    split at hf
    next hz =>
      have hd := hh.new hf
      unfold wordPos at hd
      rw [ite_eq_left hz,decide_eq_false hd]
      simp only [hf,ite_true] at delta
      have hp := child u (by omega)
      cases hb : readColor s t <;> rw [hb] at hp <;> simp [hp]
    next hz =>
      rw [ite_eq_right hz]
      simp [hf.1] at delta
      have hb := (gap s (t+1) (N-(t+1))).2
      rw [show t+1+(N-(t+1))=N by omega] at hb
      rw [decide_eq_false (by omega : u≠0),←hf.2]
      exact child (u-1) (by omega)

def root : Row := ⟨[],23,1,0,[]⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem checked40 : reject 40 root 1 ((0,0),.north) []=true := by
  decide +kernel

theorem cutoff (h : 7*N+23≤score s N) (hr : N≤reach s N+1) : N<40 := by
  have hx : Exact s 0 root :=
    ⟨List.mem_of_getElem? first_row,Tail.empty s,rfl⟩
  have hh : History s 0 [] := by intro z hz;cases hz
  apply Nat.lt_of_not_ge
  intro hn
  have hm := tight (m:=40) (u:=1) h hx hh (by omega)
    (by rw [show reach s 0=0 from rfl];omega)
  have he := checked40
  change reject 40 root 1 ((0,0),.north) []=false at hm
  rw [he] at hm
  contradiction

theorem expensive (h : Offsets.Hit B k) (hk : 6≤k) : 2*k+2≤B := by
  have hi := Offsets.necessary h
  obtain ⟨f,_,hb,n,ht,hv⟩ := h
  have hd := Snow.charge (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) n
  have hs : 7*n+23≤score f.toState n := by unfold score;omega
  by_cases hl : n≤reach f.toState n+1
  · have := cutoff hs hl
    omega
  omega

#print axioms tight
#print axioms checked40
#print axioms cutoff
#print axioms expensive
end LangtonsAnt.Oblique.Clock.Snow.Glaze.One
