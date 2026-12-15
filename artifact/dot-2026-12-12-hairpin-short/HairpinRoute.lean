import BilateralStreak
import BilateralCode
import HairpinClock

/-! ### HairpinMinimal -/
/-!
# Shortest return to the same outward highway direction

A bridge of n edges has a reversed standard future at its left
endpoint and an ordinary standard future at its right endpoint,
both translating immediately by the same period-104 displacement.
In a shortest bridge, extending either tail by one edge is impossible.
The two terminal phases therefore lie in the 22-element list of
positive-onset candidates.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Plate

variable {s : State} {n : Nat} {v : Point}

theorem step_run (s : State) (n : Nat) : run (step s) n=run s (n+1) := by
  exact ((run_add s 1 n).symm.trans (congrArg (run s) (Nat.add_comm 1 n)))

theorem prior (h : HighwayFrom (step s) 0 104 v) : HighwayFrom s 1 104 v := by
  intro k hk
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  have hh := h m (Nat.zero_le _)
  rw [step_run,step_run,show m+104+1=k+104 by omega,show m+1=k by omega] at hh
  exact hh

theorem inherited (h : Tail s) (ha : HighwayFrom (step s) 0 104 v) :
    HighwayFrom s 0 104 v := by
  obtain ⟨q,u,hq,hv⟩ := h.1.1
  exact cancel_tail hq hv (prior ha)

theorem critical (h₀ : ¬Tail s) (h₁ : Tail (step s)) :
    ∃ g ∈ delays, Physical s 1 ∧ Canonical s (1+g) ∧ Cycle (step s) (104-g) := by
  obtain ⟨j,hj⟩ := cycle_of_tail h₁
  let i := j%104
  let g := (104-i)%104
  have hi : i<104 := by unfold i;omega
  have hg : g<104 := by unfold g;omega
  have hc : Cycle (step s) i := hj.short
  let v := wind i (step s).dir
  have hw : HighwayFrom s 1 104 v := prior (law hi hc)
  have hs : StandardHighwayFrom s (1+g) v := by
    refine ⟨fun k hk => hw k (by omega),?_⟩
    intro k
    rw [Nat.add_assoc,← read_after,standardColor_eq_certifiedColor]
    change readColor (step s) (g+k)=_
    rw [hc]
    unfold certifiedColor
    rw [show (i+(g+k))%104=k%104 by unfold g;omega]
  have hp : Physical s 1 := by
    refine ⟨⟨104,v,by decide,hw⟩,?_⟩
    intro t p hq u hu
    apply Nat.le_of_not_gt
    intro ht
    rw [show t=0 by omega] at hu
    exact h₀ ⟨⟨⟨p,u,hq,hu⟩,fun _ _ _ _ _ => Nat.zero_le _⟩,_,_,hs⟩
  have he := canonical_earliest hp hs (by omega)
  obtain ⟨hl,h,_⟩ := any_gap hp he (by decide)
  rw [show 1+g-1=g by omega] at hl
  refine ⟨g,hl,hp,he,?_⟩
  rw [show 104-g=i by unfold g at *;omega]
  exact hc

theorem first_forward (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) :
    ¬Tail (run s n) := by
  rintro ha
  obtain ⟨hb,_,v,hv,hw⟩ := h
  rw [run_succ] at hw
  exact lo s ⟨hb,ha,v,hv,inherited ha hw⟩

theorem first_reverse (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) :
    ¬Tail (reverseC (step s)) := by
  rintro ha
  obtain ⟨_,hb,v,hv,hw⟩ := h
  rw [← step_run] at hb hw
  have hg : HighwayFrom (step (reverseC (step s))) 0 104 v := by
    rw [step_reverseC_step]
    exact hv
  exact lo (step s) ⟨ha,hb,v,inherited ha hg,hw⟩

theorem endpoints (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) :
    (∃ g ∈ delays, Cycle (run s (n+1)) (104-g)) ∧
    (∃ g ∈ delays, Cycle (reverseC s) (104-g)) := by
  have f := h.2.1
  rw [run_succ] at f
  have b : Tail (step (reverseC (step s))) := by rw [step_reverseC_step];exact h.1
  obtain ⟨g,hg,_,_,hf⟩ := critical (first_forward h lo) f
  obtain ⟨k,hk,_,_,hb⟩ := critical (first_reverse h lo) b
  rw [step_reverseC_step] at hb
  exact ⟨⟨g,hg,hf⟩,⟨k,hk,hb⟩⟩

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinCanvas -/
/-!
# Comparing two masks at nearby, distinct positions

A radius-four window suffices for the exclusion tests below. This
module proves that all tested bits in that window give necessary
constraints, not that its complement is free. Sufficient conditions
for the actual witnesses are handled separately on infinite rays.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open Onset Onset.Cost Plate

def slide (q : Point) (n : Nat) := (n <<< key 3 q) >>> key 3 (0,0)

theorem slide_bit {p q : Point} (hp : Box 4 p) (hq : Box 3 q) (n : Nat) :
    (slide q n).testBit (key 7 p)=n.testBit (key 7 (subPoint p q)) := by
  have h : key 3 (0,0)+key 7 p=key 3 q+key 7 (subPoint p q) := by
    simp only [Box,Near,subPoint,key] at hp hq ⊢
    omega
  rw [slide,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    decide_eq_true (show key 3 (0,0)+key 7 p≥key 3 q by omega),
    Bool.true_and,show key 3 (0,0)+key 7 p-key 3 q=key 7 (subPoint p q) by omega]

def Program (m u : Nat) (B : Board) :=
  ∀ p, Box 4 p → m.testBit (key 7 p)=true → u.testBit (key 7 p)=B p

def windowCode := pack (square (0,0) 4)

def agree (m u n v : Nat) :=
  (windowCode &&& m &&& n &&& u) = (windowCode &&& m &&& n &&& v)

instance (m u n v : Nat) : Decidable (agree m u n v) := by unfold agree;infer_instance

theorem agree_of {B : Board} {m u n v : Nat}
    (a : Program m u B) (b : Program n v B) : agree m u n v := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and]
  cases hw : windowCode.testBit k
  · rfl
  cases hm : m.testBit k
  · rfl
  cases hn : n.testBit k
  · rfl
  obtain ⟨p,hp,e⟩ := (bit _ _).mp hw
  have hh : Box 4 p := (square_mem _ _ _).mp hp
  rw [← e] at hm hn ⊢
  rw [a p hh hm,b p hh hn]

theorem bit_film {i : Nat} (hi : i<104) (d : Direction) {p : Point} (hp : Box 7 p) :
    (pack (film i d)).testBit (key 7 p)=true ↔ p ∈ film i d := by
  rw [bit]
  constructor
  · rintro ⟨q,hq,e⟩
    rw [← inject (by decide) (small_film hi d q hq) hp e]
    exact hq
  · exact fun h => ⟨p,h,rfl⟩

theorem observed {s : State} {i : Nat} (hi : i<104) (h : Cycle s i) (hq : Box 3 s.pos) :
    Program (slide s.pos (canvas i s.dir)) (slide s.pos (pack (film i s.dir))) s.board := by
  intro p hp hm
  have hs : Box 7 (subPoint p s.pos) := by
    simp only [Box,Near,subPoint] at hp hq ⊢
    omega
  rw [slide_bit hp hq,canvas_bit hi _ hs] at hm
  rw [slide_bit hp hq]
  apply Bool.eq_iff_iff.mpr
  rw [bit_film hi _ hs]
  exact ((centered_at hi).mp h p hm).symm

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinTrace -/
/-!
# Keeping exact constraints through the middle corridor

The forward state immediately after the first edge has the original
reversed board, one unit south and facing south. Record subsequent
queries by three masks: sites seen, their initial colors, and the
odd-parity visits. Only 0, 1 or 2 intermediate turns are needed.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open Onset Onset.Cost TimeReversal Plate

def put (m k : Nat) (b : Bool) :=
  let filled := m ||| 2^k
  if b then filled else filled ^^^ 2^k

theorem put_same (m k : Nat) (b : Bool) : (put m k b).testBit k=b := by
  cases b <;> simp [put,Nat.testBit_two_pow_self]

theorem put_away (m k j : Nat) (h : k≠j) (b : Bool) :
    (put m k b).testBit j=m.testBit j := by
  cases b <;> simp [put,Nat.testBit_two_pow_of_ne h]

structure Route where
  pos : Point
  dir : Direction
  sites : Nat
  dark : Nat
  odd : Nat

def Route.draw (a : Route) (b : Bool) : Route :=
  let d := turn b a.dir
  let k := key 7 a.pos
  let e := a.odd.testBit k
  ⟨move a.pos d,d,put a.sites k true,put a.dark k (b ^^ e),put a.odd k (!e)⟩

def roll : List Bool → Route
  | [] => ⟨(0,-1),.south,0,0,0⟩
  | b::l => (roll l).draw b

/-- Reverse chronological order. -/
def words : List (List Bool) :=
  [[],[false],[true],[false,false],[true,false],[false,true],[true,true]]

theorem short {w : List Bool} (h : w.length≤2) : w ∈ words := by
  cases w with
  | nil => decide
  | cons a w =>
    cases w with
    | nil => cases a <;> decide
    | cons b w =>
      have he : w=[] := by
        rw [List.length_cons,List.length_cons] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst w
      cases a <;> cases b <;> decide

theorem positions : ∀ w ∈ words, Near (0,0) (roll w).pos 3 := by decide +kernel

def post (B : Board) : State := ⟨B,(0,-1),.south⟩

theorem initial (B : Board) : step (reverseC (start B))=post B := by
  rw [step_reverseC]
  rfl

structure Course (B : Board) (a : Route) (s : State) : Prop where
  pos : s.pos=a.pos
  dir : s.dir=a.dir
  sites : Program a.sites a.dark B
  parity : ∀ p, Box 4 p → (s.board p ^^ a.odd.testBit (key 7 p))=B p

variable {B : Board} {a : Route} {s : State}

theorem apart {p q : Point} (hp : Box 4 p) (hq : Box 3 q) (h : p≠q) :
    key 7 q≠key 7 p := by
  intro he
  apply h
  apply inject (r:=7) (by decide) _ _ he.symm <;>
    simp only [Box,Near] at hp hq ⊢ <;> omega

theorem Course.more (h : Course B a s) (ha : Box 3 a.pos) :
    Course B (a.draw (s.board a.pos)) (step s) := by
  have he : Box 4 a.pos := by simp only [Box,Near] at ha ⊢;omega
  constructor
  · simp only [step,Route.draw,h.pos,h.dir]
  · simp only [step,Route.draw,h.pos,h.dir]
  · intro p hp
    simp only [Route.draw]
    by_cases eq : p=a.pos
    · subst p
      simp only [put_same]
      exact fun _ => h.parity _ he
    · rw [put_away _ _ _ (apart hp ha eq),put_away _ _ _ (apart hp ha eq)]
      exact h.sites p hp
  · intro p hp
    simp only [step,Route.draw,h.pos]
    by_cases eq : p=a.pos
    · subst p
      rw [flip_same,put_same,← h.parity _ he]
      cases s.board a.pos <;> cases a.odd.testBit (key 7 a.pos) <;> rfl
    · rw [put_away _ _ _ (apart hp ha eq),flip_other _ eq]
      exact h.parity p hp

theorem follow (B : Board) (n : Nat) (hn : n≤2) :
    ∃ w ∈ words, w.length=n ∧ Course B (roll w) (run (post B) n) := by
  induction n with
  | zero =>
    refine ⟨[],List.mem_cons_self,rfl,rfl,rfl,?_,?_⟩
    · intro p _ hm
      change (0:Nat).testBit _=true at hm
      simp at hm
    · intro p _
      simp [post,roll]
  | succ n ih =>
    obtain ⟨w,hw,he,h⟩ := ih (by omega)
    let b := (run (post B) n).board (roll w).pos
    have hl : (b::w).length=n+1 := by rw [List.length_cons,he]
    exact ⟨b::w,short (w:=b::w) (by omega),hl,h.more (positions w hw)⟩

theorem transported {m u : Nat} (h : Course B a s) (c : Program m u s.board) :
    Program m (u ^^^ a.odd) B := by
  intro p hp hq
  rw [Nat.testBit_xor,c p hp hq]
  exact h.parity p hp

end LangtonsAnt.Bilateral.Hairpin

/-! ### HairpinMeet -/
/-!
# Necessary comparisons with the middle trace

Normalize the reversed left endpoint to north at (0,0). A candidate
shortest bridge must pass three tests: each of its two masks agrees
with the intermediate queries, and the masks agree with one another
after correcting the forward one by the intermediate visit parity.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

def leftMap (j : Nat) := slide (0,0) (canvas j .north)
def leftInk (j : Nat) := slide (0,0) (pack (film j .north))
def rightMap (i : Nat) (a : Route) := slide a.pos (canvas i a.dir)
def rightInk (i : Nat) (a : Route) := slide a.pos (pack (film i a.dir)) ^^^ a.odd

def Matches (i j : Nat) (a : Route) :=
  wind i a.dir=wind j .north ∧
  agree (leftMap j) (leftInk j) a.sites a.dark ∧
  agree (rightMap i a) (rightInk i a) a.sites a.dark ∧
  agree (leftMap j) (leftInk j) (rightMap i a) (rightInk i a)

instance (i j : Nat) (a : Route) : Decidable (Matches i j a) := by
  unfold Matches;infer_instance

variable {s : State} {i j n : Nat} {B : Board} {a : Route}

set_option maxHeartbeats 950000 in
theorem comparison (hi : i<104) (hj : j<104) (ha : Box 3 a.pos)
    (hf : Cycle s i) (hb : Cycle (start B) j) (hw : wind i s.dir=wind j .north)
    (ht : Course B a s) : Matches i j a := by
  have hp : Box 3 s.pos := ht.pos.symm ▸ ha
  have l : Program (leftMap j) (leftInk j) B :=
    observed (s:=start B) hj hb (by change Near (0,0) (0,0) 3;decide)
  have r := transported ht (observed hi hf hp)
  rw [ht.pos,ht.dir] at r
  rw [ht.dir] at hw
  exact ⟨hw,agree_of l ht.sites,agree_of r ht.sites,agree_of l r⟩

theorem frame (s : State) (n : Nat) :
    ∃ d p B, reverseC s=pose d p (start B) ∧
      run s (n+1)=pose d p (run (post B) n) := by
  obtain ⟨B,h⟩ := canonical_frame (reverseC s)
  refine ⟨_,_,B,h,?_⟩
  let d := (reverseC s).dir
  let p := (reverseC s).pos
  have he : s=pose d p (reverseC (start B)) :=
    (reverseC_involutive s).symm.trans ((congrArg reverseC h).trans (reverse_pose _ _ _))
  change run s (n+1)=pose d p (run (post B) n)
  exact (congrArg (fun t => run t (n+1)) he).trans (by
    rw [pose_run,← step_run,initial])

theorem wind_pose {d : Direction} {p v : Point} (hi : i<104) (hf : Cycle s i)
    (hw : HighwayFrom (pose d p s) 0 104 v) :
    rotatePoint d (wind i s.dir)=v :=
  by
    have h : HighwayFrom (pose d p s) 0 104 (rotatePoint d (wind i s.dir)) :=
      ((law hi hf).rotate d).translate p
    have he := (h 0 (Nat.zero_le _)).1.symm.trans (hw 0 (Nat.zero_le _)).1
    apply Prod.ext <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega

structure Chart (s : State) (n i j : Nat) (B : Board) : Prop where
  pose : ∃ d p, reverseC s=LangtonsAnt.pose d p (start B) ∧
    run s (n+1)=LangtonsAnt.pose d p (run (post B) n)
  forward : Cycle (run (post B) n) i
  backward : Cycle (start B) j
  wind : LangtonsAnt.Bilateral.wind i (run (post B) n).dir=LangtonsAnt.Bilateral.wind j .north

theorem form_chart (h : Bridge s (n+1)) (hi : i<104) (hj : j<104)
    (hf : Cycle (run s (n+1)) i) (hb : Cycle (reverseC s) j) :
    ∃ B, Chart s n i j B := by
  obtain ⟨d,p,B,e,g⟩ := frame s n
  obtain ⟨v,hb',hf'⟩ := h.2.2
  rw [e] at hb hb'
  rw [g] at hf hf'
  have hx := (posed_cycle _ _ _ _).mp hf
  have hy := (posed_cycle _ _ _ _).mp hb
  refine ⟨B,⟨d,p,e,g⟩,hx,hy,?_⟩
  have hm := (wind_pose hi hx hf').trans (wind_pose hj hy hb').symm
  simpa only [rotatePoint_inverse,start] using
    congrArg (rotatePoint (inverseRotation d)) hm

theorem test (h : Bridge s (n+1)) (lo : ∀ t, ¬Bridge t n) (hn : n≤2) :
    ∃ g ∈ delays, ∃ k ∈ delays, ∃ B, ∃ w ∈ words,
      w.length=n ∧ Chart s n (104-g) (104-k) B ∧
      Course B (roll w) (run (post B) n) ∧ Matches (104-g) (104-k) (roll w) := by
  obtain ⟨⟨g,hg,hf⟩,⟨k,hk,hb⟩⟩ := endpoints h lo
  have hi : 104-g<104 := by have := range_check _ hg;omega
  have hj : 104-k<104 := by have := range_check _ hk;omega
  obtain ⟨B,ht⟩ := form_chart h hi hj hf hb
  obtain ⟨w,hw,he,hc⟩ := follow B n hn
  exact ⟨g,hg,k,hk,B,w,hw,he,ht,hc,
    comparison hi hj (positions w hw) ht.forward ht.backward ht.wind hc⟩

end LangtonsAnt.Bilateral.Hairpin
