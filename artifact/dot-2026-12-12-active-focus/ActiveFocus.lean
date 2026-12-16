import ActiveLens
import CanonicalClock

/-!
# Finite descriptions of whole future tapes

The condition C can be semantic, including quantification over
the entire future. The bound below counts actual times with C;
it does not assume a finite observer can recognize those times.
-/
namespace LangtonsAnt.Bilateral.Active.Focus
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R N : Nat}

def book : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (book n).map (false :: ·) ++ (book n).map (true :: ·)

theorem book_length (n : Nat) : (book n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [book,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem entry (x : List Bool) : x ∈ book x.length := by
  induction x with
  | nil => simp [book]
  | cons b x ih =>
    rw [List.length_cons,book,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨x,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨x,ih,rfl⟩)

structure Code (C : State → Prop) (tag : State → List Bool) (n : Nat) : Prop where
  size : ∀ s, (tag s).length=n
  same : ∀ s r, C s → C r → tag s=tag r → ∀ k, readColor s k=readColor r k
  next : ∀ {s P v}, C s → HighwayFrom s 0 P v → C (run s P)

def Translates (s : State) (n : Nat) :=
  ∃ (P : Nat) (v : Point), 0<P ∧ v≠(0,0) ∧ HighwayFrom s n P v

def Often (C : State → Prop) (s : State) :=
  ∀ N, ∃ n, N≤n ∧ C (run s n)

def Many (C : State → Prop) (s : State) (m : Nat) :=
  ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, C (run s i)) ∧ m<l.length

variable {C : State → Prop} {tag : State → List Bool} {l : List Nat}

theorem Code.collision (h : Code C tag n)
    (hi : C (run s i)) (hj : C (run s j)) (he : tag (run s i)=tag (run s j))
    (hlt : i<j) : ∃ v, v≠(0,0) ∧ HighwayFrom s i (j-i) v := by
  have hr : Oblique.Clock.Reads s i (j-i) := by
    intro k hk
    have hx := h.same _ _ hi hj he (k-i)
    rw [read_after,read_after,show i+(k-i)=k by omega,
      show j+(k-i)=k+(j-i) by omega] at hx
    exact hx.symm
  obtain ⟨v,hv⟩ := hr.highway
  exact ⟨v,hv.drift_ne_zero (by omega),hv⟩

theorem Code.duplicate (h : Code C tag n)
    (hd : l.Nodup) (hc : ∀ i ∈ l, C (run s i)) (hs : 2^n<l.length) :
    ∃ i ∈ l, ∃ j ∈ l, i<j ∧ ∃ v, v≠(0,0) ∧ HighwayFrom s i (j-i) v := by
  apply Classical.byContradiction
  intro hn
  let f := fun i => tag (run s i)
  have hu : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hd
    intro i j hi hj ne he
    by_cases hlt : i<j
    · exact hn ⟨i,hi,j,hj,hlt,h.collision (hc i hi) (hc j hj) he hlt⟩
    · have hg : j<i := by omega
      exact hn ⟨j,hj,i,hi,hg,h.collision (hc j hj) (hc i hi) he.symm hg⟩
  have sub : l.map f ⊆ book n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have hh := entry (tag (run s i))
    rw [h.size] at hh
    exact hh
  have he := hu.length_le_of_subset sub
  rw [List.length_map,book_length] at he
  omega

theorem Code.before_first (h : Code C tag n)
    (hd : l.Nodup) (hc : ∀ i ∈ l, C (run s i))
    (hb : ∀ i ∈ l, ¬Translates s i) : l.length≤2^n := by
  apply Nat.le_of_not_gt
  intro hs
  obtain ⟨i,hi,j,_,hlt,v,hv,hh⟩ := h.duplicate hd hc hs
  exact hb i hi ⟨j-i,v,by omega,hv,hh⟩

theorem Code.repeat (h : Code C tag n) (hc : C (run s t))
    (hh : HighwayFrom s t P v) (k : Nat) : C (run s (t+k*P)) := by
  induction k with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using hc
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,run_add s (t+k*P)]
    exact h.next ih (suffix hh (by omega))

theorem Code.often (h : Code C tag n) (hc : C (run s t))
    (ht : Translates s t) : Often C s := by
  obtain ⟨P,v,hp,_,hh⟩ := ht
  intro N
  have hs : N≤N*P := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hp
  exact ⟨t+N*P,by omega,h.repeat hc hh N⟩

theorem Often.list (h : Often C s) (m : Nat) :
    ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, C (run s i)) ∧ l.length=m := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨l,hd,hi,hm⟩ := ih
    obtain ⟨n,hn,hc⟩ := h (l.sum+1)
    have he : n ∉ l := by
      intro hf
      have hu : n≤l.sum := by
        clear hn hd hi hm
        induction l with
        | nil => simp at hf
        | cons x xs ih =>
          rw [List.sum_cons]
          rcases List.mem_cons.mp hf with rfl|hg
          · omega
          · have := ih hg
            omega
      omega
    refine ⟨n::l,List.nodup_cons.mpr ⟨he,hd⟩,?_,by rw [List.length_cons,hm]⟩
    intro i he
    exact (List.mem_cons.mp he).elim (fun e => e.symm ▸ hc) (hi i)

theorem Code.criterion (h : Code C tag n) (s : State) :
    Often C s ↔ Many C s (2^n) := by
  constructor
  · intro ho
    obtain ⟨l,hd,hi,he⟩ := ho.list (2^n+1)
    exact ⟨l,hd,hi,by omega⟩
  · rintro ⟨l,hd,hi,he⟩
    obtain ⟨i,h₁,j,_,hlt,v,hv,hh⟩ := h.duplicate hd hi he
    exact h.often (hi i h₁) ⟨j-i,v,by omega,hv,hh⟩

theorem Code.period (h : Code C tag n) (s : State) :
    Often C s ↔ ∃ t, C (run s t) ∧ Translates s t := by
  constructor
  · intro ho
    obtain ⟨l,hd,hi,he⟩ := (h.criterion s).mp ho
    obtain ⟨i,h₁,j,_,hlt,v,hv,hh⟩ := h.duplicate hd hi he
    exact ⟨i,hi i h₁,j-i,v,by omega,hv,hh⟩
  · rintro ⟨t,hc,ht⟩
    exact h.often hc ht

end LangtonsAnt.Bilateral.Active.Focus

/-!
# Normalize once, without paying a heading or translation factor

A repeated normalized active bitmap determines a repeated read
suffix. CanonicalClock then restores the unnormalized physical
translation with exactly the same lag.
-/
namespace LangtonsAnt.Bilateral.Active.Focus
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R N : Nat}

def north (s : State) := normalize s.dir s.pos s

def absolute (s : State) := world s.dir s.pos

theorem north_zero (s : State) : (north s).pos=(0,0) ∧ (north s).dir=.north :=
  normalize_pose_at_self _

theorem placed (s : State) : pose s.dir s.pos (north s)=s :=
  pose_normalize _ _ _

theorem at_step (s : State) (k : Nat) :
    (run s k).pos=absolute s (run (north s) k).pos := by
  have he := pose_run s.dir s.pos (north s) k
  rw [placed] at he
  exact congrArg State.pos he

theorem active (s : State) (p : Point) :
    Used (north s) p ↔ Used s (absolute s p) := by
  have hv := posed_scan (north s) s.dir s.pos p
  have hb := world_board s.dir s.pos (north s) p
  rw [placed] at hv hb
  rw [Used,Used,absolute,hv,hb]

theorem north_tight (h : Tight s R) : Tight (north s) R := by
  intro p hp
  apply ((world_iso s.dir s.pos).near _ _ _).mp
  have he : world s.dir s.pos (north s).pos=s.pos := congrArg State.pos (placed s)
  rw [he]
  exact h _ ((active s p).mp hp)

theorem supplied (h : Tight s R) : Supply s :=
  Supply.of_cover (xs:=Cost.square s.pos R) (fun p hp => (square_mem _ _ _).mpr (h p hp))

theorem same_reads (h : Supply (north s))
    (he : ∀ p, Used (north s) p ↔ Used (north r) p) (k : Nat) :
    readColor s k=readColor r k := by
  obtain ⟨xs,hx⟩ := h
  have hy : Stock (north r) xs := ⟨hx.clean,fun p => (hx.mem p).trans (he p)⟩
  have eq : replace (north s) xs=replace (north r) xs := by
    rw [replace,replace,(north_zero s).1,(north_zero s).2,(north_zero r).1,(north_zero r).2]
  have e := hx.path.read k
  rw [eq,← hy.path.read] at e
  simpa only [north,normalize_readColor] using e

def bits (R : Nat) := (2*R+1)^2

theorem area (p : Point) (R : Nat) : (Cost.square p R).length=bits R := by
  have cells (xs : List Int) :
      (xs.flatMap (fun x => (Cost.axis p.2 R).map (fun y => (x,y)))).length =
        xs.length*(2*R+1) := by
    induction xs with
    | nil => simp
    | cons q l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul l.length (2*R+1)]
      rw [Cost.axis,List.length_map,List.length_range]
      omega
  rw [Cost.square,cells,Cost.axis,List.length_map,List.length_range,bits,Nat.pow_two]

noncomputable def flag (s : State) (p : Point) : Bool := by
  classical
  exact decide (Used s p)

theorem flag_iff (s : State) (p : Point) : flag s p=true ↔ Used s p := by
  classical
  exact decide_eq_true_iff

noncomputable def bitmap (R : Nat) (s : State) : List Bool :=
  (Cost.square (0,0) R).map (flag (north s))

theorem square_code (R : Nat) : Code (fun s => Tight s R) (bitmap R) (bits R) := by
  refine ⟨fun _ => ?_,?_,fun h hh => h.next hh⟩
  · rw [bitmap,List.length_map,area]
  intro s r hs hr he
  have hx := north_tight hs
  have hy := north_tight hr
  apply same_reads (supplied hx)
  intro p
  by_cases hv : Near (0,0) p R
  · have hh := List.map_inj_left.mp he p ((square_mem _ _ _).mpr hv)
    rw [← flag_iff,← flag_iff,hh]
  · rw [← (north_zero s).1] at hv
    have ha : ¬Used (north s) p := fun hp => hv (hx _ hp)
    rw [(north_zero s).1,← (north_zero r).1] at hv
    have hb : ¬Used (north r) p := fun hp => hv (hy _ hp)
    exact iff_of_false ha hb

end LangtonsAnt.Bilateral.Active.Focus

/-!
# An analogous code in time rather than space

If every currently active black site is queried before N, the first
N reads specify the entire normalized future. No radius, head pose
or black count must be supplied to this code.
-/
namespace LangtonsAnt.Bilateral.Active.Focus
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R N : Nat}

def Soon (s : State) (N : Nat) := ∀ p, Used s p → p ∈ visits s N

def tape (N : Nat) (s : State) := (List.range N).map (readColor s)

theorem Soon.tight (h : Soon s N) : Tight s (N/2) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := visit_iff.mp (h p hp)
  have hh := positions s i
  unfold Near at hh ⊢
  omega

theorem Soon.next (h : Soon s N) (hh : HighwayFrom s 0 P v) : Soon (run s P) N := by
  intro p hp
  let q := subPoint p v
  have he : addPoint q v=p := by apply Prod.ext <;> simp [q,addPoint,subPoint]
  rw [← he] at hp ⊢
  obtain ⟨i,hi,hq⟩ := visit_iff.mp (h q ((moves hh _).mp hp))
  apply visit_iff.mpr
  refine ⟨i,hi,?_⟩
  rw [← run_add,Nat.add_comm P i,(hh i (Nat.zero_le _)).1,hq] <;> rfl

theorem Soon.north (h : Soon s N) : Soon (Focus.north s) N := by
  intro p hp
  obtain ⟨i,hi,he⟩ := visit_iff.mp (h _ ((active s p).mp hp))
  rw [at_step s i] at he
  exact visit_iff.mpr ⟨i,hi,(world_iso s.dir s.pos).injects he⟩

theorem prefix_pose (hp : s.pos=r.pos) (hd : s.dir=r.dir)
    (h : ∀ i, i<N → readColor s i=readColor r i) (k : Nat) (hk : k≤N) :
    (run s k).pos=(run r k).pos ∧ (run s k).dir=(run r k).dir := by
  induction k with
  | zero => exact ⟨hp,hd⟩
  | succ k ih =>
    obtain ⟨he,hf⟩ := ih (by omega)
    have hg : (run s (k+1)).dir=(run r (k+1)).dir := by
      change turn (readColor s k) (run s k).dir=turn (readColor r k) (run r k).dir
      rw [h k hk,hf]
    refine ⟨?_,hg⟩
    change move (run s k).pos (run s (k+1)).dir=move (run r k).pos (run r (k+1)).dir
    rw [he,hg]

theorem prefix_active (hp : s.pos=r.pos) (hd : s.dir=r.dir)
    (h : ∀ i, i<N → readColor s i=readColor r i)
    (hs : Soon s N) (hu : Used s p) : Used r p := by
  have pos (i : Nat) (hi : i≤N) := (prefix_pose hp hd h i hi).1
  obtain ⟨i,hi,hp₀⟩ := visit_iff.mp (hs p hu)
  obtain ⟨k,hk,hf⟩ := exists_first_nat (fun j => (run s j).pos=p) ⟨i,hp₀⟩
  have hk' : k<N := by
    by_cases e : i<k
    · exact False.elim (hf i e hp₀)
    · omega
  have hx : p ∉ visits s k := by
    intro he
    obtain ⟨j,hj,hg⟩ := visit_iff.mp he
    exact hf j hj hg
  have hy : p ∉ visits r k := by
    intro he
    obtain ⟨j,hj,hg⟩ := visit_iff.mp he
    exact hf j hj ((pos j (by omega)).trans hg)
  have hq : (run r k).pos=p := (pos k (by omega)).symm.trans hk
  have hb := h k hk'
  rw [readColor,readColor,hk,hq,unchanged hx,unchanged hy] at hb
  exact ⟨⟨k,hq⟩,hb.symm.trans hu.2⟩

theorem tape_code (N : Nat) : Code (fun s => Soon s N) (tape N) N := by
  refine ⟨fun _ => by rw [tape,List.length_map,List.length_range],?_,fun h hh => h.next hh⟩
  intro s r hs hr he
  have bits (i : Nat) (hi : i<N) : readColor (north s) i=readColor (north r) i := by
    simp only [north,normalize_readColor]
    exact List.map_inj_left.mp he i (List.mem_range.mpr hi)
  have hp := (north_zero s).1.trans (north_zero r).1.symm
  have hd := (north_zero s).2.trans (north_zero r).2.symm
  apply same_reads (supplied hs.north.tight)
  intro p
  exact ⟨prefix_active hp hd bits hs.north,
    prefix_active hp.symm hd.symm (fun i hi => (bits i hi).symm) hr.north⟩

end LangtonsAnt.Bilateral.Active.Focus

/-!
# Cofinal recurrence versus a translating suffix

The supply condition cannot simply be dropped in the necessary
direction on arbitrary infinite boards. It is exactly reproduction of
the full future pose path by some finite starting board.
-/
namespace LangtonsAnt.Bilateral.Active.Focus
open Trim Debit Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j n k t m P R N : Nat}

def Moves (s : State) := ∃ t, Translates s t

theorem finite_path (s : State) :
    Supply s ↔ ∃ r, FiniteSupport r.board ∧ Path s r := by
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨_,h.finite,h.path⟩
  · rintro ⟨r,hf,h⟩
    obtain ⟨xs,hx⟩ := exists_stock hf
    exact ⟨xs,hx.clean,fun p => (hx.mem p).trans (used_path h p).symm⟩

theorem deadline (h : Supply s) : ∃ N, Soon s N := by
  obtain ⟨xs,hx⟩ := h
  have aux (l : List Point) (hl : ∀ p ∈ l, Scanned s p) :
      ∃ N, ∀ p ∈ l, p ∈ visits s N := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p l ih =>
      obtain ⟨k,hk⟩ := hl p (by simp)
      obtain ⟨n,hn⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      refine ⟨n+k+1,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|he
      · exact visit_iff.mpr ⟨k,by omega,hk⟩
      · obtain ⟨j,hj,hg⟩ := visit_iff.mp (hn q he)
        exact visit_iff.mpr ⟨j,by omega,hg⟩
  obtain ⟨N,hN⟩ := aux xs (fun p hp => ((hx.mem p).mp hp).1)
  exact ⟨N,fun p hp => hN p ((hx.mem p).mpr hp)⟩

theorem square_hits (s : State) (R : Nat) :
    Often (fun s => Tight s R) s ↔ Many (fun s => Tight s R) s (2^((2*R+1)^2)) :=
  (square_code R).criterion s

theorem quick_hits (s : State) (N : Nat) :
    Often (fun s => Soon s N) s ↔ Many (fun s => Soon s N) s (2^N) :=
  (tape_code N).criterion s

theorem spatial (s : State) :
    (∃ R, Often (fun s => Tight s R) s) ↔ Supply s ∧ Moves s := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨t,hc,ht⟩ := ((square_code R).period s).mp h
    exact ⟨(supplied hc).earlier,t,ht⟩
  · rintro ⟨hf,t,P,v,hp,hv,hh⟩
    exact ⟨radius P v,(square_code _).often (all_late hh hp hf (Nat.le_refl _)) ⟨P,v,hp,hv,hh⟩⟩

theorem temporal (s : State) :
    (∃ N, Often (fun s => Soon s N) s) ↔ Supply s ∧ Moves s := by
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨t,hc,ht⟩ := ((tape_code N).period s).mp h
    exact ⟨(supplied hc.tight).earlier,t,ht⟩
  · rintro ⟨hf,t,ht⟩
    obtain ⟨N,hc⟩ := deadline (hf.later t)
    exact ⟨N,(tape_code N).often hc ht⟩

theorem stable (s : State) :
    (∃ R t, ∀ n, t≤n → Tight (run s n) R) ↔ Supply s ∧ Moves s := by
  constructor
  · rintro ⟨R,t,h⟩
    exact (spatial s).mp ⟨R,fun N => ⟨N+t,by omega,h _ (by omega)⟩⟩
  · rintro ⟨hf,t,P,v,hp,_,hh⟩
    exact ⟨radius P v,t,fun _ hn => all_late hh hp hf hn⟩

theorem finite_spatial (h : FiniteSupport s.board) :
    Moves s ↔ ∃ R, Often (fun s => Tight s R) s := by
  rw [spatial]
  exact ⟨fun he => ⟨Supply.of_finite h,he⟩,And.right⟩

theorem finite_temporal (h : FiniteSupport s.board) :
    Moves s ↔ ∃ N, Often (fun s => Soon s N) s := by
  rw [temporal]
  exact ⟨fun he => ⟨Supply.of_finite h,he⟩,And.right⟩

theorem distant (h : ¬Moves s) (R : Nat) : ∃ T, ∀ n, T≤n →
    ∃ p, Used (run s n) p ∧ ¬Near (run s n).pos p R := by
  apply Classical.byContradiction
  intro hn
  apply h
  refine ((spatial s).mp ?_).2
  refine ⟨R,?_⟩
  intro T
  apply Classical.byContradiction
  intro he
  apply hn
  refine ⟨T,?_⟩
  intro n ht
  apply Classical.byContradiction
  intro hg
  exact he ⟨n,ht,fun p hp => Classical.byContradiction (fun hu => hg ⟨p,hp,hu⟩)⟩

end LangtonsAnt.Bilateral.Active.Focus
