import ActiveReceipt

/-!
# Read words and walks from a fixed pose

A Boolean word determines a candidate path without consulting any
board. The word need not be realizable a priori.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

def route (f : Nat → Bool) : Nat → Point × Direction
  | 0 => ((0,0),.north)
  | n+1 =>
    let x := route f n
    let d := turn (f n) x.2
    (move x.1 d,d)

def point (f : Nat → Bool) (i : Nat) := (route f i).1

def bits (w : List Bool) (i : Nat) := w[i]?.getD false

theorem bits_tape (s : State) (hi : i<H) :
    bits (Focus.tape H s) i=readColor s i := by
  have hl : i<(List.range H).length := by rwa [List.length_range]
  rw [bits,Focus.tape,List.getElem?_map,List.getElem?_eq_getElem hl,List.getElem_range] <;> rfl

theorem follows (hp : s.pos=(0,0)) (hd : s.dir=.north)
    (hf : ∀ j, j<H → f j=readColor s j) (hi : i≤H) :
    point f i=(run s i).pos ∧ (route f i).2=(run s i).dir := by
  induction i with
  | zero => exact ⟨hp.symm,hd.symm⟩
  | succ i ih =>
    obtain ⟨he,hh⟩ := ih (by omega)
    have ht : (route f (i+1)).2=(run s (i+1)).dir := by
      change turn (f i) (route f i).2=turn (readColor s i) (run s i).dir
      rw [hf i (by omega),hh]
    refine ⟨?_,ht⟩
    change move (point f i) (route f (i+1)).2=move (run s i).pos (run s (i+1)).dir
    rw [he,ht]

end LangtonsAnt.Bilateral.Active.Trace

/-!
# A finite physical source, even for an inconsistent word

Each first query of a location sets its initial color. Any later
occurrence in the input word has no authority to overwrite it.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

def marks (f : Nat → Bool) (n : Nat) :=
  ((List.range n).filter fun i =>
    f i && decide (point f i ∉ (List.range i).map (point f))).map (point f)

def start (f : Nat → Bool) (n : Nat) : FiniteState :=
  ⟨marks f n,(0,0),.north⟩

theorem first (hf : ∀ j, j<n → f j=readColor s j)
    (hp : ∀ i, i<n → point f i=(run s i).pos) :
    p ∈ marks f n ↔ Seen s n p := by
  have hx (i : Nat) (hi : i<n) :
      (List.range i).map (point f)=visits s i := by
    unfold visits
    exact List.map_inj_left.mpr fun j hj => hp j (Nat.lt_trans (List.mem_range.mp hj) hi)
  have hy (i : Nat) (hi : i<n) (he : point f i=p)
      (ha : p ∉ visits s i) : f i=s.board p := by
    rw [hf i hi,readColor,← hp i hi,he,unchanged ha]
  rw [marks,List.mem_map]
  constructor
  · rintro ⟨i,hm,he⟩
    obtain ⟨hi,hg⟩ := List.mem_filter.mp hm
    rw [Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨hg,ha⟩ := hg
    have hi := List.mem_range.mp hi
    rw [hx i hi,he] at ha
    exact ⟨visit_iff.mpr ⟨i,hi,(hp i hi).symm.trans he⟩,(hy i hi he ha).symm.trans hg⟩
  · rintro ⟨hv,hb⟩
    obtain ⟨i,hi,he⟩ := visit_iff.mp hv
    obtain ⟨j,hj,hg⟩ := exists_first_nat (fun l => (run s l).pos=p) ⟨i,he⟩
    have hl : j<n := Nat.lt_of_le_of_lt (Nat.le_of_not_gt (fun h => hg i h he)) hi
    have hy' : point f j=p := (hp j hl).trans hj
    have hn : p ∉ visits s j := by
      intro hm
      obtain ⟨l,ht,hu⟩ := visit_iff.mp hm
      exact hg l ht hu
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hl,?_⟩,hy'⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,hx j hl,hy']
    exact ⟨(hy j hl hy' hn).trans hb,hn⟩

theorem readback (hp : s.pos=(0,0)) (hd : s.dir=.north)
    (hf : ∀ j, j<n → f j=readColor s j) :
    Prefix s (start f n).toState n := by
  apply Visible.avoid hp hd
  intro p hv
  apply Bool.eq_iff_iff.mpr
  change s.board p=true ↔ decide (p ∈ marks f n)=true
  rw [decide_eq_true_eq,first hf (fun i hi => (follows hp hd hf (Nat.le_of_lt hi)).1),
    Seen,and_iff_right hv]

end LangtonsAnt.Bilateral.Active.Trace

/-!
# One representative per binary word suffices for all finite prefixes

An inconsistent input may give a redundant representative. Every
returned board is physical; all legal input tapes are covered.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

def source (w : List Bool) := (start (bits w) w.length).toState

theorem finite (w : List Bool) : FiniteSupport (source w).board :=
  (start (bits w) w.length).finiteSupport

theorem word_length (hw : w ∈ Focus.book n) : w.length=n := by
  induction n generalizing w with
  | zero => simp only [Focus.book,List.mem_singleton] at hw;rw [hw,List.length_nil]
  | succ n ih =>
    rw [Focus.book,List.mem_append] at hw
    rcases hw with hw|hw <;>
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw <;>
      rw [List.length_cons,ih hu]

theorem closure (s : State) (H : Nat) :
    Prefix s (source (Focus.tape H s)) H := by
  have hn : (Focus.tape H s).length=H := by rw [Focus.tape,List.length_map,List.length_range]
  rw [source,hn]
  have hp := north_zero s
  have he : readColor s=readColor (north s) := by
    funext i
    rw [north,normalize_readColor]
  refine (Prefix.of_eq he H).trans (readback hp.1 hp.2 ?_)
  intro i hi
  rw [bits_tape s hi,he]

theorem catalog (s : State) (H : Nat) :
    ∃ w ∈ Focus.book H, Prefix s (source w) H := by
  refine ⟨Focus.tape H s,?_,closure s H⟩
  have he := Focus.entry (Focus.tape H s)
  rwa [Focus.tape,List.length_map,List.length_range] at he

end LangtonsAnt.Bilateral.Active.Trace

/-!
# Full samples dominate all sublists of hits

The executable list includes the left boundary and excludes the
right boundary. It also covers zero-length inputs.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

def hits (f : Nat → Bool) (b n : Nat) :=
  (List.range' b n).filter f

theorem mem : i ∈ hits f b n ↔ b≤i ∧ i<b+n ∧ f i=true := by
  rw [hits,List.mem_filter,List.mem_range'_1,and_assoc]

theorem full (hf : ∀ i, f i=true ↔ A i) (b n : Nat) :
    Sampled A b n (hits f b n) := by
  refine ⟨(List.nodup_range' 1 (Nat.succ_pos 0)).filter _,?_⟩
  intro i hi
  obtain ⟨hl,hr,hh⟩ := mem.mp hi
  exact ⟨hl,hr,(hf i).mp hh⟩

theorem size (hf : ∀ i, f i=true ↔ A i) (he : Sampled A b n es) :
    es.length≤(hits f b n).length := by
  apply he.1.length_le_of_subset
  intro i hi
  obtain ⟨hl,hr,hh⟩ := he.2 i hi
  exact mem.mpr ⟨hl,hr,(hf i).mpr hh⟩

theorem choose (hf : ∀ i, f i=true ↔ A i) (hz : z≤(hits f b n).length) :
    ∃ es, Sampled A b n es ∧ es.length=z := by
  have h := full hf b n
  refine ⟨(hits f b n).take z,⟨h.1.sublist (List.take_sublist _ _),
    fun _ hi => h.2 _ (List.mem_of_mem_take hi)⟩,?_⟩
  rw [List.length_take,Nat.min_eq_left hz]

end LangtonsAnt.Bilateral.Active.Trace

/-!
# Comparison at a common clock origin

To test hits in [b+i,b+i+n), compare their offset-j predicates
in a source seen from b. Distinct timestamps stay distinct.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

theorem shifted (he : Sampled A (b+i) n es)
    (hf : ∀ j, i≤j → j<i+n → A (b+j) → f j=true) :
    es.length≤(hits f i n).length := by
  have hu : (es.map (fun x => x-b)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ he.1
    intro x y hx hy hne heq
    have h₀ := (he.2 _ hx).1
    have h₁ := (he.2 _ hy).1
    change x-b=y-b at heq
    exact hne (by omega)
  have hv : es.map (fun x => x-b) ⊆ hits f i n := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    obtain ⟨ha,hr,hg⟩ := he.2 x hx
    refine mem.mpr ⟨by omega,by omega,hf _ (by omega) (by omega) ?_⟩
    rwa [Nat.add_sub_of_le (by omega : b≤x)]
  have hl := hu.length_le_of_subset hv
  rwa [List.length_map] at hl

def horizon (B M : Nat) := B+B-1+M

def flag (k M : Nat) (s : State) (i : Nat) := watch (run s i) k M

theorem flag_iff (k M : Nat) (s : State) (i : Nat) : flag k M s i=true ↔ Probe k M s i :=
  watch_iff

theorem dominated (ht : Prefix (run s b) r (horizon B M))
    (hl : i+B≤B+B) (he : Sampled (Probe k M s) (b+i) B es) :
    es.length≤(hits (flag k M r) i B).length := by
  apply shifted he
  intro j _ hj hc
  apply (flag_iff _ _ _ _).mpr
  have hh := ht.after (by unfold horizon;omega : j+M≤horizon B M)
  apply (hh.fits k).mp
  rw [← run_add]
  exact hc

end LangtonsAnt.Bilateral.Active.Trace

/-!
# A finite Boolean test on all read words of the sufficient horizon

No branch asks for extendibility of the input word. Redundant
boards cannot invalidate a true universal two-block inequality.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

def check (k q Q B M : Nat) (s : State) : Bool :=
  let f := flag k M s
  let x := (hits f 0 B).length
  let y := (hits f B B).length
  decide (Q*y≤q*B ∨ Q*(x+y)≤q*(B+B))

def upper (k q Q B M : Nat) : Bool :=
  decide (0<B) && (Focus.book (horizon B M)).all (fun w => check k q Q B M (source w))

theorem check_iff :
    check k q Q B M s=true ↔
      Q*(hits (flag k M s) B B).length≤q*B ∨
      Q*((hits (flag k M s) 0 B).length+(hits (flag k M s) B B).length)≤q*(B+B) :=
  decide_eq_true_iff

theorem checked (h : Paired (Probe k M) q Q B) (s : State) :
    check k q Q B M s=true := by
  apply check_iff.mpr
  have hf := flag_iff k M s
  have hy := full hf B B
  exact h.2 s 0 _ _ (full hf 0 B) (by rwa [Nat.zero_add])

theorem sound (ht : Prefix (run s b) r (horizon B M)) (hc : check k q Q B M r=true)
    {xs ys : List Nat} (hx : Sampled (Probe k M s) b B xs)
    (hy : Sampled (Probe k M s) (b+B) B ys) :
    Q*ys.length≤q*B ∨ Q*(xs.length+ys.length)≤q*(B+B) := by
  have ha := dominated (i:=0) ht (by omega) hx
  have hb := dominated (i:=B) ht (by omega) hy
  rcases check_iff.mp hc with hh|hh
  · exact Or.inl (Nat.le_trans (Nat.mul_le_mul_left Q hb) hh)
  · exact Or.inr (Nat.le_trans (Nat.mul_le_mul_left Q (Nat.add_le_add ha hb)) hh)

end LangtonsAnt.Bilateral.Active.Trace

/-!
# Correctness and completeness against all physical boards

The source at an arbitrary start b is represented by its first
2B−1+M reads. The final test starts at lag 2B−1 and still fits.
-/
namespace LangtonsAnt.Bilateral.Active.Trace
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {p : Point} {f : Nat → Bool} {A : Nat → Prop}
  {b i j k m n q z B C D H M P Q : Nat} {es : List Nat} {w : List Bool}

theorem upper_iff :
    upper k q Q B M=true ↔ Paired (Probe k M) q Q B := by
  rw [upper,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hb,hc⟩
    refine ⟨hb,?_⟩
    intro s b xs ys hx hy
    obtain ⟨w,hw,ht⟩ := catalog (run s b) (horizon B M)
    exact sound ht (hc w hw) hx hy
  · exact fun h => ⟨h.1,fun _ _ => checked h _⟩

theorem gives (h : upper k q Q B M=true) :
    Affine (All k) q Q ∧ Affine (Probe k M) q Q :=
  ⟨(upper_iff.mp h).true_hits.affine,(upper_iff.mp h).affine⟩

theorem lower_needed (h : Best k z P) (hu : upper k q Q B M=true) : z*Q≤q*P :=
  (h.iff_rate q Q).mp (gives hu).1.rate

end LangtonsAnt.Bilateral.Active.Trace
