import ActiveReceipt

/-!
# One true attaining source for every lookahead beyond a common cutoff

A row records both the attained data and the universal upper bound.
The source used in the row is finite, but the compared sources need
not be.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}

structure Row where
  span : Nat
  src : State
  hits : List Nat

def Peak (k H M : Nat) (e : Row) :=
  Average.Model e.src (3*H) ∧ Sampled (low e.src k) 0 e.span e.hits ∧
    ∀ s b es, Sampled (Probe k M s) b e.span es → es.length≤e.hits.length

theorem coarsen (hd : M≤D) (s : State) (i : Nat) :
    Probe k D s i → Probe k M s i := fun hh => FitsCap.cut hh hd

theorem further (D : Nat) (s : State) (i : Nat) : All k s i → Probe k D s i :=
  fun hh => of_cap hh D

theorem Peak.visible {e : Row} (h : Peak k H M e) (D : Nat) :
    Sampled (Probe k D e.src) 0 e.span e.hits :=
  Receipt.mapped (further D) h.2.1

theorem Peak.upper {e : Row} (h : Peak k H M e) (hd : M≤D)
    (he : Sampled (Probe k D s) b e.span es) : es.length≤e.hits.length :=
  h.2.2 _ _ _ (Receipt.mapped (coarsen hd) he)

theorem Peak.actual {e : Row} (h : Peak k H M e)
    (he : Sampled (low s k) b e.span es) : es.length≤e.hits.length :=
  h.2.2 _ _ _ (Receipt.mapped (further M) he)

end LangtonsAnt.Bilateral.Active.Envelope

/-!
# Choose a maximum by minimizing the missing count

The optimizer at the common lookahead is pulled back to one actual
normalized finite model. Its sample survives every larger lookahead.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}
variable {e : Row} {ts : List Row}

theorem realize (h : Common H M) (hn : n≤H) (he : Sampled (Probe k M s) b n es) :
    ∃ u ys, Average.Model u (3*H) ∧ Sampled (low u k) 0 n ys ∧
      ys.length=es.length := by
  obtain ⟨r,_,hc,_,hf,_⟩ := h.transfer s b
  have hr := Billing.recenter (k:=k) (b:=b) (i:=0) he (by omega : 0+n≤H) hf
  obtain ⟨u,hu,hx⟩ := Average.normalize hc
  exact ⟨u,_,hu,Laurels.relay hx hr,List.length_map _⟩

theorem maximum (h : Common H M) (k : Nat) (hn : n≤H) :
    ∃ e : Row, e.span=n ∧ Peak k H M e := by
  let F := fun d => ∃ s b es, Sampled (Probe k M s) b n es ∧ n=es.length+d
  have h₀ : F n := ⟨blank,0,[],⟨List.nodup_nil,by simp⟩,by simp⟩
  obtain ⟨d,⟨s,b,es,hs,hl⟩,hf⟩ := exists_first_nat F ⟨n,h₀⟩
  obtain ⟨u,ys,hu,hy,he⟩ := realize h hn hs
  refine ⟨⟨n,u,ys⟩,rfl,hu,hy,?_⟩
  intro v t xs hx
  change Sampled (Probe k M v) t n xs at hx
  change xs.length≤ys.length
  have ht := hx.size
  exact Nat.le_of_not_gt fun hh =>
    hf (n-xs.length) (by omega) ⟨v,t,xs,hx,by omega⟩

theorem list (h : Common H M) (k : Nat) (hn : n≤H) :
    ∃ ts : List Row, ts.map Row.span=List.range n ∧ ∀ e ∈ ts, Peak k H M e := by
  induction n with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨ts,ht,hs⟩ := ih (by omega)
    obtain ⟨e,he,hp⟩ := maximum h k (by omega : n≤H)
    refine ⟨ts++[e],?_,?_⟩
    · rw [List.map_append,ht,List.map_cons,List.map_nil,he,List.range_succ]
    intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact hs u hu
    rwa [List.mem_singleton.mp hu]

end LangtonsAnt.Bilateral.Active.Envelope

/-!
# A common roster of exactly 2B rows

Each short length is represented once, including zero. A row's
sample maximizes the true count and every visible count with
lookahead at least M over all sources and starting times.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}
variable {e : Row} {ts : List Row}

structure Table (k q Q B M : Nat) (ts : List Row) : Prop where
  optimum : Best k q Q
  pair : Paired (Probe k M) q Q B
  spans : ts.map Row.span=List.range (B+B)
  peaks : ∀ e ∈ ts, Peak k (B+B) M e

theorem table (h : Best k q Q) (hq : 0<q) : ∃ B M ts, Table k q Q B M ts := by
  obtain ⟨B,M,hm,hp⟩ := probes h hq
  obtain ⟨ts,ht,hs⟩ := list hm k (Nat.le_refl _)
  exact ⟨B,M,ts,h,(hp M (Nat.le_refl _) q Q (Nat.le_refl _)).1,ht,hs⟩

theorem Table.size (h : Table k q Q B M ts) : ts.length=B+B := by
  have ht := congrArg List.length h.spans
  rwa [List.length_map,List.length_range] at ht

theorem Table.locate (h : Table k q Q B M ts) (hn : n<B+B) :
    ∃ e ∈ ts, e.span=n := by
  exact List.mem_map.mp (show n ∈ ts.map Row.span from by rwa [h.spans,List.mem_range])

theorem Table.empty (h : Table k q Q B M ts) :
    ∃ e ∈ ts, e.span=0 ∧ e.hits.length=0 := by
  have hb := h.pair.1
  obtain ⟨e,he,hn⟩ := h.locate (by omega : 0<B+B)
  have hl := (h.peaks e he).2.1.size
  exact ⟨e,he,hn,by omega⟩

theorem Table.attained (h : Table k q Q B M ts) (he : e ∈ ts) :
    Average.Model e.src (3*(B+B)) ∧ Sampled (low e.src k) 0 e.span e.hits ∧
    (∀ s b es, Sampled (low s k) b e.span es → es.length≤e.hits.length) ∧
    ∀ D, M≤D → Sampled (Probe k D e.src) 0 e.span e.hits ∧
      ∀ s b es, Sampled (Probe k D s) b e.span es → es.length≤e.hits.length := by
  have hp := h.peaks e he
  exact ⟨hp.1,hp.2.1,fun _ _ _ => hp.actual,
    fun D hd => ⟨hp.visible D,fun _ _ _ => hp.upper hd⟩⟩

end LangtonsAnt.Bilateral.Active.Envelope

/-!
# An exact simultaneous envelope at all integer slopes

The slope test is necessary even with an intercept. At every
payable slope the weak two-block rule removes the terminal
part, leaving one of the represented lengths.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}
variable {e : Row} {ts : List Row}

def Pass (ts : List Row) (z P C : Nat) :=
  ∀ e ∈ ts, P*e.hits.length≤z*e.span+C

theorem Table.necessary (h : Table k q Q B M ts) (ha : Bounds (All k) z P C) :
    q*P≤z*Q ∧ Pass ts z P C := by
  have hb : Affine (All k) z P := ⟨C,ha⟩
  exact ⟨(h.optimum.iff_rate z P).mp hb.rate,
    fun e he => ha e.src 0 e.span e.hits (h.peaks e he).2.1⟩

theorem Table.sufficient (h : Table k q Q B M ts) (hd : M≤D)
    (hz : q*P≤z*Q) (hp : Pass ts z P C) : Bounds (Probe k D) z P C := by
  have ha : Paired (Probe k D) z P B :=
    (h.pair.up h.optimum.denominator hz).weaken (coarsen hd)
  apply (ha.local_iff C).mpr
  intro s b n es hn hs
  obtain ⟨e,he,hx⟩ := h.locate hn
  rw [← hx] at hs ⊢
  exact Nat.le_trans (Nat.mul_le_mul_left P ((h.peaks e he).upper hd hs)) (hp e he)

theorem Table.actual (h : Table k q Q B M ts) (z P C : Nat) :
    Bounds (All k) z P C ↔ q*P≤z*Q ∧ Pass ts z P C := by
  refine ⟨h.necessary,?_⟩
  rintro ⟨hz,hp⟩ s b n es he
  exact h.sufficient (Nat.le_refl M) hz hp s b n es (Receipt.mapped (further M) he)

theorem Table.visible (h : Table k q Q B M ts) (hd : M≤D) (z P C : Nat) :
    Bounds (Probe k D) z P C ↔ Bounds (All k) z P C := by
  constructor
  · intro ha s b n es he
    exact ha s b n es (Receipt.mapped (further D) he)
  intro ha
  exact h.sufficient hd (h.necessary ha).1 (h.necessary ha).2

end LangtonsAnt.Bilateral.Active.Envelope

/-!
# Sharp intercepts, including zero

For a zero optimum intercept use the empty row. Otherwise, a
failure at the predecessor intercept must occur on a listed row.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}
variable {e : Row} {ts : List Row}

theorem Table.tangent (h : Table k q Q B M ts) (hz : q*P≤z*Q) :
    ∃ C, (∃ e ∈ ts, P*e.hits.length=z*e.span+C) ∧
      ∀ c, (Bounds (All k) z P c ↔ C≤c) ∧
        ∀ D, M≤D → (Bounds (Probe k D) z P c ↔ C≤c) := by
  have hf := (h.pair.true_hits.up h.optimum.denominator hz).affine
  obtain ⟨C,hc,hm⟩ := exists_first_nat (Bounds (All k) z P) hf
  have ha : ∀ c, Bounds (All k) z P c ↔ C≤c := by
    intro c
    refine ⟨fun hh => Nat.le_of_not_gt fun hl => hm c hl hh,?_⟩
    intro hl s b n es he
    exact Nat.le_trans (hc s b n es he) (Nat.add_le_add_left hl _)
  refine ⟨C,?_,fun c => ⟨ha c,fun _ hd => (h.visible hd z P c).trans (ha c)⟩⟩
  by_cases h₀ : C=0
  · obtain ⟨e,he,hn,hl⟩ := h.empty
    exact ⟨e,he,by rw [h₀,hn,hl,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]⟩
  apply Classical.byContradiction
  intro hn
  apply hm (C-1) (by omega)
  apply (h.actual z P (C-1)).mpr
  refine ⟨hz,?_⟩
  intro e he
  have hp := (h.necessary hc).2 e he
  have hne : P*e.hits.length≠z*e.span+C := fun hh => hn ⟨e,he,hh⟩
  omega

end LangtonsAnt.Bilateral.Active.Envelope

/-!
# The simultaneous statement

The table, sources and lookahead cutoff precede all choices of
slope, intercept and larger observation depth.
-/
namespace LangtonsAnt.Bilateral.Active.Envelope
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Window Visible Deadline Uniform Optimum Billing Receipt

variable {s r : State} {E : State → Nat → Prop}
  {b k n m q z B C D H M P Q : Nat} {es : List Nat}
variable {e : Row} {ts : List Row}

theorem simultaneous (h : Best k q Q) (hq : 0<q) :
    ∃ B M ts, Table k q Q B M ts ∧
      (∀ z P C, (Bounds (All k) z P C ↔ q*P≤z*Q ∧ Pass ts z P C) ∧
        ∀ D, M≤D → (Bounds (Probe k D) z P C ↔ Bounds (All k) z P C)) ∧
      ∀ z P, q*P≤z*Q → ∃ C, (∃ e ∈ ts, P*e.hits.length=z*e.span+C) ∧
        ∀ c, (Bounds (All k) z P c ↔ C≤c) ∧
          ∀ D, M≤D → (Bounds (Probe k D) z P c ↔ C≤c) := by
  obtain ⟨B,M,ts,ht⟩ := table h hq
  exact ⟨B,M,ts,ht,fun z P C => ⟨ht.actual z P C,fun _ hd => ht.visible hd z P C⟩,
    fun _ _ hz => ht.tangent hz⟩

end LangtonsAnt.Bilateral.Active.Envelope
