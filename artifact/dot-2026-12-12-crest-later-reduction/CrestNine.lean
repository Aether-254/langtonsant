import Crest138Search

/-! The nine-row timed checker parameterized by budget and terminal condition. -/
namespace LangtonsAnt.RankPorts.Vault.CrestScan
open Packed
open Triad (Rail Branch Branches Query Mark reserve)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def room (budget : Nat → Nat) (c : Triad.Cursor) : Nat :=
  let spent := c.e+c.o
  let d := c.d+1
  let available := budget d-spent
  if d≤7 then min available (budget 7-spent-(7-d)) else available

def pool (budget : Nat → Nat) (c : Triad.Cursor) (r : Rail) := Triad.choose c.f (odd c.d) (room budget c) r

def admissible (budget : Nat → Nat) (c : Triad.Cursor) (x y z : Nat) : Bool :=
  let t := c.mark false x y z
  let j := c.charge x y z
  let d := c.d+1
  decide (0<j ∧ j≤room budget c) &&
    (c.d != 0 || decide (x≤y ∧ y≤z)) &&
    (decide (7≤d) || decide (t.total+reserve (7-d) (odd d) t.sig≤budget 7)) &&
    (decide (9≤d) || decide (t.total+reserve 1 (odd d) t.sig≤budget (d+1))) &&
    (decide (8≤d) || decide (t.total+reserve 2 (odd d) t.sig≤budget (d+2)))

def options (budget : Nat → Nat) (c : Triad.Cursor) : Branches :=
  let bs := buckets (pool budget c .blue)
  let cs := buckets (pool budget c .gold)
  (buckets (pool budget c .red)).flatMap fun a =>
    bs.flatMap fun b => cs.flatMap fun g =>
      if admissible budget c a.1 b.1 g.1 then
        a.2.flatMap (fun x => b.2.flatMap (fun y => g.2.map (x,y,·))) else []

abbrev query : Query := ⟨Triad.chart,false⟩

def jump (c : Triad.Cursor) (z : Branch) : Option Triad.Cursor :=
  (Bulk.guardedClose (Triad.raw (Triad.pack z))).map (query.advance c z)

def check (next : Triad.Cursor → Bool) (c : Triad.Cursor) (z : Branch) : Bool :=
  match jump c z with
  | none => true
  | some b => next b

def verify (budget : Nat → Nat) (terminal : Triad.Cursor → Bool) : Nat → Triad.Cursor → Bool
  | 0,c => terminal c
  | n+1,c => (options budget c).all (check (verify budget terminal n) c)

private theorem bucket_mem {x : Lane} {xs : List Lane} (h : x ∈ xs) :
    ∃ b ∈ buckets xs, b.1 = x.length ∧ x ∈ b.2 := by
  have put (y : Lane) (l : List Bucket) (hh : y = x ∨ ∃ b ∈ l, b.1 = x.length ∧ x ∈ b.2) :
      ∃ b ∈ insertLane y.length y l, b.1 = x.length ∧ x ∈ b.2 := by
    induction l with
    | nil =>
      simp at hh
      subst y
      simp [insertLane]
    | cons b bs ih =>
      obtain ⟨m,ys⟩ := b
      rw [insertLane]
      by_cases h₁ : y.length = m
      · simp only [h₁, beq_self_eq_true, ↓reduceIte]
        rcases hh with rfl|⟨b,hb,he,hx⟩
        · exact ⟨_, List.mem_cons_self, h₁.symm, List.mem_cons_self⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, List.mem_cons_of_mem _ hx⟩
          · exact ⟨b, List.mem_cons_of_mem _ hb, he, hx⟩
      · simp only [beq_iff_eq, h₁, ↓reduceIte]
        rcases hh with h|⟨b,hb,he,hx⟩
        · obtain ⟨z,hz,hz'⟩ := ih (.inl h)
          exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, hx⟩
          · obtain ⟨z,hz,hz'⟩ := ih (.inr ⟨b,hb,he,hx⟩)
            exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [buckets]
    apply put
    rcases List.mem_cons.mp h with h|h
    · exact .inl h.symm
    · exact .inr (ih h)

private theorem option_mem {budget : Nat → Nat} {c : Triad.Cursor} {x y z : Lane}
    (hx : x∈pool budget c .red) (hy : y∈pool budget c .blue) (hz : z∈pool budget c .gold)
    (ha : admissible budget c x.length y.length z.length=true) : (x,y,z)∈options budget c := by
  obtain ⟨a,ha',ae,ax⟩ := bucket_mem hx
  obtain ⟨b,hb',be,by'⟩ := bucket_mem hy
  obtain ⟨g,hg',ge,gz⟩ := bucket_mem hz
  apply List.mem_flatMap.mpr
  refine ⟨a,ha',List.mem_flatMap.mpr ⟨b,hb',List.mem_flatMap.mpr ⟨g,hg',?_⟩⟩⟩
  simp only [ae,be,ge,ha,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨x,ax,List.mem_flatMap.mpr ⟨y,by',List.mem_map_of_mem gz⟩⟩

theorem rejects (w : Word) (hk : w.Canonical false) (hd : w.depth=9)
    (ht : w.Trimmed) (budget : Nat → Nat) (terminal : Triad.Cursor → Bool)
    (hl : ∀ d≤9, w.mass false d≤budget d)
    (hterm : ∀ c, c.d=9 → Triad.shape c.f=Triad.shape (w.front false 9) →
      c.e=w.cost false 9 false → c.o=w.cost false 9 true → terminal c=false)
    {c : Triad.Cursor} {n : Nat}
    (hf : Fits w false c) (hN : c.d+n=9) (hv : verify budget terminal n c=true) : False := by
  have hspan := w.depth_le
  have hb := hl 7 (by decide)
  induction n generalizing c with
  | zero =>
    change terminal c=true at hv
    have he : c.d=9 := by omega
    have hm := hf.model.shape_eq
    rw [he] at hm
    rw [hterm c he hm (he ▸ hf.even) (he ▸ hf.oddCost)] at hv
    contradiction
  | succ n ih =>
    have hstep : c.d<w.depth := by omega
    have hc : w.cross false c.d≤room budget c := by
      have h₁ := hl (c.d+1) (by omega)
      rw [w.mass_step] at h₁
      simp only [room,hf.spent]
      by_cases h₇ : c.d+1≤7
      · simp only [h₇,↓reduceIte]
        apply Nat.le_min.mpr
        have h₂ := w.mass_gap false (d:=c.d+1) (n:=7) h₇ (by omega)
        rw [w.mass_step] at h₂
        exact ⟨by omega,by omega⟩
      · simpa only [h₇,↓reduceIte] using (show w.cross false c.d≤budget (c.d+1)-w.mass false c.d by omega)
    obtain ⟨x,hx,y,hy,z,hz,ts,hr⟩ := Triad.proposals hf.model
      (w.strip_legal ht hk.1 hstep) (w.strip_small ht hk.1 hstep)
      (cap:=room budget c) (fun _ => by rw [w.far_flow];exact hc)
    have hj : c.charge x.length y.length z.length = w.cross false c.d := hf.charge hr
    have hm : c.mark false x.length y.length z.length = w.ticket false (c.d+1) := hf.mark hr
    have hneed {k d : Nat} (hd' : d≤k) (hk' : k≤9) :
        w.mass false d + reserve (k-d) (odd d) (Triad.shape (w.front false d)) ≤ w.mass false k :=
      w.need ht hk.1 d k hd' (by omega)
    have ha : admissible budget c x.length y.length z.length=true := by
      simp only [admissible,hj,hm,Word.ticket,Bool.and_eq_true,decide_eq_true_eq]
      have hord : (c.d != 0 || decide (x.length≤y.length ∧ y.length≤z.length)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases hz : c.d=0
        · exact .inr (decide_eq_true (Fits.ordered hr hk hz))
        · exact .inl (by simp [hz])
      have h₇ : (decide (7≤c.d+1) ||
          decide (w.mass false (c.d+1) + reserve (7-(c.d+1)) (odd (c.d+1))
            (Triad.shape (w.front false (c.d+1)))≤budget 7)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases he : 7≤c.d+1
        · exact .inl (decide_eq_true he)
        · exact .inr (decide_eq_true (Nat.le_trans (hneed (by omega) (by decide)) hb))
      have h₈ : (decide (9≤c.d+1) ||
          decide (w.mass false (c.d+1) + reserve 1 (odd (c.d+1))
            (Triad.shape (w.front false (c.d+1)))≤budget (c.d+1+1))) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases he : 9≤c.d+1
        · exact .inl (decide_eq_true he)
        · right
          apply decide_eq_true
          have h := hneed (d:=c.d+1) (k:=c.d+1+1) (by omega) (by omega)
          rw [show c.d+1+1-(c.d+1)=1 by omega] at h
          exact Nat.le_trans h (hl _ (by omega))
      have h₉ : (decide (8≤c.d+1) ||
          decide (w.mass false (c.d+1) + reserve 2 (odd (c.d+1))
            (Triad.shape (w.front false (c.d+1)))≤budget (c.d+1+2))) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases he : 8≤c.d+1
        · exact .inl (decide_eq_true he)
        · right
          apply decide_eq_true
          have h := hneed (d:=c.d+1) (k:=c.d+1+2) (by omega) (by omega)
          rw [show c.d+1+2-(c.d+1)=2 by omega] at h
          exact Nat.le_trans h (hl _ (by omega))
      exact ⟨⟨⟨⟨⟨w.cross_pos false (d:=c.d) (by omega),hc⟩,hord⟩,h₇⟩,h₈⟩,h₉⟩
    have ho := option_mem hx hy hz ha
    rw [verify,List.all_eq_true] at hv
    have hv' := hv (x,y,z) ho
    have hraw : Model (Triad.times (w.strip false c.d)) (Triad.raw (Triad.pack (x,y,z))) := hr.raw_ok
    have hm' : Model (Triad.times (w.strip false c.d)) (Triad.matrix (x,y,z)) :=
      Bulk.close_ok hraw
    have hguard : jump c (x,y,z)=some (query.advance c (x,y,z) (Triad.matrix (x,y,z))) := by
      unfold jump
      rw [Bulk.guardedClose_eq_on_model hraw]
      rfl
    rw [check,hguard] at hv'
    let b := query.advance c (x,y,z) (Triad.matrix (x,y,z))
    have hbd : b.d = c.d+1 := rfl
    have hp := hr.project_ok hm' false (odd c.d)
    by_cases he : c.d+1=9
    · have hz : n=0 := by omega
      have hgood : terminal b=true := by
        simpa only [hz,verify] using hv'
      have hshape := hp.shape_eq
      rw [←w.front_shape false c.d,he] at hshape
      have hEven : b.e=w.cost false 9 false := by
        have hExact := congrArg Mark.e hm
        change b.e=w.cost false (c.d+1) false at hExact
        simpa only [he] using hExact
      have hOdd : b.o=w.cost false 9 true := by
        have hExact := congrArg Mark.o hm
        change b.o=w.cost false (c.d+1) true at hExact
        simpa only [he] using hExact
      rw [hterm b (hbd.trans he) hshape hEven hOdd] at hgood
      contradiction
    · apply ih (c:=b) _ (by omega) hv'
      refine ⟨?_,congrArg Mark.e hm,congrArg Mark.o hm⟩
      change Triad.Models (Triad.project false (odd c.d) (Triad.three x y z) (Triad.matrix (x,y,z)))
        (w.front false (c.d+1))
      rw [w.front_step hk.1 (by omega)]
      exact hp

#print axioms rejects
end LangtonsAnt.RankPorts.Vault.CrestScan
