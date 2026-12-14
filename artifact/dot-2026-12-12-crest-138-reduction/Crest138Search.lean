import Crest138Limits
import BulkGuarded

namespace LangtonsAnt.RankPorts.Vault.Short138
open Packed
open Triad (Rail Branch Branches Query Mark reserve)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def room (c : Triad.Cursor) : Nat :=
  let spent := c.e+c.o
  let d := c.d+1
  let available := limit d-spent
  if d≤7 then min available (29-spent-(7-d)) else available

def pool (c : Triad.Cursor) (r : Rail) := Triad.choose c.f (odd c.d) (room c) r

def admissible (c : Triad.Cursor) (x y z : Nat) : Bool :=
  let t := c.mark false x y z
  let j := c.charge x y z
  let d := c.d+1
  decide (0<j ∧ j≤room c) &&
    (c.d != 0 || decide (x≤y ∧ y≤z)) &&
    (decide (7≤d) || decide (t.total+reserve (7-d) (odd d) t.sig≤29)) &&
    (decide (9≤d) || decide (t.total+reserve 1 (odd d) t.sig≤limit (d+1))) &&
    (decide (8≤d) || decide (t.total+reserve 2 (odd d) t.sig≤limit (d+2)))

def options (c : Triad.Cursor) : Branches :=
  let bs := buckets (pool c .blue)
  let cs := buckets (pool c .gold)
  (buckets (pool c .red)).flatMap fun a =>
    bs.flatMap fun b => cs.flatMap fun g =>
      if admissible c a.1 b.1 g.1 then
        a.2.flatMap (fun x => b.2.flatMap (fun y => g.2.map (x,y,·))) else []

abbrev query : Query := ⟨Triad.chart,false⟩

def jump (c : Triad.Cursor) (z : Branch) : Option Triad.Cursor :=
  (Bulk.guardedClose (Triad.raw (Triad.pack z))).map (query.advance c z)

def check (next : Triad.Cursor → Bool) (c : Triad.Cursor) (z : Branch) : Bool :=
  match jump c z with
  | none => true
  | some b => next b

def verify : Nat → Triad.Cursor → Bool
  | 0,_ => false
  | n+1,c => (options c).all (check (verify n) c)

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

private theorem option_mem {c : Triad.Cursor} {x y z : Lane}
    (hx : x∈pool c .red) (hy : y∈pool c .blue) (hz : z∈pool c .gold)
    (ha : admissible c x.length y.length z.length=true) : (x,y,z)∈options c := by
  obtain ⟨a,ha',ae,ax⟩ := bucket_mem hx
  obtain ⟨b,hb',be,by'⟩ := bucket_mem hy
  obtain ⟨g,hg',ge,gz⟩ := bucket_mem hz
  apply List.mem_flatMap.mpr
  refine ⟨a,ha',List.mem_flatMap.mpr ⟨b,hb',List.mem_flatMap.mpr ⟨g,hg',?_⟩⟩⟩
  simp only [ae,be,ge,ha,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨x,ax,List.mem_flatMap.mpr ⟨y,by',List.mem_map_of_mem gz⟩⟩

theorem Width16.reject (w : Word) (hp : w.P=138) (hw : w.span=16)
    (hk : w.Canonical false) (hd : w.depth=9)
    (ht : w.Trimmed) {c : Triad.Cursor} {n : Nat}
    (hf : Fits w false c) (hN : c.d+n=9) (hv : verify n c=true) : False := by
  have hl (d : Nat) (hm : d≤9) := lower_limit w hp hw hm
  have hb := hl 7 (by decide)
  change w.mass false 7≤29 at hb
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hstep : c.d<w.depth := by omega
    have hc : w.cross false c.d≤room c := by
      have h₁ := hl (c.d+1) (by omega)
      rw [w.mass_step] at h₁
      simp only [room,hf.spent]
      by_cases h₇ : c.d+1≤7
      · simp only [h₇,↓reduceIte]
        apply Nat.le_min.mpr
        have h₂ := w.mass_gap false (d:=c.d+1) (n:=7) h₇ (by omega)
        rw [w.mass_step] at h₂
        exact ⟨by omega,by omega⟩
      · simpa only [h₇,↓reduceIte] using (show w.cross false c.d≤limit (c.d+1)-w.mass false c.d by omega)
    obtain ⟨x,hx,y,hy,z,hz,ts,hr⟩ := Triad.proposals hf.model
      (w.strip_legal ht hk.1 hstep) (w.strip_small ht hk.1 hstep)
      (cap:=room c) (fun _ => by rw [w.far_flow];exact hc)
    have hj : c.charge x.length y.length z.length = w.cross false c.d := hf.charge hr
    have hm : c.mark false x.length y.length z.length = w.ticket false (c.d+1) := hf.mark hr
    have hneed {k d : Nat} (hd' : d≤k) (hk' : k≤9) :
        w.mass false d + reserve (k-d) (odd d) (Triad.shape (w.front false d)) ≤ w.mass false k :=
      w.need ht hk.1 d k hd' (by omega)
    have ha : admissible c x.length y.length z.length=true := by
      simp only [admissible,hj,hm,Word.ticket,Bool.and_eq_true,decide_eq_true_eq]
      have hord : (c.d != 0 || decide (x.length≤y.length ∧ y.length≤z.length)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases hz : c.d=0
        · exact .inr (decide_eq_true (Fits.ordered hr hk hz))
        · exact .inl (by simp [hz])
      have h₇ : (decide (7≤c.d+1) ||
          decide (w.mass false (c.d+1) + reserve (7-(c.d+1)) (odd (c.d+1))
            (Triad.shape (w.front false (c.d+1)))≤29)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases he : 7≤c.d+1
        · exact .inl (decide_eq_true he)
        · exact .inr (decide_eq_true (Nat.le_trans (hneed (by omega) (by decide)) hb))
      have h₈ : (decide (9≤c.d+1) ||
          decide (w.mass false (c.d+1) + reserve 1 (odd (c.d+1))
            (Triad.shape (w.front false (c.d+1)))≤limit (c.d+1+1))) = true := by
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
            (Triad.shape (w.front false (c.d+1)))≤limit (c.d+1+2))) = true := by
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
    by_cases he : c.d+1=w.depth
    · have hn : n=0 := by omega
      have hv0 : verify 0 b=true := hn ▸ hv'
      contradiction
    · apply ih (c:=b) _ (by omega) hv'
      refine ⟨?_,congrArg Mark.e hm,congrArg Mark.o hm⟩
      change Triad.Models (Triad.project false (odd c.d) (Triad.three x y z) (Triad.matrix (x,y,z))) (w.front false (c.d+1))
      rw [w.front_step hk.1 (by omega)]
      exact hr.project_ok hm' false (odd c.d)

theorem width16_of_check (hv : verify 9 Triad.start=true) {r : Nat→Bool}
    (h : ConsistentWord 138 r) (hd : wordDrift 138 r=(3,-3)) :
    layerWidth 138 r≠16 := by
  intro he
  obtain ⟨w,hp,hr,hs,ht⟩ := Vault.choose h hd false 9 (by omega)
  have hw : w.span=16 := by simp [Word.span,hp,hr,he]
  obtain ⟨a,hk⟩ := w.canonical hs.symm
  let v := w.orient a
  have hv' : v.Trimmed := lower_trimmed v hp hw hs ht
  exact Width16.reject v hp hw hk ht hv' (fits_start v false) rfl hv

#print axioms Width16.reject
#print axioms width16_of_check
end LangtonsAnt.RankPorts.Vault.Short138
