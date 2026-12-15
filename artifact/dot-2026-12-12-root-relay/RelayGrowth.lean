import RelayMetric

/-!
# Rooted geometric enumeration of the possible patches

Start at any chosen anchor. At each extension, attach one genuinely
new point to an older point by a short edge. A network can always be
built in this way, without adding or losing any entry.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Cone (count cost)
noncomputable section
open scoped Classical

inductive Growth (p : Point) (d : Nat) : List Point → Prop where
  | start : Growth p d [p]
  | step {B : List Point} {x y : Point} (prev : Growth p d B)
      (fresh : x∉B) (known : y∈B) (link : Near y x d) : Growth p d (x::B)

variable {A B : List Point} {p q : Point} {d r : Nat}

theorem Growth.seed (h : Growth p d B) : p∈B := by
  induction h with
  | start => simp
  | step _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Growth.nodup (h : Growth p d B) : B.Nodup := by
  induction h with
  | start => simp
  | step _ hf _ _ ih => exact List.nodup_cons.mpr ⟨hf,ih⟩

theorem Growth.count_le (h : Growth p d B) (hs : B⊆A) :
    B.length≤count A (fun v => v∈B) := by
  induction h with
  | start =>
    have hp : p∈A := hs (by simp)
    simpa only [List.mem_singleton,List.length_singleton] using Cone.one hp
  | @step B x y _ hf _ _ ih =>
    have ht := ih (fun _ hz => hs (List.mem_cons_of_mem _ hz))
    have hu := cost (P:=fun v => v∈B) (R:=fun v => v∈x::B)
      (hs List.mem_cons_self) List.mem_cons_self hf (fun _ hz => List.mem_cons_of_mem _ hz)
    rw [List.length_cons]
    omega

theorem Growth.length_le (h : Growth p d B) (hs : B⊆A) :
    B.length≤A.length := Nat.le_trans (h.count_le hs) (List.length_filter_le _ _)

theorem Network.full (h : Network A d) (he : ∀ z, z∈A ↔ z∈B) :
    A.length≤B.length := by
  apply Nat.le_of_not_gt
  intro hl
  have ht : Part A B [] := ⟨fun z => by simp [he],by simp⟩
  obtain ⟨_,_,q,hq,_⟩ := h _ _ ht hl (by simp;omega)
  simp at hq

theorem Network.expand (h : Network A d) (P : Point → Prop)
    (hp : p∈A) (hq : q∈A) (hy : P p) (hn : ¬P q) :
    ∃ y∈A, P y ∧ ∃ x∈A, ¬P x ∧ Near y x d := by
  let L := A.filter (fun v => decide (P v))
  let R := A.filter (fun v => @decide (¬P v) (Classical.propDecidable _))
  have hl (v : Point) : v∈L ↔ v∈A ∧ P v := by simp [L]
  have hr (v : Point) : v∈R ↔ v∈A ∧ ¬P v := by simp [R]
  have ht : Part A L R := by
    constructor
    · intro v
      rw [hl,hr]
      by_cases hv : P v <;> simp [hv]
    · intro v he hu
      exact ((hr _).mp hu).2 ((hl _).mp he).2
  have hu : count A (fun _ => True)=A.length := by simp [count]
  have ha : L.length<A.length := by
    have hc := cost (P:=P) (R:=fun _=>True) hq trivial hn (fun _ _=>trivial)
    exact Nat.le_trans hc (Nat.le_of_eq hu)
  have hb : R.length<A.length := by
    have hc := cost (P:=fun v => ¬P v) (R:=fun _=>True) hp trivial
      (fun hh => hh hy) (fun _ _=>trivial)
    exact Nat.le_trans hc (Nat.le_of_eq hu)
  obtain ⟨y,he,x,hw,hc⟩ := h _ _ ht ha hb
  exact ⟨y,((hl _).mp he).1,((hl _).mp he).2,x,((hr _).mp hw).1,((hr _).mp hw).2,hc⟩

theorem Network.extend (h : Network A d) (hg : Growth p d B)
    (hs : B⊆A) (hl : A.length≤B.length+r) :
    ∃ C, Growth p d C ∧ C.length=A.length ∧ ∀ z, z∈A ↔ z∈C := by
  induction r generalizing B with
  | zero =>
    have ht (z : Point) : z∈A ↔ z∈B := by
      refine ⟨?_,fun hz => hs hz⟩
      intro hz
      apply Classical.byContradiction
      intro hn
      have hu := hg.count_le hs
      have hv := cost (P:=fun v=>v∈B) (R:=fun _=>True) hz trivial hn (fun _ _=>trivial)
      have hw : count A (fun _ => True)=A.length := by simp [count]
      omega
    exact ⟨B,hg,Nat.le_antisymm (hg.length_le hs) (h.full ht),ht⟩
  | succ r ih =>
    by_cases ht : ∃ q∈A, q∉B
    · obtain ⟨q,hq,hn⟩ := ht
      obtain ⟨y,_,hy,x,hx,hf,he⟩ := h.expand (fun v => v∈B) (hs hg.seed) hq hg.seed hn
      apply ih (.step hg hf hy he) _ (by rw [List.length_cons];omega)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx
      · exact hs hz
    · have he (z : Point) : z∈A ↔ z∈B :=
        ⟨fun hz => Classical.byContradiction (fun hn => ht ⟨z,hz,hn⟩),fun hz => hs hz⟩
      exact ⟨B,hg,Nat.le_antisymm (hg.length_le hs) (h.full he),he⟩

theorem Network.order (h : Network A d) (hp : p∈A) :
    ∃ B, Growth p d B ∧ B.length=A.length ∧ ∀ z, z∈A ↔ z∈B :=
  h.extend .start (by simpa) (r:=A.length) (by omega)

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
