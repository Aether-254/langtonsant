import TideCheck

/-!
# Identifying the actual active labels

The spare labels are ordered by the concatenation of the lower and
upper extra lists; no physical time order is prescribed. The two
matched-pair flags are recovered from their incidence counts.
-/
namespace LangtonsAnt.OddTransit.Tide
open TwoCellDiagonal Wall Comet Comet.Node
open Ray (Roster)

variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (L : Roster P r t) (H : Roster P r (t+2))

theorem low_correct (A : Scene P r t)
    (hs : L.extra true ++ H.extra false = [A.p.i,A.q.i]) :
    (L.extra true).length = low A.z := by
  have top {i : Nat} (he : i∈H.extra false) {z : Bool} (hb : beta r i = !z) : z=true := by
    rw [H.directs he] at hb
    cases z <;> simp at hb ⊢
  have bot {i : Nat} (he : i∈L.extra true) {z : Bool} (hb : beta r i = !z) : z=false := by
    rw [L.directs he] at hb
    cases z <;> simp at hb ⊢
  cases e : L.extra true with
  | nil =>
    rw [e,List.nil_append] at hs
    have hp := top (by simp [hs]) A.p.active
    have hq := top (by simp [hs]) A.q.active
    simp [low,Scene.z,hp,hq]
  | cons i is =>
    rw [e,List.cons_append] at hs
    obtain ⟨rfl,ht⟩ := List.cons.inj hs
    have hp := bot (by simp [e]) A.p.active
    cases is with
    | nil =>
      rw [List.nil_append] at ht
      have hq := top (by simp [ht]) A.q.active
      simp [low,Scene.z,hp,hq]
    | cons j js =>
      rw [List.cons_append] at ht
      obtain ⟨rfl,hu⟩ := List.cons.inj ht
      have hq := bot (by simp [e]) A.q.active
      have hj := (List.append_eq_nil_iff.mp hu).1
      simp [low,Scene.z,hp,hq,hj]

theorem pair_correct (q : Roster P r t) (s p : Bool) (he : q.matched s = pair p) :
    (beta r q.wu=s ↔ p=true) ∧ (beta r q.wd=s ↔ p=true) := by
  cases p
  · obtain ⟨x,y⟩ := (q.neither _).mp he
    simp [x,y]
  · obtain ⟨x,y⟩ := (q.both _).mp he
    simp [x,y]

theorem mem_active (p q : Bool) (x : Node) :
    x∈active p q ↔ (p=true ∧ (x=a ∨ x=b)) ∨
      (q=true ∧ (x=c ∨ x=d)) ∨ x=zeta ∨ x=eta := by
  cases p <;> cases q <;> simp [active,or_assoc]

theorem active_correct (A : Scene P r t)
    (hl : A.lo=L.toCore) (hh : A.hi=H.toCore)
    {p q : Bool} (hm : L.matched true=pair p) (hn : H.matched false=pair q)
    {l u : List Node} (g : A.flow.Draw l u) :
    ∀ i, i ∈ l++u ↔ i ∈ active p q := by
  have hp := pair_correct L _ _ hm
  have hq := pair_correct H _ _ hn
  intro i
  by_cases hw : i∈whites
  · rw [A.occurs g hw,mem_active]
    simp [whites] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [Scene.source,Scene.phase,hl,high,hp.1]
    · simp [Scene.source,Scene.phase,hl,high,hp.2]
    · simp [Scene.source,Scene.phase,hh,high,hq.2]
    · simp [Scene.source,Scene.phase,hh,high,hq.1]
    · simp [Scene.source,Scene.phase,high,Scene.z,A.p.active]
    · simp [Scene.source,Scene.phase,high,Scene.z,A.q.active]
  · exact iff_of_false (fun h => hw (g.white h)) (by
      intro h;apply hw
      rw [mem_active] at h
      simp [whites]
      grind)

end LangtonsAnt.OddTransit.Tide
