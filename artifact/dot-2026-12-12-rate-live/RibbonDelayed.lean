import RibbonAnchors

/-!
# Coordinated witnesses at every delay and heading
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

private theorem padded_early {s : State} {b d : Int} {M i : Nat}
    (hb : front s 0 0 0 0 .east M≤b) (hd : front s 0 0 0 0 .north M≤d)
    (hi : i<M) :
    record s 0 b 0 d i=true ↔
      front s 0 0 0 0 .west i < along .west (run s (i+1)).pos ∨
      front s 0 0 0 0 .south i < along .south (run s (i+1)).pos := by
  have he : along .east (run s (i+1)).pos≤b :=
    Int.le_trans (front_head _ _ _ _ _ _ _) (Int.le_trans (front_mono _ _ _ _ _ _ hi) hb)
  have hn : along .north (run s (i+1)).pos≤d :=
    Int.le_trans (front_head _ _ _ _ _ _ _) (Int.le_trans (front_mono _ _ _ _ _ _ hi) hd)
  rw [mark]
  constructor
  · rintro ⟨q,hq⟩
    cases q with
    | east =>
      have : b≤front s 0 b 0 d .east i := edge_initial _ _ _
      omega
    | north =>
      have : d≤front s 0 b 0 d .north i := edge_initial _ _ _
      omega
    | west => exact .inl hq
    | south => exact .inr hq
  rintro (hw|hs)
  · exact ⟨.west,hw⟩
  exact ⟨.south,hs⟩

private theorem padded_word {b d : Int} {M : Nat} (hm : 12080+104≤M)
    (hb : front blank 0 0 0 0 .east M≤b) (hd : front blank 0 0 0 0 .north M≤d) :
    record blank 0 b 0 d=record blank 0 (front blank 0 0 0 0 .east M) 0
      (front blank 0 0 0 0 .north M) := by
  funext i
  by_cases hi : i<M
  · rw [Bool.eq_iff_iff,padded_early hb hd hi,
      padded_early (Int.le_refl _) (Int.le_refl _) hi]
  exact pad_inactive blank_standard.1 (by omega) _ _ _ _ _ _

/-- A single, arbitrarily late common panel at t, a single untagged
record function on all of ℕ, and a single square can be realized at
*every* observation delay through L with any of the four headings.
Different delays can require different trajectories. -/
theorem delayed_headings (K L : Nat) :
    ∃ t≥K, ∃ (R : Int) (w : Nat → Bool),
      Probe.bare (fun i => w (t+i))=true ∧
      Probe.checkEnd (fun i => w (t+1874+i))=true ∧
      ∀ n≤L, ∀ q, WitnessAt (t+2291+n) (Survey.anchor R) w q := by
  obtain ⟨U,hu⟩ := signal_of_standard blank_standard 0 0 0 0
  let V := U+104*(K+12184)
  let t := V+92
  let M := t+2291+L
  let B := front blank 0 0 0 0 .east M
  let D := front blank 0 0 0 0 .north M
  have hv : 12080+104≤V := by unfold V;omega
  have hm : 12080+104≤M := by unfold M t;omega
  have hh : PulseFrom blank 0 B 0 D V := by
    intro i
    rw [pad_inactive blank_standard.1 (Nat.le_trans hv (Nat.le_add_right _ i)) 0 B 0 D 0 0]
    exact hu.later (K+12184) i
  have hp := Probe.bare_accepts hh
  obtain ⟨R,hr⟩ := common_span blank M
  refine ⟨t,by unfold t V;omega,R,record blank 0 B 0 D,hp,(Probe.bare_iff.mp hp).2,?_⟩
  intro n hn
  let N := t+2291+n
  obtain ⟨b,d,hb,hd,hx,hy,hf,he⟩ := hr N (Nat.add_le_add_left hn _)
  have hw : WitnessAt N (survey blank 0 b 0 d N) (record blank 0 B 0 D) (run blank N).dir :=
    ⟨blank,0,b,0,d,fun _ => rfl,⟨Int.le_refl _,hb,Int.le_refl _,hd⟩,
      padded_word hm hx hy,rfl,rfl⟩
  have ha := hw.anchor hf
  rw [he] at ha
  exact ha

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.delayed_headings
