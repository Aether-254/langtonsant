import FoldRestore

/-!
# Exact reconstruction of a physical tail

This uses initial whiteness of the *whole* eastern half-plane, not
just the panel as in the forward acceptance proof. At the final real
launch, the synthesized seed agrees there at every site, not merely
those visited in the period. The agreement propagates forever.
-/

namespace LangtonsAnt
namespace FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {T P a e : Nat} {v : Point} {X : Int} {l : List Nat}

/-- No acceptance hypothesis. The supplied list is the actual left
entry list up to the translated final launch. -/
theorem Panel.reference (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (he : eastEntries X s (e+1+P)=a::l) :
    let u := seed P (l.map (fun j => row s j-row s a))
    ∀ i, Mirrors 0 (X,row s a) (run u i) (run s (e+1+i)) ∧
      readColor s (e+1+i)=readColor u i := by
  have he₀ : eastEntries X s (e+1+P)=eastEntries X s 0++a::l := he
  obtain ⟨_,_,ha,hz,he'⟩ := next_entry (Nat.zero_le _) he₀
  let B : Board := fun _ => false
  have hm₀ : Mirrors 0 (X,row s a) (launch B 0) (run s (a+1)) := by
    have hm₁ : Mirrors 0 (X,row s a) (launch B (row s a-row s a)) (run s (a+1)) := by
      apply mirror_launch ha
      intro p hp
      have hx : X≤(addPoint p (X,row s a)).1 := by simp only [addPoint];omega
      have h₀ := h.far 0 (Nat.zero_le _)
      rw [eastern_board_fixed (s:=s) (Nat.zero_le (a+1))
          (fun j hj hj' => west_in_gap h₀ hz hj (by omega)) hx,run_zero]
      exact hw _ hx
    rwa [Int.sub_self] at hm₁
  have hm := h.restore hl ha he' hm₀
  intro u i
  have hm' : Mirrors 0 (X,row s a) (run u i) (run s (e+1+i)) := by
    have hu := mirror_from_source hm (show e+1≤e+1+i by omega)
      (fun j hj _ => hl.2 j (by omega))
    rwa [show e+1+i-(e+1)=i by omega] at hu
  refine ⟨hm',?_⟩
  have hx := hl.2 (e+1+i) (by omega)
  have hh := congrArg Prod.fst hm'.1
  simp only [East,addPoint] at hh hx
  rw [readColor,readColor,hm'.1]
  exact hm'.2.2 _ (by omega)

/-- Every future pose and read, together with the eastern board, is
recovered by a single accepted list after a fixed spatial translation. -/
def Reference (s : State) (t : Nat) (w : Point) (u : State) : Prop :=
  ∀ i, Mirrors 0 w (run u i) (run s (t+i)) ∧ readColor s (t+i)=readColor u i

end FreshPieces.Fold

open DiagonalStrip FreshPieces FreshPieces.Fold EastExcursionReplay

variable {s : State} {T P : Nat} {v : Point}

/-- A reference may be obtained arbitrarily late in the original orbit. -/
theorem HighwayFrom.fold_reference (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hm : 0<v.1) (N : Nat) :
    ∃ (t : Nat) (w : Point) (ys : List Int), N≤t ∧ T≤t ∧
      Fold.accepts v P ys=true ∧ Fold.Reference s t w (Fold.seed P ys) := by
  obtain ⟨R,hr,hw⟩ := far_panel h hf hm
  let K := max (s.pos.1+(N:Int)) R
  have hu : Fold.Panel s T P v K := by
    refine ⟨h,hm,hr.period,?_⟩
    intro j hj
    have := hr.far j hj
    dsimp [K]
    omega
  obtain ⟨X,hx,_,hp,hc⟩ := hu.choose
  obtain ⟨e,hl⟩ := hp.last
  have hw' (p : Point) (ph : X≤p.1) : s.board p=false :=
    hw p (by dsimp [K] at hx;omega)
  obtain ⟨a,l,he,ht⟩ := hp.witness hl (fun p ph => hw' p ph.1) (hc _)
  have h₁ := hl.1.2
  have h₂ := x_le_xstart_add_time s (e+1)
  have h₃ : T≤e+1 := Nat.le_of_not_lt
    (fun h' => Int.not_le_of_gt (hp.far _ (by omega)) h₁)
  refine ⟨e+1,(X,Fold.row s a),_,?_,h₃,ht,hp.reference hl hw' he⟩
  dsimp [K] at hx
  unfold East at h₁
  omega

#print axioms FreshPieces.Fold.Panel.reference
#print axioms HighwayFrom.fold_reference

end LangtonsAnt
