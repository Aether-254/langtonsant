import TwelveEnergySound
import WesternEpisode
import TwelveLocalGate

/-!
# Guarded western episodes

A western episode can travel arbitrarily far left. A step touching
the part outside the local guard leaves the ten-cell triangle alone,
and both ends lie in the same exterior port of the transducer. No
height assumption is made in that remote region.
-/
namespace LangtonsAnt.Twelve.Energy

structure OpenCut (s : State) (X B : Int) (N : Nat) : Prop where
  west : s.pos.1 < X-4
  fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  guard : Guard s X B N

theorem OpenCut.later {s : State} {X Y B : Int} {N : Nat}
    (h : OpenCut s X B N) (hxy : X ≤ Y) : OpenCut s Y B N :=
  ⟨by have := h.west;omega,fun p hp => h.fresh p (by omega),h.axis,
    h.guard.weaken hxy (Nat.le_refl _)⟩

theorem OpenCut.gate {s : State} {X B : Int} {t b N : Nat}
    (h : OpenCut s X B N) (ht : t ≤ N)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=X)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape X B (run s t).board b) :
    LangtonsAnt.Twelve.gate b (weight (run s t).pos-B).toNat = true := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  exact gate_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) ht)
    he hp (by omega) (by omega) hm


theorem Kind.good (k : Kind) : k.table.good = true := by
  cases k
  · exact Western.floor_good
  · exact Western.near_good
  · exact Western.high_good
  · exact Western.high_good

def Flag (k : Kind) (X B : Int) (s : State) : Prop :=
  k = .plain ∨ Western.Live k.table X B s

private theorem outside_far {X B : Int} {p : Point} (h : p.1 ≤ X-5) :
    inside (localPt X B p) = false := by
  apply decide_eq_false
  simp only [localPt,weight];omega

private theorem outside_top {X B : Int} {p : Point} {d : Direction} {T : Western.Table}
    (hx : p.1 < X) (ho : inside (localPt X B p) = false) :
    T.permit (localPt X B p) d = T.top := by
  have h₀ : (localPt X B p).1 ≠ 0 := by simp [localPt];omega
  have h₂ : localPt X B p ≠ (0,2) := by intro hh; exact h₀ (congrArg Prod.fst hh)
  have h₄ : localPt X B p ≠ (0,4) := by intro hh; exact h₀ (congrArg Prod.fst hh)
  simp [Western.Table.permit,ho,h₂,h₄]

theorem OpenCut.start {s : State} {X B : Int} {N : Nat} (h : OpenCut s X B N) :
    Flag .top X B (run s 0) := by
  right
  have hx : (run s 0).pos.1 ≤ X-5 := by rw [run_zero];have := h.west;omega
  obtain ⟨m,hm,ht,hl⟩ :=
    admissible_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) (Nat.zero_le _))
  refine ⟨m,hm,ht,?_⟩
  rw [local_far hx] at hl
  rw [outside_top (by omega) (outside_far hx)]
  exact hl

theorem OpenCut.arrive {s : State} {X B : Int} {t N : Nat} (h : OpenCut s X B N)
    (ht : t ≤ N) (hx : (run s t).pos.1=X-1) (hd : (run s t).dir=.west) :
    Flag (arrival (weight (run s t).pos-B)) X B (run s t) := by
  right
  have he (y : Int) : (arrival y).table = Western.select y := by
    unfold arrival Western.select
    split <;> first | rfl | split <;> rfl
  rw [he]
  exact Western.first (h.axis.trans (axisParity_run s t).symm)
    (h.guard t ht (by omega)).1
    (admissible_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) ht)) hx hd

theorem OpenCut.project {s : State} {X B : Int} {t N d : Nat} (h : OpenCut s X B N)
    (ht : t ≤ N) (hd : 0 < d) (hx : (run s t).pos.1=X) (hw : (run s t).dir=.west) :
    Flag (dropped d (weight (run s t).pos-B)) (X+d) B (run s t) := by
  have h' := h.later (show X ≤ X+(d:Int) by omega)
  rw [dropped]
  split
  next he => exact h'.arrive ht (by omega) hw
  split
  next he =>
    right
    obtain ⟨m,hm,ht',hl⟩ :=
      admissible_local h'.west h'.fresh h'.axis (h'.guard.weaken (Int.le_refl _) ht)
    have ho : inside (localPt (X+d) B (run s t).pos) = false := by
      apply decide_eq_false
      unfold weight at he
      simp only [localPt];omega
    refine ⟨m,hm,ht',?_⟩
    rw [outside_top (by omega) ho]
    exact outer_permits ho hl
  exact Or.inl rfl

theorem Flag.advance {s : State} {X B : Int} {t N : Nat} {k : Kind}
    (hf : Flag k X B (run s t)) (ctx : OpenCut s X B N)
    (ht : t+1 ≤ N) (hx : (run s t).pos.1<X) :
    Flag k X B (run s (t+1)) := by
  rcases hf with h|h
  · exact Or.inl h
  right
  by_cases hp : X-5 ≤ (run s t).pos.1 ∧ X-5 ≤ (run s (t+1)).pos.1
  · exact h.next k.good (ctx.axis.trans (axisParity_run s t).symm) hx
      (ctx.guard t (by omega) hp.1).1 (ctx.guard (t+1) ht hp.2).1
  have hstep : (run s (t+1)).pos.1 ≤ (run s t).pos.1+1 ∧
      (run s t).pos.1 ≤ (run s (t+1)).pos.1+1 := by
    have he : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [he]; cases (run s (t+1)).dir <;> simp only [move] <;> omega
  obtain ⟨m,hm,htri,hl⟩ := h
  have h₀ := outside_far (B:=B) (show (run s t).pos.1 ≤ X-5 by omega)
  have h₁ := outside_far (B:=B) (show (run s (t+1)).pos.1 ≤ X-5 by omega)
  refine ⟨m,hm,Western.triangle_outside htri h₀,?_⟩
  rw [outside_top hx h₀] at hl
  rw [outside_top (by omega) h₁]
  exact hl

theorem Flag.exit {s : State} {X B : Int} {t N b : Nat} {k : Kind}
    (hf : Flag k X B (run s t)) (ctx : OpenCut s X B N) (ht : t ≤ N)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=X)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape X B (run s t).board b) :
    licensed k b (weight (run s t).pos-B).toNat = true := by
  unfold licensed
  by_cases hk : k = .plain
  · rw [ite_eq_left hk]
    exact ctx.gate ht he hp hh hm
  rw [ite_eq_right hk]
  obtain ⟨m,hb,ht',hl⟩ := hf.resolve_left hk
  let e := (weight (run s t).pos-B).toNat
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  have hw : weight (run s t).pos = B+e := by dsimp [e];omega
  have hp' : localPt X B (run s t).pos = (0,(e:Int)) := by
    unfold weight at hw
    simp only [localPt,Prod.mk.injEq]
    omega
  rw [he,hp'] at hl
  have hsig : fingerprint (eastSum b) = fingerprint (fun j => target e j - rear m j) := by
    have h := fun {j : Nat} (hj : j≤4) => local_eastSum_mod ctx.west ctx.fresh ctx.axis
      (ctx.guard.weaken (Int.le_refl _) ht) he hp hw hm ht' hj
    simp only [fingerprint,h (by decide : 1≤4),h (by decide : 2≤4),
      h (by decide : 3≤4),h (by decide : 4≤4)]
  rw [hsig]
  exact Western.exit_legal k.good hb (by omega) (by omega) hl

#print axioms Flag.exit
#print axioms Flag.advance
#print axioms OpenCut.project

end LangtonsAnt.Twelve.Energy

