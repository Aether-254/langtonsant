import WesternEpisode

/-!
# A width-parametric gate across a western episode

The leading height class determines which row signatures can launch.
No history, entry time, or left-hand bits occur in the executable test;
the right-hand mask uses stride W+1 for a strip of span W.
-/
namespace LangtonsAnt.Twelve.Western
open RimMask BoardTrace

def wideSum (W b j : Nat) : Int :=
  alt (W+1) (fun h => if j ≤ h then b.testBit ((W+1)*(h-j)+h) else false)

def canLaunch (W b : Nat) (h : Int) (e : Nat) : Bool :=
  ((select h).legal e).testBit (fingerprint (wideSum W b))

private theorem line_arrival {s : State} {n W : Nat} {Y B : Int}
    (hb : ∀ i : Nat, i ≤ W → s.board (line true Y B i) = false)
    (hp : ∀ i, i < n → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (hc : 2*Y < (middle s).2) (he : (run s n).dir = .east)
    (ha : weight (run s n).pos % 2 = B%2) :
    alt (W+1) (fun i => (run s n).board (line true Y B i)) % 4 =
      if (run s n).pos.2 < Y then 2 else if (run s n).pos.2 = Y then 1 else 0 := by
  have h := stripe_local_run true Y s n (line_nodup true Y B (W+1))
    (fun i hi hx => line_mem (W:=W) hx (by have := hp i hi; omega))
  rw [stripe_line (fun i hi => hb i (by omega))] at h
  have h₀ := ray_fold true Y s
  change fold4 (ray true Y s) = clip (middle s).2 Y at h₀
  unfold fold4 clip remainder at h₀
  have hr : ray true Y (run s n) =
      -(if B%2=0 then 1 else -1) *
        (stair Y (run s n).pos.2 + 2 * delta Y (run s n).pos.2) := by
    have hs : checkerSign (run s n).pos = (if B%2=0 then 1 else -1) := by
      unfold checkerSign
      unfold weight at ha
      simp [ha]
    simp only [ray,headPotY,headPot,he,rotateDir,Direction.right,
      checkerSign_rotatePoint_east,hs,↓reduceIte]
    rfl
  rw [hr] at h
  unfold delta stair at h
  split at h <;> (repeat' first | omega | split at h | split)

private theorem alt_split {n j : Nat} {f r a : Nat → Bool} (hj : j ≤ n)
    (hr : ∀ i, i < j → f i = r i)
    (ha : ∀ i, j ≤ i → i < n → f i = a i) :
    alt n f = alt j r + alt n (fun i => if j ≤ i then a i else false) := by
  have suc (n : Nat) (g : Nat → Bool) : alt (n+1) g = alt n g + charge n (g n) := by
    simp [alt,List.range_succ]
  have aux (k : Nat) (hk : j ≤ k) (hu : k ≤ n) :
      alt k f = alt j r + alt k (fun i => if j ≤ i then a i else false) := by
    suffices hbase : alt j f = alt j r + alt j (fun i => if j ≤ i then a i else false) by
      induction k with
      | zero => simp [show j=0 by omega,alt]
      | succ k ih =>
        by_cases he : j=k+1
        · rw [←he]; exact hbase
        have hj' : j ≤ k := by omega
        rw [suc,suc k (fun i => if j ≤ i then a i else false),ih hj' (by omega),ha k hj' (by omega)]
        simp [hj',Int.add_assoc]
    ·
      have e₁ : alt j f = alt j r := by
        unfold alt
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        rw [hr i (List.mem_range.mp hi)]
      have e₂ : alt j (fun i => if j ≤ i then a i else false) = 0 := by
        suffices h : ∀ l ≤ j, alt l (fun i => if j ≤ i then a i else false) = 0 from
          h _ (by omega)
        intro l hl
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [suc,ih (by omega)]
          simp [show ¬j≤l by omega,charge]
      rw [e₁,e₂,Int.add_zero]
  exact aux n hj (Nat.le_refl _)

theorem wideSum_mod {X B : Int} {s : State} {t b m e j W : Nat}
    (hwid : 3≤W)
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : ∀ i, i ≤ t →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (he : (run s t).dir = .east) (hp : (run s t).pos.1 = X)
    (hh : weight (run s t).pos = B+e)
    (hm : Subband.Mask (W+1) X B (run s t).board b)
    (ht : Triangle X B (run s t).board m) (hj : j ≤ 4) :
    wideSum W b j % 4 = (target e j - rear m j) % 4 := by
  let Y := B-X+j
  have hc : 2*Y < (middle s).2 := by
    have h := (hs 0 (by omega)).1
    rw [run_zero] at h
    unfold weight at h
    dsimp [Y]
    cases hd : s.dir <;> simp [middle,move,hd] <;> omega
  have hpar : weight (run s t).pos % 2 = B%2 := by
    rw [←axisParity_run s t] at ha
    unfold axisParity at ha
    simp only [he,Direction.horizontal,↓reduceIte] at ha
    omega
  have w (i : Nat) : weight (line true Y B i) = B+i := by simp [line,weight] <;> omega
  have h := line_arrival (W:=W) (Y:=Y) (B:=B)
    (fun i _ => hw _ (by simp [line,Y];omega)) (fun i hi => hs i (by omega)) hc he hpar
  have hsplit : alt (W+1) (fun i => (run s t).board (line true Y B i)) =
      rear m j + wideSum W b j := by
    unfold rear wideSum
    refine alt_split (by omega) ?_ ?_
    · intro i hi
      have hloc : localPt X B (line true Y B i) = ((i:Int)-j,(j:Int)) := by
        simp [localPt,line,Y];omega
      rw [ht _ (by
        rw [hloc]
        apply decide_eq_true
        simp only [weight]
        omega),hloc]
    · intro i hi hu
      have he' : (line true Y B i).1-X = (i-j:Nat) := by simp [line,Y];omega
      rw [hm _ (by omega) (by rw [w];omega) (by rw [w];omega),w,he']
      simp [show B+(i:Int)-B=i by omega]
  rw [hsplit] at h
  unfold target
  unfold weight at hh
  dsimp [Y] at h
  split at h <;> (repeat' first | omega | split at h | split)


/-- Successive crossings of the same cut force the stronger episode
signature. The supplied mask may come from the earlier checkpoint,
provided the caller has retained its tape on the west side. -/
theorem canLaunch_sound {s : State} {X B : Int} {W b t u e : Nat}
    (hW : 3≤W)
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2=axisParity s) (hs : ∀ i, i ≤ u →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (ht : t<u) (hp : (run s t).pos.1=X-1) (hd : (run s t).dir=.west)
    (hwalk : ∀ i, t≤i → i<u → (run s i).pos.1<X)
    (hc : (run s u).pos.1=X) (he : (run s u).dir=.east)
    (hh : weight (run s u).pos=B+e)
    (hm : Subband.Mask (W+1) X B (run s u).board b) :
    2≤e ∧ e%2=0 ∧ canLaunch W b (weight (run s t).pos-B) e = true := by
  obtain ⟨hle,hpar,m,hm',hl⟩ := return_mask hx hw ha (fun i hi => (hs i hi).1)
    ht hp hd hwalk hc he hh
  refine ⟨hle,hpar,?_⟩
  have h := fun {j : Nat} (hj : j≤4) => wideSum_mod hW hx hw ha hs he hc hh hm hm' hj
  have hsig : fingerprint (wideSum W b) =
      fingerprint (fun j => target e j - rear m j) := by
    simp only [fingerprint,h (by decide : 1≤4),h (by decide : 2≤4),
      h (by decide : 3≤4),h (by decide : 4≤4)]
  rwa [canLaunch,hsig]

example (b : Nat) : wideSum 12 b = eastSum b := rfl

#print axioms wideSum_mod
#print axioms canLaunch_sound

end LangtonsAnt.Twelve.Western
