import TwelveGate

/-!
# The span-twelve gate only needs a local guard

The four row ledgers can forget arbitrary excursions strictly west of
X-5. Every crossing of that boundary occurs above all four observed
rows; the ray potential is therefore 2 modulo 4 on either side of the
excursion. The triangle's exterior state likewise stays unchanged.
-/
namespace LangtonsAnt.Twelve
open BoardTrace RimMask

def Guard (s : State) (X B : Int) (n : Nat) : Prop :=
  ∀ i, i≤n → X-5 ≤ (run s i).pos.1 →
    B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12

theorem Guard.weaken {s : State} {X Y B : Int} {m n : Nat}
    (h : Guard s X B n) (hX : X ≤ Y) (hm : m ≤ n) : Guard s Y B m :=
  fun i hi hx => h i (by omega) (by omega)

private theorem x_step (s : State) :
    (step s).pos.1 ≤ s.pos.1+1 ∧ s.pos.1 ≤ (step s).pos.1+1 := by
  change (move s.pos (step s).dir).1 ≤ _ ∧ _ ≤ (move s.pos (step s).dir).1+1
  cases (step s).dir <;> simp [move] <;> omega

private theorem local_far {s : State} {X B : Int} (h : s.pos.1 ≤ X-5) :
    permits (localPt X B s.pos) s.dir = extMasks := by
  have ho : inside (localPt X B s.pos) = false := by
    apply decide_eq_false
    simp only [localPt,weight];omega
  have he : (localPt X B s.pos).1 ≠ 0 := by simp [localPt];omega
  have h₂ : localPt X B s.pos ≠ (0,2) := by intro hh; exact he (congrArg Prod.fst hh)
  have h₄ : localPt X B s.pos ≠ (0,4) := by intro hh; exact he (congrArg Prod.fst hh)
  simp [permits,ho,h₂,h₄]

private theorem admissible_local {X B : Int} {s : State} {n : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : Guard s X B n) :
    Admissible X B (run s n) := by
  induction n with
  | zero =>
    rw [run_zero]
    refine ⟨0,by decide,?_,?_⟩
    · intro p hp
      have ht := of_decide_eq_true hp
      simp only [localPt,weight] at ht
      rw [hw _ (by omega)]
      simp
    · rw [local_far (by omega)]
      decide +kernel
  | succ n ih =>
    have prev := ih (hs.weaken (Int.le_refl _) (by omega))
    by_cases he : X-5 ≤ (run s n).pos.1 ∧ X-5 ≤ (run s (n+1)).pos.1
    · exact admissible_step (ha.trans (axisParity_run s n).symm)
        (hs n (by omega) he.1).1 (hs (n+1) (by omega) he.2).1 prev
    have hh := x_step (run s n)
    rw [←run_succ] at hh
    obtain ⟨m,hm,ht,hp⟩ := prev
    rw [local_far (by omega)] at hp
    refine ⟨m,hm,?_,by rw [local_far (by omega)];exact hp⟩
    intro p hi
    have hh' := of_decide_eq_true hi
    simp only [localPt,weight] at hh'
    have hne : p ≠ (run s n).pos := by intro hr;subst p;omega
    exact (flip_other _ hne).trans (ht _ hi)

private def clipped (X Y : Int) (s : State) : Int :=
  if s.pos.1 < X-5 then 2 else ray true Y s

private theorem clipped_west {X Y B : Int} {s : State} (hx : s.pos.1 ≤ X-5)
    (hy : Y ≤ B-X+4) (hb : X-5 ≤ s.pos.1 → B ≤ weight s.pos) :
    clipped X Y s % 4 = 2 := by
  unfold clipped
  split
  · rfl
  have hw := hb (by omega)
  unfold weight at hw
  have h : 2*Y < (middle s).2 := by
    cases hd : s.dir <;> simp [middle,move,hd] <;> omega
  have hf := ray_fold true Y s
  change fold4 (ray true Y s) = clip (middle s).2 Y at hf
  unfold fold4 clip remainder at hf
  omega

private theorem clipped_run {X Y B : Int} {s : State} {n : Nat}
    (hx : s.pos.1 < X-4) (hy : Y ≤ B-X+4) (hs : Guard s X B n) :
    (clipped X Y (run s n) - 2 +
      stripe true Y s.board (run s n).board ((List.range 13).map (line true Y B))) % 4 = 0 := by
  induction n with
  | zero =>
    rw [run_zero]
    have hz : ∀ xs, stripe true Y s.board s.board xs = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p xs ih =>
        change dye true Y s.board s.board p + stripe true Y s.board s.board xs = 0
        simp [ih,dye,change]
    rw [hz]
    have hc := clipped_west (s:=s) (by omega) hy (fun h => (hs 0 (by omega) h).1)
    omega
  | succ n ih =>
    have prev := ih (hs.weaken (Int.le_refl _) (by omega))
    rw [show (run s (n+1)).board = flip (run s n).board (run s n).pos by rfl]
    by_cases he : X-5 ≤ (run s n).pos.1 ∧ X-5 ≤ (run s (n+1)).pos.1
    · simp only [clipped,Int.not_lt.mpr he.1,Int.not_lt.mpr he.2,↓reduceIte] at prev ⊢
      have h := ray_step true Y (run s n)
      rw [←run_succ] at h
      by_cases hp : (run s n).pos ∈ (List.range 13).map (line true Y B)
      · rw [stripe_flip _ _ _ _ _ (line_nodup _ _ _ _) hp]
        omega
      have hn : coord true (run s n).pos ≠ Y := by
        intro hy'
        exact hp (line_mem (W:=12) hy' (by have := hs n (by omega) he.1;omega))
      rw [stripe_unaffected _ _ _ _ hp]
      simp only [delta,hn,↓reduceIte,Int.mul_zero] at h
      omega
    have hh := x_step (run s n)
    rw [←run_succ] at hh
    have hc := clipped_west (s:=run s n) (by omega) hy (fun h => (hs n (by omega) h).1)
    have hc' := clipped_west (s:=run s (n+1)) (by omega) hy (fun h => (hs _ (by omega) h).1)
    have hn : (run s n).pos ∉ (List.range 13).map (line true Y B) := by
      intro hp
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
      have := congrArg Prod.fst hj
      simp [line] at this
      omega
    rw [stripe_unaffected _ _ _ _ hn]
    omega

private theorem local_line_arrival {s : State} {n : Nat} {X Y B : Int}
    (hb : ∀ i : Nat, i ≤ 12 → s.board (line true Y B i) = false)
    (hx : s.pos.1 < X-4) (hy : Y ≤ B-X+4) (hs : Guard s X B n)
    (he : (run s n).dir = .east) (hp : (run s n).pos.1 = X)
    (ha : weight (run s n).pos % 2 = B%2) :
    alt 13 (fun i => (run s n).board (line true Y B i)) % 4 =
      if (run s n).pos.2 < Y then 2 else if (run s n).pos.2 = Y then 1 else 0 := by
  have h := clipped_run hx hy hs
  rw [stripe_line (fun i hi => hb i (by omega)),clipped,ite_eq_right (by omega)] at h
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

private theorem local_alt_split {n j : Nat} {f r a : Nat → Bool} (hj : j ≤ n)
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

private theorem local_eastSum_mod {X B : Int} {s : State} {t b m e j : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : Guard s X B t)
    (he : (run s t).dir = .east) (hp : (run s t).pos.1 = X)
    (hh : weight (run s t).pos = B+e)
    (hm : Subband.Mask 13 X B (run s t).board b)
    (ht : Triangle X B (run s t).board m) (hj : j ≤ 4) :
    eastSum b j % 4 = (target e j - rear m j) % 4 := by
  let Y := B-X+j
  have hpar : weight (run s t).pos % 2 = B%2 := by
    rw [←axisParity_run s t] at ha
    unfold axisParity at ha
    simp only [he,Direction.horizontal,↓reduceIte] at ha
    omega
  have w (i : Nat) : weight (line true Y B i) = B+i := by simp [line,weight] <;> omega
  have h := local_line_arrival (Y:=Y) (B:=B)
    (fun i _ => hw _ (by simp [line,Y];omega)) hx (by dsimp [Y];omega) hs he hp hpar
  have hsplit : alt 13 (fun i => (run s t).board (line true Y B i)) =
      rear m j + eastSum b j := by
    unfold rear eastSum
    refine local_alt_split (by omega) ?_ ?_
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

theorem gate_local {s : State} {X B : Int} {t b h : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : Guard s X B t)
    (he : (run s t).dir = .east) (hp : (run s t).pos.1 = X)
    (hh : weight (run s t).pos = B+h) (hl : 2 ≤ h)
    (hm : Subband.Mask 13 X B (run s t).board b) : gate b h = true := by
  obtain ⟨m,hbound,ht,hpermit⟩ := admissible_local hx hw ha
    hs
  have hp' : localPt X B (run s t).pos = (0,(h:Int)) := by
    unfold weight at hh
    simp only [localPt,Prod.mk.injEq]
    omega
  rw [he,hp'] at hpermit
  have hsig : fingerprint (eastSum b) = fingerprint (fun j => target h j - rear m j) := by
    have e := fun {j : Nat} (hj : j≤4) => local_eastSum_mod hx hw ha hs he hp hh hm ht hj
    simp only [fingerprint,e (by decide : 1≤4),e (by decide : 2≤4),
      e (by decide : 3≤4),e (by decide : 4≤4)]
  unfold gate
  rw [hsig]
  by_cases h₂ : h=2
  · subst h; exact verification verifiedTwo hbound hpermit
  by_cases h₄ : h=4
  · subst h; exact verification verifiedFour hbound hpermit
  have hg : 4 < h := by
    rw [←axisParity_run s t] at ha
    unfold axisParity at ha
    simp only [he,Direction.horizontal,↓reduceIte,hh] at ha
    omega
  have hExt : extMasks.testBit m = true :=
    outer_permits (p:=(0,(h:Int))) (d:=.east) (by simp [inside]) hpermit
  have h₆ := verification verifiedHigh hbound hExt
  have te : ∀ j, j≤4 → target h j = target 6 j := by
    intro j hj
    simp [target,show ¬h<j by omega,show h≠j by omega,show ¬6<j by omega,show 6≠j by omega]
  rw [show legal h = legal 6 by simp [legal,h₂,h₄]]
  simpa only [fingerprint,te 1 (by decide),te 2 (by decide),te 3 (by decide),
    te 4 (by decide)] using h₆

#print axioms gate_local

end LangtonsAnt.Twelve

