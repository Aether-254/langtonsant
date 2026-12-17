import ActiveThreshold

/-!
# A pair of threshold hits forces the next read to be black

A third white read alone (without a third threshold hit) would
already force the forbidden return to the first site.
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem follows (h : Minimal J) (ht : Translates s 0)
    (ha : Cap (step s) J) (hb : Cap (step (step s)) J) :
    (step (step (step s))).board (step (step (step s))).pos=true := by
  cases hc : (step (step (step s))).board (step (step (step s))).pos with
  | true => rfl
  | false => exact False.elim (no_third_white h ht ha hb hc)

def WWB (s : State) := Light s ∧ Light (step s) ∧
  (step (step s)).board (step (step s)).pos=true

theorem word (h : Minimal J) (ht : Translates s 0)
    (ha : Cap (step s) J) (hb : Cap (step (step s)) J) :
    WWB (step s) :=
  ⟨pale h (Threshold.next_phase ht) ha,pale h (Threshold.next_phase (Threshold.next_phase ht)) hb,
    follows h ht ha hb⟩

end LangtonsAnt.Bilateral.Active.Spiral

/-!
# Four consecutive WWB blocks close geometrically

Track only the heading and the net position of each three-step
block. There is no assumption that the board repeats.
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def route (p : Point) (d : Direction) :=
  move (move (move p d.right) d.right.right) d.right

theorem left_turn (hb : s.board s.pos=true) :
    (step s).pos=move s.pos s.dir.left ∧ (step s).dir=s.dir.left := by
  simp [step,turn,hb]

theorem shift (h : WWB s) :
    (run s 3).pos=route s.pos s.dir ∧ (run s 3).dir=s.dir.right := by
  obtain ⟨ha,hb,hc⟩ := h
  change (step (step (step s))).pos=route s.pos s.dir ∧ (step (step (step s))).dir=s.dir.right
  rw [(left_turn hc).1,(left_turn hc).2,
    (turn_right hb).1,(turn_right hb).2,(turn_right ha).1,(turn_right ha).2]
  cases s.dir <;> constructor <;> rfl

theorem cycle (p : Point) (d : Direction) :
    route (route (route (route p d) d.right) d.right.right) d.right.right.right=p := by
  cases d <;> apply Prod.ext <;> simp [route,move,Direction.right] <;> omega

theorem returns (ha : WWB s) (hb : WWB (run s 3))
    (hc : WWB (run s 6)) (hd : WWB (run s 9)) : Scanned (step s) s.pos := by
  refine ⟨11,?_⟩
  change (run (run (run (run s 3) 3) 3) 3).pos=s.pos
  change WWB (run (run s 3) 3) at hc
  change WWB (run (run (run s 3) 3) 3) at hd
  rw [(shift hd).1,(shift hc).1,(shift hc).2,
    (shift hb).1,(shift hb).2,(shift ha).1,(shift ha).2]
  exact cycle _ _

end LangtonsAnt.Bilateral.Active.Spiral

/-!
# Four pairs on the actual translating suffix are impossible
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

def Duo (s : State) (J b : Nat) := low s J b ∧ low s J (b+1)

theorem words (h : Minimal J) (ht : Translates s 0)
    (he : Duo s J (i+1)) : WWB (run s (i+1)) :=
  word h (run_translates ht i) he.1 he.2

theorem ahead (hg : HighwayFrom s 0 P v) (he : Duo s J i) : Duo s J (i+P) := by
  refine ⟨Threshold.raise hg he.1,?_⟩
  rw [show i+P+1=i+1+P by omega]
  exact Threshold.raise hg he.2

theorem four (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) (h₁ : Duo s J (b+3)) (h₂ : Duo s J (b+6))
    (h₃ : Duo s J (b+9)) : False := by
  have ht : Translates s 0 := ⟨P,v,hp,hg.drift_ne_zero hp,hg⟩
  have hw (j : Nat) (hj : 0<j) (ha : Duo s J j) : WWB (run s j) := by
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    exact words h ht ha
  have ha := hw _ (by omega : 0<b+P) (ahead hg h₀)
  have hb := hw _ (by omega : 0<b+3+P) (ahead hg h₁)
  have hc := hw _ (by omega : 0<b+6+P) (ahead hg h₂)
  have hd := hw _ (by omega : 0<b+9+P) (ahead hg h₃)
  rw [show b+3+P=b+P+3 by omega,run_add s (b+P)] at hb
  rw [show b+6+P=b+P+6 by omega,run_add s (b+P)] at hc
  rw [show b+9+P=b+P+9 by omega,run_add s (b+P)] at hd
  have hh := dark h (run_translates ht (b+P)) (ahead hg h₀).2 (returns ha hb hc hd)
  exact Bool.noConfusion (hh.symm.trans ha.1)

end LangtonsAnt.Bilateral.Active.Spiral

/-!
# Equality in the block prices pushes the two hits to the front
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem pair (he : Sampled (low s J) b 2 es) (hl : 2≤es.length) : Duo s J b := by
  have hx (j : Nat) (hj : j=b ∨ j=b+1) : low s J j := by
    by_cases hm : j ∈ es
    · exact (he.2 _ hm).2.2
    let a := if j=b then b+1 else b
    have hs : es ⊆ [a] := by
      intro i hi
      obtain ⟨ha,hb,_⟩ := he.2 i hi
      have hn : i≠j := fun h => hm (h ▸ hi)
      apply List.mem_singleton.mpr
      unfold a
      split <;> omega
    have ht := he.1.length_le_of_subset hs
    rw [List.length_cons,List.length_nil] at ht
    omega
  exact ⟨hx b (Or.inl rfl),hx (b+1) (Or.inr rfl)⟩

theorem before (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b 3 es) (hl : 2≤es.length)
    (hn : Duo s J (b+3)) : Duo s J b := by
  apply pair (es:=es) _ hl
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨ha,hb,hx⟩ := he.2 _ hi
  refine ⟨ha,?_,hx⟩
  have hf : i≠b+2 := by
    rintro rfl
    exact triple h hg hp hx hn.1 hn.2
  omega

end LangtonsAnt.Bilateral.Active.Spiral

/-!
# Seven hits per eleven positions on every translating suffix
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem eleven (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b 11 es) : es.length≤7 := by
  obtain ⟨xs,rs,hx,hr,h₀⟩ := split_sample he (by omega : 3≤11)
  obtain ⟨ys,ts,hy,ht,h₁⟩ := split_sample hr (by omega : 3≤8)
  obtain ⟨zs,ws,hz,hw,h₂⟩ := split_sample ht (by omega : 3≤5)
  have ha := Threshold.short h hg hp hx
  have hb := Threshold.short h hg hp hy
  have hc := Threshold.short h hg hp hz
  have hd : ws.length≤2 := hw.size
  apply Nat.le_of_not_gt
  intro hn
  have h₃ := pair hw (by omega)
  have h₄ := before h hg hp hz (by omega) h₃
  have h₅ := before h hg hp hy (by omega) h₄
  have h₆ := before h hg hp hx (by omega) h₅
  exact four h hg hp h₆ h₅ h₄ h₃

theorem suffix_bound (h : Minimal J) (ht : Translates s t) (hb : t≤b)
    (he : Sampled (low s J) b 11 es) : es.length≤7 := by
  obtain ⟨P,v,hp,_,hg⟩ := ht
  have hu : ∀ j, j<11 → low s J (b+j) → low (run s b) J j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hl⟩ := Density.rebase he hu
  rw [← hl]
  exact eleven h (suffix hg hb) hp hy

end LangtonsAnt.Bilateral.Active.Spiral

/-!
# A uniform bound at the first positive cap and its additive endpoint
-/
namespace LangtonsAnt.Bilateral.Active.Spiral
open Trim Debit Focus Compact Onset Onset.Cost
open Average hiding step
open Roster Surplus Labels Window Uniform Optimum Growth Threshold

variable {s : State} {v p : Point} {es : List Nat}
  {k i j b n m t q z P R Q J K : Nat}

theorem align (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b (11*m) es) : es.length≤7*m := by
  induction m generalizing b es with
  | zero =>
    have hh := he.size
    omega
  | succ m ih =>
    rw [Nat.mul_succ] at he ⊢
    obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (by omega : 11≤11*m+11)
    have hs := eleven h hg hp hy
    rw [Nat.add_sub_cancel] at hz
    have hx := ih hz
    omega

theorem price (h : Minimal J) : Rate (All J) 7 11 := by
  apply Average.sufficient
  intro s _ P v hp hg es he
  obtain ⟨xs,hx,hl⟩ := repeat_sample hg he 11
  rw [← hl]
  exact align h hg hp hx

theorem additive (h : Minimal J) : Affine (All J) 7 11 := by
  obtain ⟨z,P,g⟩ := exists_best J
  exact (finite_price g (Threshold.interior h g).1 7 11).mpr
    ((g.iff_rate _ _).mp (price h))

end LangtonsAnt.Bilateral.Active.Spiral
