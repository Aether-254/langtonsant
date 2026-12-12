import StripFiveCuts

/-!
# Three-row barrier for the five-column strip

Three monochromatic rows with the first entered through column 1 or 3
cannot be crossed. The ant may return below them and re-enter at any
allowed column, even if the exterior is completely arbitrary.
-/

namespace LangtonsAnt.StripFive.Barrier

inductive Level where
  | waiting
  | first (up : Bool) (x : Slot)
  | second (up : Bool) (x : Slot)
  | third (up : Bool) (x : Slot)

def Level.low : Level → Place
  | .waiting => .below
  | .first d x => .here d x
  | _ => .above

def Level.mid : Level → Place
  | .second d x => .here d x
  | .third _ _ => .above
  | _ => .below

def Level.high : Level → Place
  | .third d x => .here d x
  | _ => .below

def clear : Nat → Row → Row → Row → Level → Bool
  | 0,_,_,_,_ => false
  | n+1,a,b,c,.waiting =>
      (ports true).all fun x => clear n a b c (.first true x)
  | n+1,a,b,c,.first d x =>
      match a.hop d x with
      | none => true
      | some z => clear n z.row b c (if z.up then .second true z.col else .waiting)
  | n+1,a,b,c,.second d x =>
      match b.hop d x with
      | none => true
      | some z => clear n a z.row c (if z.up then .third true z.col else .first false z.col)
  | n+1,a,b,c,.third d x =>
      match c.hop d x with
      | none => true
      | some z => !z.up && clear n a b z.row (.second false z.col)

def solid (p : Bool) : Row := ⟨p,p,p,p,p⟩

theorem sealed : ∀ p : Bool, clear 19 (solid p) (solid p) (solid p) .waiting = true := by
  decide +kernel

private theorem idle {p r l} (h : Pass p r .below [] l) : l=[] := by
  cases h
  rfl

theorem sound {k : Nat} {a b c : Row} {q : Level} {l m u t : List Slot}
    (hc : clear k a b c q = true)
    (ha : Pass true a q.low l m) (hb : Pass false b q.mid m u)
    (hd : Pass true c q.high u t) : t=[] := by
  induction k generalizing a b c q l m u t with
  | zero => contradiction
  | succ k ih =>
    cases q <;> simp only [Level.low,Level.mid,Level.high] at ha hb hd
    case waiting =>
      rw [clear,List.all_eq_true] at hc
      cases ha with
      | stop =>
        have he := idle hb
        subst u
        exact idle hd
      | enterUp hx hh => exact ih (hc _ hx) hh hb hd
    case first d x =>
      cases ha with
      | stop =>
        have he := idle hb
        subst u
        exact idle hd
      | exitUp he hu _ hh =>
        rw [clear,he] at hc
        simp only [hu,↓reduceIte] at hc
        cases hb with
        | enterUp _ hi => exact ih hc hh hi hd
      | exitDown he hu hh =>
        rw [clear,he] at hc
        simp only [hu,Bool.false_eq_true,↓reduceIte] at hc
        exact ih hc hh hb hd
    case second d x =>
      cases hb with
      | stop => exact idle hd
      | exitUp he hu _ hh =>
        rw [clear,he] at hc
        simp only [hu,↓reduceIte] at hc
        cases hd with
        | enterUp _ hi => exact ih hc ha hh hi
      | exitDown he hu hh =>
        rw [clear,he] at hc
        simp only [hu,Bool.false_eq_true,↓reduceIte] at hc
        cases ha with
        | enterDown _ hi => exact ih hc hi hh hd
    case third d x =>
      cases hd with
      | stop => rfl
      | exitUp he hu _ _ =>
        rw [clear,he] at hc
        simp [hu] at hc
      | exitDown he hu hh =>
        rw [clear,he] at hc
        simp only [hu,Bool.not_false,Bool.true_and] at hc
        cases hb with
        | enterDown _ hi => exact ih hc ha hi hh


variable {X Y : Int} {s : State} {n : Nat} {p : Bool}

theorem off_top (hy : s.pos.2<Y) (hw : word X Y s n=[]) :
    ∀ i, i≤n → (run s i).pos.2<Y := by
  induction n generalizing s with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    exact hy
  | succ n ih =>
    have hn : (step s).pos.2<Y := by
      by_cases h : (step s).pos.2<Y
      · exact h
      rw [word_cross (by unfold StripFour.cross; omega)] at hw
      contradiction
    rw [word_same (by unfold StripFour.cross; omega)] at hw
    intro i hi
    cases i with
    | zero => exact hy
    | succ i =>
      rw [Nat.add_comm i 1,run_add]
      exact ih hn hw i (by omega)

private theorem alternate (s : State) (X Y : Int) :
    phase X (Y+1) s = (!phase X Y s) := by
  apply Bool.eq_iff_iff.mpr
  simp [phase]
  omega

theorem three (hb : Band X s n) (hy : s.pos.2<Y) (ha : phase X Y s=true)
    (hw : ∀ x y, X≤x → x≤X+4 → Y≤y → y<Y+3 → s.board (x,y)=p) :
    ∀ i, i≤n → (run s i).pos.2<Y+3 := by
  have hrow (y : Int) (h₀ : Y≤y) (h₁ : y<Y+3) : Row.read X y s=solid p := by
    unfold Row.read solid
    congr 1 <;> exact hw _ y (by omega) (by omega) h₀ h₁
  have h₀ := passage (Y:=Y) hb (by omega)
  have h₁ := passage (Y:=Y+1) hb (by omega)
  have h₂ := passage (Y:=Y+1+1) hb (by omega)
  unfold Trace at h₀ h₁ h₂
  rw [ha,place_below hy,hrow Y (by omega) (by omega)] at h₀
  rw [alternate,ha,place_below (by omega),hrow _ (by omega) (by omega)] at h₁
  rw [alternate,alternate,ha,place_below (by omega),hrow _ (by omega) (by omega)] at h₂
  have he := sound (sealed p) h₀ h₁ h₂
  rw [show Y+1+1+1=Y+3 by omega] at he
  exact off_top (by omega) he

theorem four (hb : Band X s n) (hy : s.pos.2<Y)
    (hw : ∀ x y, X≤x → x≤X+4 → Y≤y → y<Y+4 → s.board (x,y)=p) :
    ∀ i, i≤n → (run s i).pos.2<Y+4 := by
  by_cases h : phase X Y s=true
  · intro i hi
    have := three hb hy h
      (fun x y h₀ h₁ h₂ h₃ => hw x y h₀ h₁ h₂ (by omega)) i hi
    omega
  rw [show Y+4=Y+1+3 by omega]
  apply three (p:=p) hb (by omega) (by simp [alternate,h])
  intro x y h₀ h₁ h₂ h₃
  exact hw x y h₀ h₁ (by omega) (by omega)

end LangtonsAnt.StripFive.Barrier
