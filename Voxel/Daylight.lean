import Std

namespace Voxel.Daylight

def luantiTime (worldTime : Nat) : Nat := (worldTime%60000)*2/5

def ratio (time : Nat) : Nat :=
  let phase := time % 24000
  let distance := min phase (24000 - phase)
  let dawn := min 2400 (distance - 4200)
  175 + 825 * dawn / 2400

theorem time_range (t : Nat) : luantiTime t < 24000 := by
  unfold luantiTime
  have := Nat.mod_lt t (by decide : 0 < 60000)
  omega

theorem ratio_range (t : Nat) : 175 ≤ ratio t ∧ ratio t ≤ 1000 := by
  dsimp only [ratio]
  have := Nat.min_le_left 2400 (min (t % 24000) (24000 - t % 24000) - 4200)
  omega

theorem daily (t : Nat) : luantiTime (t + 60000) = luantiTime t := by simp [luantiTime]

def clockText (time : Nat) : String :=
  let mins := luantiTime time * 60 / 1000
  let pad := fun (n : Nat) => (if n < 10 then "0" else "") ++ toString n
  pad (mins/60) ++ ":" ++ pad (mins%60)

def skySubtraction (worldTime : Nat) : Nat :=
  (1000 - ratio (luantiTime worldTime)) * 11 / 825

def effective (sky emitted subtraction : Nat) : Nat := min 15 (max (sky-subtraction) emitted)

theorem effective_bounded (sky emitted subtraction : Nat) : effective sky emitted subtraction ≤ 15 :=
  Nat.min_le_left _ _

theorem emitted_independent_of_sky (sky emitted subtraction : Nat) (h : sky-subtraction ≤ emitted) :
    effective sky emitted subtraction = min 15 emitted := by simp [effective, Nat.max_eq_right h]

def brightness (level : Nat) : Float :=
  let x := (min 15 level).toFloat/15
  0.05+0.95*x/(4-3*x)

def exposure (t : Nat) (sky torch : Float) : Float :=
  brightness (effective (sky*15+0.5).toUInt32.toNat (torch*14+0.5).toUInt32.toNat (skySubtraction t))

structure Tint where
  r : Float
  g : Float
  b : Float

private def blend (a b : Tint) (t : Float) : Tint :=
  ⟨a.r+(b.r-a.r)*t,a.g+(b.g-a.g)*t,a.b+(b.b-a.b)*t⟩

structure Light where
  ambient : Tint
  horizon : Tint
  zenith : Tint
  starStrength : Float
  sunX : Float
  sunY : Float

def sample (t : Nat) : Light :=
  let raw := luantiTime t
  let level := (ratio raw).toFloat/1000
  let day := (level-0.175)/0.825
  let warm := 1 - (2*day-1).abs
  let sky := blend (blend ⟨0.054,0.076,0.124⟩ ⟨0.61,0.76,0.91⟩ day) ⟨0.95,0.51,0.32⟩ warm
  let top := blend (blend ⟨0.012,0.022,0.059⟩ ⟨0.35,0.61,0.92⟩ day) ⟨0.29,0.32,0.52⟩ warm
  let col := blend (blend ⟨0.19,0.23,0.36⟩ ⟨1,1,1⟩ day) ⟨0.68,0.54,0.48⟩ warm
  let phase := (raw.toFloat/24000)*6.283185307179586 - 1.5707963267948966
  ⟨col,sky,top,max 0 (1-2.8*day),phase.cos,phase.sin⟩

def cave (light : Light) (sky : Float) : Light :=
  let t := max 0 (min 1 sky)
  let dark : Tint := ⟨0.012,0.011,0.016⟩
  {light with horizon := blend dark light.horizon t, zenith := blend dark light.zenith t,
              starStrength := light.starStrength*t}

def nether : Light := ⟨⟨1,0.82,0.72⟩,⟨0.20,0.035,0.035⟩,⟨0.20,0.035,0.035⟩,0,0,0⟩

end Voxel.Daylight
