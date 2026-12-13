namespace Voxel.FishingSound

private def fallback (splash : Bool) : ByteArray := Id.run do
  let rate : Nat := if splash then 11025 else 44100
  let samples := if splash then 3800 else 7900
  let mut out := ByteArray.emptyWithCapacity (2*samples)
  let mut rng : UInt32 := 32441
  let mut smooth := 0.0
  for i in [:samples] do
    let t := i.toFloat/rate.toFloat
    rng := 1664525*rng+1013904223
    let noise := (rng >>> 8).toNat.toFloat/8388608-1
    smooth := 0.65*smooth+0.35*noise
    let value := if splash then
      (min 1 (i.toFloat/36))*(-12*t).exp*(smooth+0.25*(6.28318*(125*t+180*t*t)).sin)
      else
      (min 1 (i.toFloat/65))*(-26*t).exp*((6.28318*(380*t-650*t*t)).sin+0.18*smooth)
    let s := (value*23500).round.toInt64.toUInt64
    out := (out.push s.toUInt8).push (s >>> 8).toUInt8
  return out

def castSample := fallback false

def splashSample := fallback true

def castPitch (bits : Nat) : Float32 :=
  0.4/(0.8+0.4*((bits%16777216).toFloat/16777216).toFloat32)

end Voxel.FishingSound
