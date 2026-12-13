namespace Voxel.PickupSound

def sampleRate : Nat := 44100

def pitch (a b : Nat) : Float32 :=
  let unit := fun n : Nat => ((n%16777216).toFloat/16777216).toFloat32
  min 2 (((unit a-unit b)*0.7+1)*2)

def gain : Float32 := 0.2

def sample : ByteArray := Id.run do
  let mut pcm := ByteArray.emptyWithCapacity 8820
  for i in [:4410] do
    let t := i.toFloat/sampleRate.toFloat
    let envelope := (min 1 (t*1800))*(-100*t).exp
    let phase := 6.283185307*(690*t+2700*t*t)
    let wave := phase.sin+0.16*(2*phase).sin
    let sample := (23800*envelope*wave).round.toInt64.toUInt64
    pcm := (pcm.push sample.toUInt8).push (sample >>> 8).toUInt8
  return pcm

end Voxel.PickupSound
